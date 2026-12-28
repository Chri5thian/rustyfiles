//! The layer under a window's glass while the window is being moved.
//!
//! WHY. The glass is drawn for the place the window has, so however fast that is done it reaches the screen after the window did, and the
//! picture behind the pane trails. Inside the rim the pane does not bend the light: what it shows there depends on the place on the SCREEN
//! only. So while a window moves, that part is one picture of the whole monitor, already frosted and tinted, in a visual of its own under the
//! glass, and a step of the window is one new offset for it. The glass above it keeps the rim, the lenses and the light, and is see-through
//! inside (`uEar.z` in the shader).
//!
//! WHO MOVES IT. The window's own thread, while Windows asks it about the new place (`WM_WINDOWPOSCHANGING`): the offset is then composed
//! together with the window. The engine's thread hears of a move afterwards, which is the lag this is for.
//!
//! WHY THE WHOLE MONITOR. The picture is fixed to the screen, so a new one is presented without a new offset. A present and a commit do not
//! reach the screen together, and a picture that travelled with the window would jump each time it was drawn again.
//!
//! LOCKING. `SHIFTS` is held for every commit on a composition device, and from the first change to a layer in a tree up to that commit: a
//! commit also sends what another thread has changed so far. Nothing is created, drawn or dropped under it.
//!
//! WHEN. From the second step of a move until the window has rested for `REST`; the layer is kept a little longer for the next move
//! (`KEEP`) and then goes. Otherwise a window has none, and its glass is what it always was.

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use windows::Win32::Foundation::{HWND, LPARAM, LRESULT, POINT, RECT, WPARAM};
use windows::Win32::Graphics::DirectComposition::{IDCompositionDevice, IDCompositionVisual};
use windows::Win32::Graphics::Gdi::ClientToScreen;
use windows::Win32::System::Threading::GetCurrentThreadId;
use windows::Win32::UI::Shell::{DefSubclassProc, RemoveWindowSubclass, SetWindowSubclass};
use windows::Win32::UI::WindowsAndMessaging::{
    GetClientRect, GetWindowRect, GetWindowThreadProcessId, SWP_NOMOVE, WINDOWPOS, WM_NCDESTROY, WM_WINDOWPOSCHANGED, WM_WINDOWPOSCHANGING,
};

use super::engine::monitors_also;

/// How far the picture reaches past its monitor on every side, device px, and how much of that a window may use: the rest is what it
/// can move before the engine has drawn its glass whole again.
pub(super) const MARGIN: i32 = 256;
const SPARE: i32 = 128;
/// A window that has not moved for this long is at rest. Long enough for a hand that stops for a moment in the middle of a drag.
pub(super) const REST: Duration = Duration::from_millis(500);
/// The glass then takes over from the picture in this time: their frosts are sampled on different grids and differ a little at hard edges.
const FADE: Duration = Duration::from_millis(100);
/// The picture of a monitor is large, so it follows what changes behind the window at most this often.
pub(super) const REDRAW: Duration = Duration::from_millis(33);
/// A new layer is composed by now on any display of 60 Hz or more; for the others `Under::is_ready` waits.
const COMPOSED: Duration = Duration::from_millis(35);
/// A layer nothing shows any more is kept this long for the next drag.
const KEEP: Duration = Duration::from_secs(3);

/// What the window's thread needs to move the layer.
struct Shift {
    dcomp: IDCompositionDevice,
    visual: IDCompositionVisual,
    /// The monitor of the picture, and where the picture's top left corner belongs on the screen.
    hmon: isize,
    anchor: (i32, i32),
    size: (i32, i32),
    /// The client area's top left corner as the window's thread last knew it. The engine's own measurement may be older.
    origin: Option<(i32, i32)>,
}

// SAFETY: DirectComposition objects are not bound to a thread and every method may be called from any; `SHIFTS` orders the calls.
unsafe impl Send for Shift {}

/// Commits on the thread that made the tree, not in the middle of a step the window's thread is taking.
pub(super) unsafe fn commit(dcomp: &IDCompositionDevice) -> windows::core::Result<()> {
    let _order = shifts();
    dcomp.Commit()
}

static SHIFTS: Mutex<BTreeMap<isize, Shift>> = Mutex::new(BTreeMap::new());

fn shifts() -> MutexGuard<'static, BTreeMap<isize, Shift>> {
    SHIFTS.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Where the picture goes in the window, on one axis. `whole`: the picture has to cover the client area whatever it shows there (the window
/// is on another monitor already and its glass not drawn for that yet: a picture out of place beats a hole).
fn offset(anchor: i32, origin: i32, picture: i32, client: i32, whole: bool) -> i32 {
    let exact = anchor - origin;
    if whole { exact.max(client - picture).min(0) } else { exact }
}

impl Shift {
    unsafe fn put(&self, h: HWND) {
        let mut rc = RECT::default();
        let Some(o) = self.origin.or_else(|| client_origin(h)) else { return };
        if GetClientRect(h, &mut rc).is_err() {
            return;
        }
        let (dx, dy) = (self.anchor.0 - o.0, self.anchor.1 - o.1);
        let covers = dx <= 0 && dy <= 0 && dx + self.size.0 >= rc.right && dy + self.size.1 >= rc.bottom;
        let client = RECT { left: o.0, top: o.1, right: o.0 + rc.right, bottom: o.1 + rc.bottom };
        // A window that is minimised is "moved" off the desktop, and then shown shrinking: it keeps what it has.
        if !covers && monitors_also(client, 0) == [0, 0] {
            return;
        }
        // (past the edge of the picture but on no other monitor is past the edge of the desktop, where nobody sees that nothing is there)
        let whole = !covers && monitors_also(client, self.hmon) != [0, 0];
        let _ = self.visual.SetOffsetX2(offset(self.anchor.0, o.0, self.size.0, rc.right, whole) as f32);
        let _ = self.visual.SetOffsetY2(offset(self.anchor.1, o.1, self.size.1, rc.bottom, whole) as f32);
        let _ = self.dcomp.Commit();
    }
}

unsafe fn client_origin(h: HWND) -> Option<(i32, i32)> {
    let mut p = POINT::default();
    ClientToScreen(h, &mut p).as_bool().then_some((p.x, p.y))
}

const SUBCLASS_ID: usize = 0x5246_474c;

/// Lets the window's thread move the layer. False when this is not that thread: the window then never gets one.
pub(super) fn hook(hwnd: isize) -> bool {
    let h = HWND(hwnd as *mut _);
    // SAFETY: plain calls on a handle the caller checked; the procedure below takes itself off with the window.
    unsafe { GetWindowThreadProcessId(h, None) == GetCurrentThreadId() && SetWindowSubclass(h, Some(window_proc), SUBCLASS_ID, 0).as_bool() }
}

/// Where the client area will be when Windows has done what `p` says to a window now at `window`, its client area at `client`: the frame stays
/// as wide as it is. `None`: the window is not moved (the place in `p` then means nothing).
fn next_origin(p: &WINDOWPOS, window: RECT, client: (i32, i32)) -> Option<(i32, i32)> {
    (!p.flags.contains(SWP_NOMOVE)).then_some((p.x + client.0 - window.left, p.y + client.1 - window.top))
}

unsafe extern "system" fn window_proc(h: HWND, msg: u32, wp: WPARAM, lp: LPARAM, id: usize, _data: usize) -> LRESULT {
    if msg == WM_NCDESTROY {
        let _ = RemoveWindowSubclass(h, Some(window_proc), id);
    }
    let answer = DefSubclassProc(h, msg, wp, lp);
    if (msg == WM_WINDOWPOSCHANGING || msg == WM_WINDOWPOSCHANGED) && shifts().contains_key(&(h.0 as isize)) {
        let mut origin = client_origin(h);
        if msg == WM_WINDOWPOSCHANGING {
            // (after the window itself had its say above)
            let mut r = RECT::default();
            origin = origin.filter(|_| GetWindowRect(h, &mut r).is_ok()).and_then(|o| next_origin(&*(lp.0 as *const WINDOWPOS), r, o));
        }
        if let Some(o) = origin
            && let Some(s) = shifts().get_mut(&(h.0 as isize))
            && s.origin != Some(o)
        {
            s.origin = Some(o);
            s.put(h);
        }
    }
    answer
}

/// How much of the layer shows through the glass of a window that last moved `since` ago: all of it, less while the glass takes over, none.
pub(super) fn share(since: Option<Duration>) -> f32 {
    since.map_or(0.0, |t| 1.0 - (t.saturating_sub(REST).as_secs_f32() / FADE.as_secs_f32()).min(1.0))
}

/// The picture's rectangle for a monitor at `r`, screen px.
pub(super) fn picture_rect(r: RECT) -> RECT {
    RECT { left: r.left - MARGIN, top: r.top - MARGIN, right: r.right + MARGIN, bottom: r.bottom + MARGIN }
}

/// Whether the picture of the monitor at `r` has whatever is seen of a client area. `alone`: no other monitor shows a part of the window.
pub(super) fn within(r: RECT, x: i32, y: i32, w: u32, h: u32, alone: bool) -> bool {
    let room = MARGIN - SPARE;
    alone || (x >= r.left - room && y >= r.top - room && x + w as i32 <= r.right + room && y + h as i32 <= r.bottom + room)
}

/// The layer's place in the tree and its life. The picture in it is the engine's business.
pub(super) struct Under {
    hwnd: isize,
    hmon: isize,
    visual: IDCompositionVisual,
    /// Where the picture is, screen px.
    rect: RECT,
    committed: Instant,
    ready: bool,
    /// Since when the glass above hides the layer; `None` while it shows through.
    hidden: Option<Instant>,
}

impl Under {
    /// Puts `visual`, with its picture in it, under `glass`. The picture belongs at `rect` on the screen.
    pub(super) unsafe fn insert(
        hwnd: isize, hmon: isize, dcomp: &IDCompositionDevice, root: &IDCompositionVisual, glass: &IDCompositionVisual, visual: IDCompositionVisual, rect: RECT,
    ) -> windows::core::Result<Under> {
        let (anchor, size) = ((rect.left, rect.top), (rect.right - rect.left, rect.bottom - rect.top));
        let mut all = shifts();
        root.AddVisual(&visual, false, glass)?;
        let s = Shift { dcomp: dcomp.clone(), visual: visual.clone(), hmon, anchor, size, origin: None };
        s.put(HWND(hwnd as *mut _));
        let old = all.insert(hwnd, s);
        drop(all);
        drop(old);
        let now = Instant::now();
        Ok(Under { hwnd, hmon, visual, rect, committed: now, ready: false, hidden: Some(now) })
    }

    /// Takes the layer out of the tree. Only when the glass above has hidden it for a while (`is_done`).
    pub(super) unsafe fn remove(self, dcomp: &IDCompositionDevice, root: &IDCompositionVisual) {
        let all = shifts();
        let _ = root.RemoveVisual(&self.visual);
        let _ = dcomp.Commit();
        drop(all);
    }

    /// Whether the picture is one of this monitor, as large and at the place it is now.
    pub(super) fn is_of(&self, hmon: isize, monitor: RECT) -> bool {
        self.hmon == hmon && self.rect == picture_rect(monitor)
    }

    /// Of no more use (the monitor is not what it was): goes as soon as the glass hides it.
    pub(super) fn give_up(&mut self) {
        self.hmon = 0;
    }

    /// Whether the layer is on the screen, so that the glass above may open: opened earlier there would be nothing behind it.
    pub(super) unsafe fn is_ready(&mut self, dcomp: &IDCompositionDevice, now: Instant) -> bool {
        if !self.ready && now.saturating_duration_since(self.committed) >= COMPOSED {
            self.ready = dcomp.WaitForCommitCompletion().is_ok();
        }
        self.ready
    }

    pub(super) fn is_hidden(&self) -> bool {
        self.hidden.is_some()
    }

    /// The glass above was presented, with this much of the layer showing through.
    pub(super) fn shown(&mut self, share: f32, now: Instant) {
        self.hidden = if share > 0.0 { None } else { self.hidden.or(Some(now)) };
    }

    /// Whether the layer can go: hidden long enough for its glass to be on the screen, and either of no more use or not used for a while.
    pub(super) fn is_done(&self, hmon: Option<isize>, now: Instant) -> bool {
        let after = if hmon == Some(self.hmon) { KEEP } else { FADE };
        self.hidden.is_some_and(|t| now.saturating_duration_since(t) >= after)
    }
}

impl Drop for Under {
    fn drop(&mut self) {
        // (however the glass goes: the window's thread must not keep the picture and its device alive)
        let gone = shifts().remove(&self.hwnd);
        drop(gone);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_picture_stays_where_the_screen_has_it() {
        // a window at 300 on a monitor that starts at 0, its picture 256 further out
        assert_eq!(offset(-256, 300, 2432, 1200, false), -556);
        // every step of the window is taken back by the picture
        assert_eq!(offset(-256, 310, 2432, 1200, false) - offset(-256, 300, 2432, 1200, false), -10);
    }

    #[test]
    fn a_window_that_jumped_to_another_monitor_has_no_hole() {
        for origin in [-9000, -300, 0, 1500, 9000] {
            let at = offset(-256, origin, 2432, 1200, true);
            assert!(at <= 0 && at + 2432 >= 1200, "window at {origin}: picture at {at}");
        }
        // where it covers the window anyway it is exact
        assert_eq!(offset(-256, 300, 2432, 1200, true), offset(-256, 300, 2432, 1200, false));
        // a window larger than the picture: no panic, and nothing better to do
        let _ = offset(-256, 300, 100, 1200, true);
    }

    #[test]
    fn a_step_is_known_before_the_window_took_it() {
        // a window with a frame of 8 px at the sides and 31 px at the top
        let (window, client) = (RECT { left: 100, top: 50, right: 900, bottom: 650 }, (108, 81));
        let p = WINDOWPOS { x: 130, y: 40, ..Default::default() };
        assert_eq!(next_origin(&p, window, client), Some((138, 71)));
        assert_eq!(next_origin(&WINDOWPOS { flags: SWP_NOMOVE, ..p }, window, client), None, "only its order or size changes");
    }

    #[test]
    fn the_glass_opens_only_where_the_picture_is() {
        let r = RECT { left: 0, top: 0, right: 1920, bottom: 1080 };
        assert!(within(r, 1000, 100, 1048, 600, false), "128 px onto the next monitor");
        assert!(!within(r, 1001, 100, 1048, 600, false), "further");
        assert!(!within(r, -129, 100, 800, 600, false) && !within(r, 100, -129, 800, 600, false) && !within(r, 100, 609, 800, 600, false));
        assert!(within(r, 1700, 100, 1048, 600, true), "past the edge of the desktop there is nothing to see");
    }

    #[test]
    fn the_glass_takes_over_a_while_after_the_last_step() {
        assert_eq!(share(None), 0.0, "never moved");
        assert_eq!(share(Some(Duration::ZERO)), 1.0);
        assert_eq!(share(Some(REST)), 1.0, "a hand that stops for a moment");
        assert!((share(Some(REST + FADE / 2)) - 0.5).abs() < 0.01);
        assert_eq!(share(Some(REST + FADE)), 0.0);
        assert_eq!(share(Some(REST * 100)), 0.0);
    }

    /// The glass, opened over the layer, is the glass: the same picture where the layer shows, nothing of the backdrop drawn twice, and the
    /// light and the lenses still there.
    #[test]
    fn the_open_glass_over_the_layer_looks_like_the_glass() {
        use crate::gpu::{self, Geometry, LensDraw, LensList, Look, Region, Source, glass_pass, region_pad};
        let _quiet = crate::TEST_QUIET.lock().unwrap_or_else(PoisonError::into_inner);
        // stripes with hard edges and a colour gradient: nothing in it is the same a few px further
        let (sw, sh) = (1200u32, 900u32);
        let src: Vec<u8> = (0..sh).flat_map(|y| (0..sw).flat_map(move |x| [(x * 255 / sw) as u8, (y * 255 / sh) as u8, if (x / 90 + y / 70) % 2 == 0 { 230 } else { 20 }, 255])).collect();
        let geo = |w, h, origin| Geometry { w, h, origin, scale: 1.0, radius_px: 0.0, cut_corners: false, shape: None, shadow: None, notch_ear: None };
        // (both start on a multiple of 256, so that their frosts are sampled on the same grid)
        let (window, monitor) = (geo(640, 420, (256, 256)), geo(sw, sh, (0, 0)));
        let look = Look::regular(true, &crate::LookParams::DEFAULT);
        let lenses = LensList::from_draws([LensDraw { rect: [200.0, 180.0, 160.0, 40.0], clip: [0.0, 0.0, 640.0, 420.0], radius: 12.0, opacity: 1.0 }]);
        let draw = |g: &Geometry, see_through: f32, layer: bool| unsafe {
            let r = gpu::offscreen_renderer(true).unwrap();
            let source = Source::new(&r.g, sw, sh, Some(&src)).unwrap();
            let region = Region::new(&r.g, g.w, g.h, region_pad(1.0)).unwrap();
            let mut p = gpu::prep(&r, &region, &source, g, &look, true);
            if layer {
                p.set_effects(crate::GlassEffects { rim_edges: [0.0; 4], ..Default::default() }, 1.0);
            } else {
                p.set_lenses(&look, &lenses);
            }
            p.set_see_through(see_through);
            gpu::picture_of(&r, g, |rtv| glass_pass(&r, &region, &p, g, rtv)).unwrap()
        };
        let (whole, layer) = (draw(&window, 0.0, false), draw(&monitor, 0.0, true));
        let at = |x: u32, y: u32| ((y * window.w + x) * 4) as usize;
        for (open, share) in [(draw(&window, 1.0, false), 1.0), (draw(&window, 0.5, false), 0.5)] {
            assert_eq!(whole[at(500, 300) + 3], 255, "the glass at rest is whole");
            let alpha = open[at(500, 300) + 3] as f32 / 255.0;
            assert!((alpha - (1.0 - share)).abs() < 0.03, "open by {share}: {alpha} of the glass is left inside");
            assert_eq!(open[at(2, 200) + 3], 255, "the rim is whole");
            assert!(open[at(280, 200) + 3] > 250, "the lens is whole");
            let (mut worst, mut sum, mut n) = (0.0f32, 0.0f32, 0.0f32);
            for y in 0..window.h {
                for x in 0..window.w {
                    let (o, l) = (at(x, y), (((y + 256) * monitor.w + x + 256) * 4) as usize);
                    let left = 1.0 - open[o + 3] as f32 / 255.0;
                    for c in 0..3 {
                        let off = (open[o + c] as f32 + layer[l + c] as f32 * left - whole[o + c] as f32).abs();
                        (worst, sum, n) = (worst.max(off), sum + off, n + 1.0);
                    }
                }
            }
            assert!(worst <= 6.0 && sum / n < 0.8, "open by {share}: at most {worst} of 255 off, {} on average", sum / n);
        }
    }
}
