module

public import FourCycles.CubicModelFlow

@[expose] public section

/-!
# Reference passages and launch maps of a comparison excursion

The launch and return maps use actual transverse crossings of the
analytic kinetic family. Their multiplier follows from the column
identity for the section polynomial.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight.Polynomial

open Set Filter
open scoped Topology ContDiff

variable {q : Polynomial} {δ v B p n x r e : ℝ}

theorem valid.safe (h : q.valid δ v) (hx : x ∈ Icc 0 v) : safe q.f (δ * x) := by
  rcases sq_eq_one_iff.mp h.1 with he | he
  · subst δ
    rw [one_mul, ModelFlight.safe, uIcc_of_le hx.1]
    exact fun u hu => by simpa using h.2.2 u ⟨hu.1, hu.2.trans hx.2⟩
  · subst δ
    rw [neg_one_mul, ModelFlight.safe, uIcc_of_ge (neg_nonpos.mpr hx.1)]
    intro u hu
    have he : -u ∈ Icc 0 v := ⟨neg_nonneg.mpr hu.2, by linarith only [hu.1, hx.2]⟩
    simpa using h.2.2 _ he

namespace Leg
variable (g : q.Leg δ v B)

def row (r : ℝ) := g.U (max 0 (min (q.X r) g.H))

theorem row_cont : Continuous g.row := by
  apply g.U_cont.comp_continuous (continuous_const.max (q.X_cont.min continuous_const))
  exact fun _ => ⟨le_max_left _ _, max_le g.H_pos.le (min_le_right _ _)⟩

theorem image (hr : r ∈ Icc 0 g.turn.r) : q.X r ∈ Icc 0 g.H := by
  have he := q.X_mono.monotoneOn (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) hr.1 hr.1
  rw [X_zero] at he
  exact ⟨he, q.X_mono.monotoneOn hr.1 g.turn.pos.le hr.2⟩

theorem row_eq (hr : r ∈ Icc 0 g.turn.r) : g.row r = g.U (q.X r) := by
  obtain ⟨hl, hu⟩ := g.image hr
  simp only [row, min_eq_left hu, max_eq_right hl]

@[simp] theorem row_zero : g.row 0 = δ * v := by rw [g.row_eq ⟨le_rfl, g.turn.pos.le⟩, X_zero, U_zero]

@[simp] theorem row_top : g.row g.turn.r = 0 := by
  rw [g.row_eq ⟨g.turn.pos.le, le_rfl⟩]
  exact g.U_turn

theorem level_row (he : q.ρ (start e) = B) (hr : r ∈ Icc 0 g.turn.r) :
    q.level (e, g.row r) = q.phase r := by
  have hh := (g.U_range (g.image hr)).2.2
  rw [q.RX hr.1, ← g.row_eq hr] at hh
  unfold level
  rw [he]
  exact (sub_eq_iff_eq_add).mpr hh.symm

theorem Y_row (he : q.ρ (start e) = B) (hr : r ∈ Icc 0 g.turn.r) :
    q.Y (e, g.row r) = r := by
  rw [Y, Function.comp_apply, g.level_row he hr, inv_eq (g.turn.regular.of_le hr).safeA]

theorem V_row (he : q.ρ (start e) = B) (hr : r ∈ Icc 0 g.turn.r) :
    q.V (e, g.row r) = g.V (q.X r) := by
  rw [Polynomial.V, g.Y_row he hr, g.row_eq hr, Leg.V, q.RX hr.1]

theorem row_state (he : 0 < e) (hs : safe q.f (start e)) (hv : q.ρ (start e) = B)
    (hr : r ∈ Icc 0 g.turn.r) : q.At (e, g.row r) := by
  have hm := g.image hr
  have ht := g.Y_row hv hr
  have hu : safe q.f (g.row r) := by
    rw [g.row_eq hr, U]
    exact g.range.safe (g.I.closed (g.y_range hm))
  refine ⟨he, hs, hu, by rw [ht]; exact (g.turn.regular.of_le hr).safeA,
    by rw [ht, g.level_row hv hr], ?_⟩
  rw [ht, g.row_eq hr]
  have h := (g.U_range hm).2.1
  rwa [q.RX hr.1] at h

theorem row_nonzero (hr : r ∈ Ico 0 g.turn.r) : g.row r ≠ 0 := by
  rcases hr.1.eq_or_lt with h | h
  · rw [← h, row_zero]; exact mul_ne_zero g.range.δ_ne g.range.2.1.ne'
  have hm : q.X r ∈ Ioo 0 g.H := by
    have he := q.X_mono (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) h.le h
    rw [X_zero] at he
    exact ⟨he, q.X_mono h.le g.turn.pos.le hr.2⟩
  rw [g.row_eq (Ico_subset_Icc_self hr), U]
  exact mul_ne_zero g.range.δ_ne (g.I.interior (g.y_inside hm)).1.ne'

theorem V_sign (he : q.ρ (start e) = B) (hr : r ∈ Ico 0 g.turn.r) : 0 < δ * q.V (e, g.row r) := by
  rw [g.V_row he (Ico_subset_Icc_self hr)]
  change 0 < g.speed (q.X r)
  have hh := g.image (Ico_subset_Icc_self hr)
  rcases hh.1.eq_or_lt with h | h
  · rw [← h, g.speed_zero]; exact g.range.2.1
  · exact g.speed_pos ⟨h, q.X_mono hr.1 g.turn.pos.le hr.2⟩

end Leg

namespace Pair
variable (w : q.Pair p n)

def E := p ^ 2 / 2
def out := w.outgoing.row
def ret := w.incoming.row
def terminal (u : ℝ) := q.V (u, Response.crossing q.Y w.ret (u, 0))
def M (u : ℝ) := Response.atRow q.Y q.V w.ret (u, 0)
def τ (u : ℝ) := Real.log (q.f (start u)) - Real.log (q.f (w.terminal u))

include w in
theorem E_pos : 0 < E (p := p) := by have h := w.up.2.1; unfold E; positivity

include w in
theorem start_speed : start (E (p := p)) = p := start_eq w.up.2.1.le

include w in
theorem launch : q.ρ (start (E (p := p))) = q.η 1 p := by rw [w.start_speed, η, one_mul]

include w in
theorem safe_start : safe q.f (start (E (p := p))) := by
  rw [w.start_speed]
  simpa only [one_mul] using w.up.safe ⟨w.up.2.1.le, le_rfl⟩

theorem out_state (hr : r ∈ Icc 0 w.top.r) : q.At (E (p := p), w.out r) :=
  w.outgoing.row_state w.E_pos w.safe_start w.launch hr

theorem ret_state (hr : r ∈ Icc 0 w.top.r) : q.At (E (p := p), w.ret r) :=
  w.incoming.row_state w.E_pos w.safe_start w.launch hr

theorem Y_out (hr : r ∈ Icc 0 w.top.r) : q.Y (E (p := p), w.out r) = r :=
  w.outgoing.Y_row w.launch hr

theorem Y_ret (hr : r ∈ Icc 0 w.top.r) : q.Y (E (p := p), w.ret r) = r :=
  w.incoming.Y_row w.launch hr

theorem V_out (hr : r ∈ Ico 0 w.top.r) :
    0 < q.V (E (p := p), w.out r) ∧ Response.DX q.Y (E (p := p), w.out r) ≠ 0 := by
  have hv := w.outgoing.V_sign w.launch hr
  rw [one_mul] at hv
  exact ⟨hv, (w.out_state (Ico_subset_Icc_self hr)).transverse (w.outgoing.row_nonzero hr)⟩

theorem V_ret (hr : r ∈ Ico 0 w.top.r) :
    q.V (E (p := p), w.ret r) < 0 ∧ Response.DX q.Y (E (p := p), w.ret r) ≠ 0 := by
  have hv := w.incoming.V_sign w.launch hr
  rw [neg_one_mul, neg_pos] at hv
  exact ⟨hv, (w.ret_state (Ico_subset_Icc_self hr)).transverse (w.incoming.row_nonzero hr)⟩

theorem out_zero : w.out 0 = p := w.outgoing.row_zero.trans (one_mul _)
theorem ret_zero : w.ret 0 = -n := w.incoming.row_zero.trans (neg_one_mul _)
theorem out_top : w.out w.top.r = 0 := w.outgoing.row_top
theorem ret_top : w.ret w.top.r = 0 := w.incoming.row_top

theorem rest : q.V (E (p := p), w.out w.top.r) = 0 ∧
    Response.DX q.Y (E (p := p), w.out w.top.r) = 0 ∧ 0 < Response.DX q.V (E (p := p), w.out w.top.r) :=
  (w.out_state ⟨w.top.pos.le, le_rfl⟩).turn w.out_top

theorem V_section {e u : ℝ} (h : q.Y (e, u) = 0) : q.V (e, u) = u := by
  simp only [V, h, velocity, a_zero, den, mul_zero, zero_mul, sub_zero,
    mul_div_cancel_left₀ _ q.A_pos.ne']

theorem Y_section (e : ℝ) : q.Y (e, start e) = 0 := by
  have h : safe q.a 0 := by simpa [safe] using q.A_pos
  have he := inv_eq h
  rw [q.phase_zero] at he
  simpa only [Y, Function.comp_apply, level, sub_self] using he

theorem initial : (fun e => Response.atRow q.Y q.V w.out (e, 0)) =ᶠ[𝓝 (E (p := p))] id := by
  let e := E (p := p)
  have h₀ : 0 ∈ Icc 0 w.top.r := ⟨le_rfl, w.top.pos.le⟩
  obtain ⟨_, _, h⟩ := Response.crossing_smooth (w.out_state h₀).Y_smooth (w.Y_out h₀)
    (w.V_out ⟨le_rfl, w.top.pos⟩).2 w.outgoing.row_cont.continuousAt
  have hv : Tendsto (fun u => ((u, (0 : ℝ)), start u)) (𝓝 e) (𝓝 ((e, 0), w.out 0)) := by
    rw [w.out_zero, ← w.start_speed]
    exact (continuousAt_id.prodMk continuousAt_const).prodMk (start_smooth w.E_pos).continuousAt
  filter_upwards [hv.eventually h, eventually_gt_nhds w.E_pos] with u hu hp
  have he : Response.crossing q.Y w.out (u, 0) = start u := hu (Y_section (q := q) u)
  simp only [Response.atRow, he, Response.energy, V_section (Y_section (q := q) u), id_eq]
  rw [start, Real.sq_sqrt (by positivity)]
  ring

theorem end_value : w.terminal (E (p := p)) = -n := by
  have he := w.Y_ret ⟨le_rfl, w.top.pos.le⟩
  rw [terminal, Response.crossing_eq he, V_section he, w.ret_zero]

theorem end_energy (u : ℝ) : w.M u = w.terminal u ^ 2 / 2 := rfl

theorem duration_eq : w.τ (E (p := p)) = w.flight.duration := by
  rw [τ, w.end_value, w.start_speed, w.duration]

def cross (u : ℝ) := (u, Response.crossing q.Y w.ret (u, 0))

theorem cross_value : w.cross (E (p := p)) = (E (p := p), w.ret 0) := by
  rw [cross, Response.crossing_eq (w.Y_ret ⟨le_rfl, w.top.pos.le⟩)]

theorem cross_info : ContDiffAt ℝ ω w.cross (E (p := p)) ∧
    ∀ᶠ u in 𝓝 (E (p := p)), q.At (w.cross u) ∧ q.Y (w.cross u) = 0 := by
  let e := E (p := p)
  have h₀ : 0 ∈ Icc 0 w.top.r := ⟨le_rfl, w.top.pos.le⟩
  obtain ⟨hc, he, _⟩ := Response.crossing_smooth (w.ret_state h₀).Y_smooth (w.Y_ret h₀)
    (w.V_ret ⟨le_rfl, w.top.pos⟩).2 w.incoming.row_cont.continuousAt
  have hs : ContDiffAt ℝ ω (fun s : ℝ => (s, (0 : ℝ))) e := contDiffAt_id.prodMk contDiffAt_const
  have hw := hc.comp (f := fun s : ℝ => (s, (0 : ℝ))) e hs
  have hh : ContDiffAt ℝ ω w.cross e := contDiffAt_id.prodMk hw
  have hv := hh.continuousAt.tendsto
  rw [w.cross_value] at hv
  exact ⟨hh, (hv.eventually (w.ret_state h₀).near).and (hs.continuousAt.tendsto.eventually he)⟩

theorem end_smooth : ContDiffAt ℝ ω w.terminal (E (p := p)) := by
  have hv := (w.ret_state ⟨le_rfl, w.top.pos.le⟩).V_smooth
  rw [← w.cross_value] at hv
  exact hv.comp _ w.cross_info.1

theorem duration_smooth : ContDiffAt ℝ ω w.τ (E (p := p)) := by
  let e := E (p := p)
  have hs : ContDiff ℝ ω q.f := by unfold f; fun_prop
  have hp := w.safe_start _ right_mem_uIcc
  have hn : 0 < q.f (w.terminal e) := by rw [w.end_value]; simpa using w.down.2.2 n ⟨w.down.2.1.le, le_rfl⟩
  exact ((hs.contDiffAt.comp _ (start_smooth w.E_pos)).log hp.ne').sub
    ((hs.contDiffAt.comp _ w.end_smooth).log hn.ne')

theorem column_germ : deriv w.M =ᶠ[𝓝 (E (p := p))]
    fun u => q.f (w.terminal u) / q.f (start u) := by
  let e := E (p := p)
  have h₀ : 0 ∈ Icc 0 w.top.r := ⟨le_rfl, w.top.pos.le⟩
  have hv := w.V_ret ⟨le_rfl, w.top.pos⟩
  obtain ⟨hl, hg⟩ := (w.ret_state h₀).kinetic.germ (w.Y_ret h₀) hv.2 w.incoming.row_cont.continuousAt
    (s := -1) (by norm_num) (by simpa using hv.1)
  have hs : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 e) (𝓝 (e, 0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hs.eventually hg, hs.eventually hl.near, w.cross_info.2] with u hu hu' hm
  have hd := (Response.derivative_D hu'.smooth).deriv
  change deriv w.M u = _ at hd
  change _ = Response.column q.Y q.V q.b (-q.a) (w.cross u) at hu
  rw [hd, hu, hm.1.column, hm.2, heightPoly_zero]
  rfl

theorem multiplier : deriv w.M =ᶠ[𝓝 (E (p := p))] fun u => Real.exp (-w.τ u) := by
  have hp := w.safe_start _ right_mem_uIcc
  have hn : 0 < q.f (w.terminal (E (p := p))) := by
    rw [w.end_value]; simpa using w.down.2.2 n ⟨w.down.2.1.le, le_rfl⟩
  filter_upwards [w.column_germ,
    (q.f_cont.continuousAt.comp (start_smooth w.E_pos).continuousAt).eventually_const_lt hp,
    (q.f_cont.continuousAt.comp w.end_smooth.continuousAt).eventually_const_lt hn] with u hu hp hn
  rw [hu, τ, neg_sub, Real.exp_sub, Real.exp_log (show 0 < q.f (w.terminal u) from hn),
    Real.exp_log (show 0 < q.f (start u) from hp)]

def traversal : Response.Traversal w.M w.τ (E (p := p)) where
  Y := q.Y
  V := q.V
  a := q.b
  b := -q.a
  h := w.top.r
  pos := w.top.pos
  damping := fun _ hx => q.b_pos hx.1
  ca := fun _ _ => by unfold b; fun_prop
  cb := fun _ _ => by apply ContDiffAt.neg; unfold a; fun_prop
  out := w.out
  ret := w.ret
  co := fun _ _ => w.outgoing.row_cont.continuousAt
  cr := fun _ _ => w.incoming.row_cont.continuousAt
  ko := fun _ hx => (w.out_state hx).kinetic
  kr := fun _ hx => (w.ret_state hx).kinetic
  yo := fun _ hx => w.Y_out hx
  yr := fun _ hx => w.Y_ret hx
  vo := fun _ hx => w.V_out hx
  vr := fun _ hx => w.V_ret hx
  turn := w.out_top.trans w.ret_top.symm
  rest := w.rest.1
  initial := w.initial
  final := Filter.EventuallyEq.rfl
  duration := w.duration_smooth.of_le le_top
  multiplier := w.multiplier

theorem turn_curvature : iteratedDeriv 2 (fun u => q.Y (E (p := p), u)) (w.out w.top.r) < 0 := by
  let e := E (p := p)
  rw [w.out_top, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hz := w.out_state ⟨w.top.pos.le, le_rfl⟩
  have he := w.Y_out ⟨w.top.pos.le, le_rfl⟩
  rw [w.out_top] at hz he
  have hs : Tendsto (fun y : ℝ => (e, y)) (𝓝 0) (𝓝 (e, 0)) := continuousAt_const.prodMk continuousAt_id
  let f := fun u => -q.a (q.Y (e, u)) / q.f u
  have hh : deriv (fun u => q.Y (e, u)) =ᶠ[𝓝 0] fun u => f u * u := by
    filter_upwards [hs.eventually hz.near] with u hu
    rw [hu.Y_velocity.deriv]
    unfold f
    ring
  have hu : 0 < q.f 0 := hz.safeU _ right_mem_uIcc
  have hd : DifferentiableAt ℝ f 0 := by
    have hY := hz.Y_velocity.differentiableAt
    unfold f Polynomial.f a
    fun_prop (disch := exact hu.ne')
  rw [hh.deriv_eq, (hd.hasDerivAt.fun_mul (hasDerivAt_id' 0)).deriv]
  simp only [mul_zero, mul_one, zero_add, f, e]
  rw [he]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos w.top.regular.pos) hu

def profile : w.traversal.Profile :=
  Classical.choice (w.traversal.profile_exists w.rest.2.1 w.turn_curvature w.rest.2.2.ne')

def arc : Cubic.Arc w.M (E (p := p)) :=
  w.traversal.arc w.rest.2.1 w.turn_curvature w.rest.2.2.ne'

theorem endpoints : ∀ᶠ u in 𝓝 (E (p := p)), Velocity.Endpoints q.f start w.terminal u := by
  have hp := w.safe_start _ right_mem_uIcc
  have hn : 0 < q.f (w.terminal (E (p := p))) := by
    rw [w.end_value]; simpa using w.down.2.2 n ⟨w.down.2.1.le, le_rfl⟩
  have hl : w.terminal (E (p := p)) < 0 := by rw [w.end_value]; exact neg_neg_of_pos w.down.2.1
  filter_upwards [w.column_germ, eventually_gt_nhds w.E_pos,
    (q.f_cont.continuousAt.comp (start_smooth w.E_pos).continuousAt).eventually_const_lt hp,
    (q.f_cont.continuousAt.comp w.end_smooth.continuousAt).eventually_const_lt hn,
    w.end_smooth.continuousAt.eventually_lt_const hl, w.end_smooth.analyticAt.eventually_analyticAt]
    with u hu hpos hpu hnu hlu hsm
  refine ⟨Real.sqrt_pos.mpr (mul_pos two_pos hpos), hlu, hpu, hnu, start_deriv hpos,
    hsm.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  have hd := ((hsm.differentiableAt.hasDerivAt.pow 2).div_const 2).deriv
  change deriv w.M u = _ at hd
  rw [hu] at hd
  have hh : 0 < q.f (start u) := hpu
  norm_num at hd
  field_simp [hlu.ne] at hd ⊢
  linarith only [hd]

/-- The launch map obtained from transverse passage preserves
the section integral also for nearby launch values. -/
theorem closure : ∀ᶠ u in 𝓝 (E (p := p)), Velocity.closure q.f (w.terminal u) (start u) = 0 := by
  filter_upwards [w.cross_info.2] with u hu
  have h₀ : (w.cross u).2 = w.terminal u := (V_section hu.2).symm
  have h₁ := hu.1.level_eq
  have h₂ := hu.1.safeU
  have h₃ := hu.1.start_safe
  rw [hu.2, phase_zero, level, h₀] at h₁
  rw [h₀] at h₂
  change safe q.f (start u) at h₃
  have hi {x : ℝ} (hf : safe q.f x) :
      IntervalIntegrable (fun v => v / q.f v) MeasureTheory.volume 0 x :=
    (continuousOn_id.div q.f_cont.continuousOn (fun _ h => (hf _ h).ne')).intervalIntegrable
  have he := intervalIntegral.integral_add_adjacent_intervals (hi h₂).symm (hi h₃)
  rw [intervalIntegral.integral_symm] at he
  change -q.ρ (w.terminal u) + q.ρ (start u) = Velocity.closure q.f (w.terminal u) (start u) at he
  change 0 = q.ρ (start u) - q.ρ (w.terminal u) at h₁
  linarith only [he, h₁]

end Pair
end FourCycles.Cubic.ModelFlight.Polynomial
