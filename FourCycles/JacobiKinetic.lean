module

public import FourCycles.JacobiInterior
public import FourCycles.RowComparison

@[expose] public section

/-!
# Duration coordinates on a physical kinetic excursion

The elapsed time is the negative logarithm of the fixed-height energy
variation. Its time derivative remains nonzero at an ordinary turn.
The physical identities below avoid division by the velocity.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response FourCycles.Flight
open scoped Topology ContDiff

namespace Motion

variable {Y V : Family} {a b : ℝ → ℝ} {q : Plane}

def drag (Y : Family) (a : ℝ → ℝ) := a ∘ Y

def force (Y V : Family) (a b : ℝ → ℝ) : Family := fun w => b (Y w) - a (Y w)*V w

def elapsed (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => -Real.log (column Y V a b w)

def load (a b : ℝ → ℝ) := b / a

def accel (Y V : Family) (a b : ℝ → ℝ) : Family := fun q => load a b (Y q) - V q

def slope (a b : ℝ → ℝ) := -(deriv (load a b) / a)

def fixed (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => a (Y w)*D Y w - V w*D (elapsed Y V a b) w

def speedFixed (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => D V w - accel Y V a b w*D (elapsed Y V a b) w

structure Jet (Y V : Family) (a b : ℝ → ℝ) (q : Plane) : Prop where
  evo : Kinetic Y V a b q
  coeff : ContDiffAt ℝ ω a (Y q)
  source : ContDiffAt ℝ ω b (Y q)
  positive : 0 < column Y V a b q

namespace Jet

variable (p : Jet Y V a b q)
include p

theorem clock : ContDiffAt ℝ ω (elapsed Y V a b) q :=
  ((Traversal.smooth_column p.evo p.coeff p.source).log p.positive.ne').neg

theorem near : ∀ᶠ r in 𝓝 q, Jet Y V a b r := by
  have h := p.evo.position.continuousAt
  filter_upwards [p.evo.position.eventually (by simp),p.evo.velocity.eventually (by simp),
    p.evo.dynamics.eventually_nhds, h.eventually (p.coeff.eventually (by simp)),
    h.eventually (p.source.eventually (by simp)),
    (Traversal.smooth_column p.evo p.coeff p.source).continuousAt.eventually_const_lt p.positive]
    with w hy hv hw ha hb hp
  exact ⟨⟨hy,hv,hw⟩,ha,hb,hp⟩

theorem fixed_smooth : ContDiffAt ℝ ω (fixed Y V a b) q :=
  ((p.coeff.comp q p.evo.position).mul (smooth_D p.evo.position)).sub
    (p.evo.velocity.mul (smooth_D p.clock))

theorem speed_smooth (ha : a (Y q) ≠ 0) : ContDiffAt ℝ ω (speedFixed Y V a b) q :=
  (smooth_D p.evo.velocity).sub
    ((((p.source.div p.coeff ha).comp q p.evo.position).sub p.evo.velocity).mul (smooth_D p.clock))

theorem kinetic : V q*DX V q = force Y V a b q*DX Y q := by
  have h := p.evo.dynamics.self_of_nhds
  rw [(derivative_DX (show ContDiffAt ℝ ω (energy V) q from (p.evo.velocity.pow 2).div_const 2)).unique
    (((derivative_DX p.evo.velocity).pow 2).div_const 2)] at h
  unfold force
  linear_combination h

theorem col : column Y V a b q = V q*D V q-force Y V a b q*D Y q := by
  unfold column
  rw [(derivative_D (show ContDiffAt ℝ ω (energy V) q from (p.evo.velocity.pow 2).div_const 2)).unique
    (((derivative_D p.evo.velocity).pow 2).div_const 2)]
  unfold force
  ring

/-- Determinant formula for the derivative of the energy variation. -/
theorem determinant :
    DX (column Y V a b) q = a (Y q)*(DX V q*D Y q - D V q*DX Y q) := by
  have hy := p.evo.position
  have hv := p.evo.velocity
  have he : ContDiffAt ℝ ω (energy V) q := (hv.pow 2).div_const 2
  have ha := (p.coeff.differentiableAt (by simp)).hasDerivAt
  have hb := (p.source.differentiableAt (by simp)).hasDerivAt
  have hr := derivative_D hy
  have ht := derivative_DX hy
  have hu := ((hb.comp q.1 hr).sub ((ha.comp q.1 hr).mul (derivative_D hv))).mul
    (derivative_D (smooth_DX hy))
  have hw := ((hb.comp q.2 ht).sub ((ha.comp q.2 ht).mul (derivative_DX hv))).mul
    (derivative_DX (smooth_D hy))
  have hd : (fun u => DX (energy V) (u,q.2)) =ᶠ[𝓝 q.1] fun u =>
      force Y V a b (u,q.2)*DX Y (u,q.2) :=
    (continuousAt_id.prodMk continuousAt_const).eventually p.evo.dynamics
  rw [(derivative_DX (Traversal.smooth_column p.evo p.coeff p.source)).unique
    ((derivative_DX (smooth_D he)).sub hw), commute he, commute hy,
    (derivative_D (smooth_DX he)).unique (hu.congr_of_eventuallyEq hd)]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Prod.mk.eta]
  ring

theorem rate : DX (elapsed Y V a b) q = -DX (column Y V a b) q / column Y V a b q := by
  rw [(derivative_DX p.clock).unique
    (((derivative_DX (Traversal.smooth_column p.evo p.coeff p.source)).log p.positive.ne').neg)]
  ring

theorem height : V q*DX (elapsed Y V a b) q = a (Y q)*DX Y q := by
  rw [p.rate, ← mul_div_assoc, div_eq_iff p.positive.ne', p.determinant, p.col]
  linear_combination -a (Y q)*D Y q*p.kinetic

theorem velocity (ha : a (Y q) ≠ 0) : DX V q = accel Y V a b q*DX (elapsed Y V a b) q := by
  have h : a (Y q)*accel Y V a b q = force Y V a b q := by
    unfold accel load force
    simp only [Pi.div_apply]
    field_simp
  rw [p.rate, ← mul_div_assoc, eq_div_iff p.positive.ne', p.determinant, p.col]
  linear_combination D V q*p.kinetic + (DX V q*D Y q - D V q*DX Y q)*h

end Jet

end Motion

namespace Motion

variable {Y V : Family} {a b : ℝ → ℝ} {q : Plane}

/-- A variation at fixed clock. If `DX f = g DX c`, then
`D f - g D c` is the first variation after the time change. -/
def shift (c f g : Family) (q : Plane) := D f q - g q * D c q

theorem commute_clock {c f g : Family} {h : ℝ}
    (hc : ContDiffAt ℝ ω c q) (hf : ContDiffAt ℝ ω f q) (hg : ContDiffAt ℝ ω g q)
    (he : ∀ᶠ w in 𝓝 q, DX f w = g w*DX c w) (hd : DX g q = h*DX c q) :
    DX (shift c f g) q = (D g q - h*D c q)*DX c q := by
  have hv : (fun u => DX f (u,q.2)) =ᶠ[𝓝 q.1] fun u => g (u,q.2)*DX c (u,q.2) :=
    (continuousAt_id.prodMk continuousAt_const).eventually he
  have hs : ContDiffAt ℝ ω (shift c f g) q := (smooth_D hf).sub (hg.mul (smooth_D hc))
  rw [(derivative_DX hs).unique
    ((derivative_DX (smooth_D hf)).sub ((derivative_DX hg).mul (derivative_DX (smooth_D hc)))),
    commute hf, commute hc, hd, (derivative_D (smooth_DX hf)).unique
    (((derivative_D hg).mul (derivative_D (smooth_DX hc))).congr_of_eventuallyEq hv)]
  ring

namespace Jet

variable (p : Jet Y V a b q)
include p

theorem first (ha : a (Y q) ≠ 0) :
    DX (fixed Y V a b) q = speedFixed Y V a b q * DX (elapsed Y V a b) q := by
  have hy := p.evo.position
  have hv := p.evo.velocity
  have he := p.clock
  have hg := (p.coeff.differentiableAt (by simp)).hasDerivAt
  have hw : (fun u => V (u,q.2)*DX (elapsed Y V a b) (u,q.2)) =ᶠ[𝓝 q.1]
      (fun u => a (Y (u,q.2))*DX Y (u,q.2)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (p.near.mono fun _ h => h.height)
  have hm := ((derivative_D hv).mul (derivative_D (smooth_DX he))).unique
    (((hg.comp q.1 (derivative_D hy)).mul (derivative_D (smooth_DX hy))).congr_of_eventuallyEq hw)
  rw [(derivative_DX p.fixed_smooth).unique
    (((hg.comp q.2 (derivative_DX hy)).mul (derivative_DX (smooth_D hy))).sub
      ((derivative_DX hv).mul (derivative_DX (smooth_D he)))), commute hy, commute he, p.velocity ha]
  unfold speedFixed
  simp only [Function.comp_apply] at hm ⊢
  linear_combination -hm

theorem smooth_accel (ha : a (Y q) ≠ 0) : ContDiffAt ℝ ω (accel Y V a b) q :=
  ((p.source.div p.coeff ha).comp q p.evo.position).sub p.evo.velocity

theorem accel_deriv (ha : a (Y q) ≠ 0) :
    DX (accel Y V a b) q =
      (-accel Y V a b q-slope a b (Y q)*V q)*DX (elapsed Y V a b) q := by
  have hr : HasDerivAt (load a b) (deriv (load a b) (Y q)) (Y q) :=
    ((p.source.div p.coeff ha).differentiableAt (by simp)).hasDerivAt
  rw [(derivative_DX (p.smooth_accel ha)).unique
    ((hr.comp q.2 (derivative_DX p.evo.position)).sub (derivative_DX p.evo.velocity)), p.velocity ha]
  unfold slope
  simp only [Pi.neg_apply, Pi.div_apply]
  field_simp
  linear_combination -deriv (load a b) (Y q)*p.height

theorem accel_var (ha : a (Y q) ≠ 0) :
    D (accel Y V a b) q - (-accel Y V a b q-slope a b (Y q)*V q)*D (elapsed Y V a b) q =
      -speedFixed Y V a b q - slope a b (Y q)*fixed Y V a b q := by
  have hr : HasDerivAt (load a b) (deriv (load a b) (Y q)) (Y q) :=
    ((p.source.div p.coeff ha).differentiableAt (by simp)).hasDerivAt
  rw [(derivative_D (p.smooth_accel ha)).unique
    ((hr.comp q.1 (derivative_D p.evo.position)).sub (derivative_D p.evo.velocity))]
  unfold speedFixed fixed slope
  simp only [Pi.neg_apply, Pi.div_apply]
  field_simp
  ring

theorem regular (ha : a (Y q) ≠ 0) : ∀ᶠ w in 𝓝 q, Jet Y V a b w ∧ a (Y w) ≠ 0 :=
  p.near.and ((p.coeff.comp q p.evo.position).continuousAt.eventually_ne ha)

/-- The fixed-time variation solves the linear Jacobi equation. -/
theorem second (ha : a (Y q) ≠ 0) :
    DX (speedFixed Y V a b) q =
      (-speedFixed Y V a b q-slope a b (Y q)*fixed Y V a b q)*DX (elapsed Y V a b) q := by
  change DX (shift (elapsed Y V a b) V (accel Y V a b)) q = _
  rw [commute_clock p.clock p.evo.velocity (p.smooth_accel ha)
    ((p.regular ha).mono fun _ h => h.1.velocity h.2) (p.accel_deriv ha), p.accel_var ha]

theorem wronskian (ha : a (Y q) ≠ 0) :
    V q*speedFixed Y V a b q - accel Y V a b q*fixed Y V a b q =
      Real.exp (-elapsed Y V a b q) := by
  rw [elapsed, neg_neg, Real.exp_log p.positive, p.col]
  unfold speedFixed accel fixed force load
  simp only [Pi.div_apply]
  field_simp
  ring

end Jet

end Motion


namespace Motion
open Classical

variable {M τ : ℝ → ℝ} {E : ℝ}

def firstTime (v : Traversal M τ E) (x : ℝ) := -Real.log (v.U x)
def lastTime (v : Traversal M τ E) (x : ℝ) := -Real.log (v.R x)

variable (v : Traversal M τ E)

theorem times {x : ℝ} (hx : x ∈ Icc 0 v.h) : lastTime v x = firstTime v x+v.t x := by
  obtain ⟨hp,hn⟩ := v.labels hx
  unfold firstTime lastTime Traversal.t
  rw [Real.log_div hp.ne' hn.ne']
  ring

theorem launch_U : v.U 0 = 1 := by
  have h := v.left (left_mem_Ico.mpr v.pos)
  rw [← h.2]
  exact (derivative_D h.1.smooth).unique ((hasDerivAt_id E).congr_of_eventuallyEq v.initial)

theorem first_zero : firstTime v 0 = 0 := by simp [firstTime,launch_U]
theorem last_zero : lastTime v 0 = τ E := by rw [times v (left_mem_Icc.mpr v.pos.le), first_zero, v.start, zero_add]
theorem last_turn : lastTime v v.h = firstTime v v.h := by
  rw [times v (right_mem_Icc.mpr v.pos.le),v.stop,add_zero]

theorem first_cont : ContinuousOn (firstTime v) (Icc 0 v.h) :=
  (v.continuous_U.log (fun _ hx => (v.labels hx).1.ne')).neg
theorem last_cont : ContinuousOn (lastTime v) (Icc 0 v.h) :=
  (v.continuous_R.log (fun _ hx => (v.labels hx).2.ne')).neg

theorem first_deriv {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt (firstTime v) (v.a x/speed v.f (E,x)) x := by
  obtain ⟨hf,he⟩ := v.left (Ioo_subset_Ico_self hx)
  have hu := (v.labels (Ioo_subset_Icc_self hx)).1
  have hd : HasDerivAt v.U (DX (D v.f) (E,x)) x := by
    apply (derivative_DX (smooth_D hf.smooth)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (v.left (Ioo_subset_Ico_self hy)).2.symm
  convert! (hd.log hu.ne').neg using 1
  rw [hf.first, he, Pi.neg_apply]
  field_simp

theorem last_deriv {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt (lastTime v) (-(v.a x/speed v.g (E,x))) x := by
  have h : lastTime v =ᶠ[𝓝 x] firstTime v+v.t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact times v (Ioo_subset_Icc_self hy)
  convert! ((first_deriv v hx).add (v.clock hx)).congr_of_eventuallyEq h using 1
  unfold Traversal.rate
  ring

theorem first_mono : StrictMonoOn (firstTime v) (Icc 0 v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (first_cont v)
  rw [interior_Icc]
  intro x hx
  rw [(first_deriv v hx).deriv]
  exact div_pos (v.damping _ (Ioo_subset_Ioc_self hx)) (v.left (Ioo_subset_Ico_self hx)).1.positive

theorem last_anti : StrictAntiOn (lastTime v) (Icc 0 v.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (last_cont v)
  rw [interior_Icc]
  intro x hx
  rw [(last_deriv v hx).deriv]
  exact neg_neg_of_pos (div_pos (v.damping _ (Ioo_subset_Ioc_self hx)) (v.right (Ioo_subset_Ico_self hx)).1.positive)

theorem turn : firstTime v v.h ∈ Ioo 0 (τ E) := by
  have hh := first_mono v (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  have hk := last_anti v (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rw [first_zero] at hh
  rw [last_turn,last_zero] at hk
  exact ⟨hh,hk⟩

/-- Original physical parameter at fixed elapsed time. -/
def trace (s : ℝ) := if s ≤ firstTime v v.h
  then v.out (Function.invFunOn (firstTime v) (Icc 0 v.h) s)
  else v.ret (Function.invFunOn (lastTime v) (Icc 0 v.h) s)

theorem trace_out {x : ℝ} (hx : x ∈ Icc 0 v.h) : trace v (firstTime v x) = v.out x := by
  have hm := (first_mono v).monotoneOn hx (right_mem_Icc.mpr v.pos.le) hx.2
  rw [trace, ite_eq_left hm, (first_mono v).injOn.leftInvOn_invFunOn hx]

theorem trace_ret {x : ℝ} (hx : x ∈ Icc 0 v.h) : trace v (lastTime v x) = v.ret x := by
  rcases hx.2.eq_or_lt with he | hlt
  · rw [he, last_turn, trace_out v (right_mem_Icc.mpr v.pos.le),v.turn]
  · have hm := last_anti v hx (right_mem_Icc.mpr v.pos.le) hlt
    rw [last_turn] at hm
    rw [trace, ite_eq_right hm.not_ge, (last_anti v).injOn.leftInvOn_invFunOn hx]

theorem branches {s : ℝ} (hs : s ∈ Icc 0 (τ E)) :
    (∃ x ∈ Icc 0 v.h, firstTime v x = s) ∨ (∃ x ∈ Icc 0 v.h, lastTime v x = s) := by
  rcases le_total s (firstTime v v.h) with h | h
  · left
    apply intermediate_value_Icc v.pos.le (first_cont v)
    rw [first_zero]
    exact ⟨hs.1,h⟩
  · right
    apply intermediate_value_Icc' v.pos.le (last_cont v)
    rw [last_zero,last_turn]
    exact ⟨h,hs.2⟩

/-- Continuity at the turn follows without taking a derivative of a
singular section time. Both parametrizations have compact domain. -/
theorem trace_cont : ContinuousOn (trace v) (Icc 0 (τ E)) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  have h {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 v.h)) (hg : ContinuousOn g (Icc 0 v.h)) :
      IsClosed (f '' (Icc 0 v.h ∩ g ⁻¹' u)) := by
    obtain ⟨w,hw,he⟩ := continuousOn_iff_isClosed.mp hg u hu
    rw [inter_comm, he, inter_comm]
    exact ((isCompact_Icc.inter_right hw).image_of_continuousOn (hf.mono inter_subset_left)).isClosed
  refine ⟨_, (h (first_cont v) (fun _ hx => (v.co _ hx).continuousWithinAt)).union
    (h (last_cont v) (fun _ hx => (v.cr _ hx).continuousWithinAt)),?_⟩
  ext s
  constructor
  · rintro ⟨ht,hs⟩
    refine ⟨?_,hs⟩
    rcases branches v hs with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact .inl ⟨x, ⟨hx, by simpa only [mem_preimage,trace_out v hx,trace_ret v hx] using ht⟩, rfl⟩
    · exact .inr ⟨x, ⟨hx, by simpa only [mem_preimage,trace_out v hx,trace_ret v hx] using ht⟩, rfl⟩
  · rintro ⟨⟨x,⟨hx,ht⟩,rfl⟩ | ⟨x,⟨hx,ht⟩,rfl⟩,hs⟩
    · exact ⟨by simpa only [mem_preimage,trace_out v hx,trace_ret v hx] using ht,hs⟩
    · exact ⟨by simpa only [mem_preimage,trace_out v hx,trace_ret v hx] using ht,hs⟩

end Motion


namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

def label (s : ℝ) : Plane := (E,trace v s)

def eval (f : Family) := f ∘ label v

theorem label_out {x : ℝ} (hx : x ∈ Icc 0 v.h) : label v (firstTime v x) = (E,v.out x) := by
  rw [label,trace_out v hx]
theorem label_ret {x : ℝ} (hx : x ∈ Icc 0 v.h) : label v (lastTime v x) = (E,v.ret x) := by
  rw [label,trace_ret v hx]

theorem jet {s : ℝ} (hs : s ∈ Icc 0 (τ E)) : Jet v.Y v.V v.a v.b (label v s) := by
  rcases branches v hs with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [label_out v hx]
    exact ⟨v.ko _ hx,by rw [v.yo _ hx]; exact v.ca _ hx,by rw [v.yo _ hx]; exact v.cb _ hx,
      (v.labels hx).1⟩
  · rw [label_ret v hx]
    exact ⟨v.kr _ hx,by rw [v.yr _ hx]; exact v.ca _ hx,by rw [v.yr _ hx]; exact v.cb _ hx,
      (v.labels hx).2⟩

theorem inverse {s : ℝ} (hs : s ∈ Icc 0 (τ E)) :
    elapsed v.Y v.V v.a v.b (label v s) = s := by
  rcases branches v hs with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [label_out v hx]; rfl
  · rw [label_ret v hx]; rfl

theorem position {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : v.Y (label v s) ∈ Ioc 0 v.h := by
  rcases branches v (Ioo_subset_Icc_self hs) with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [label_out v hx,v.yo _ hx]
    refine ⟨hx.1.lt_of_ne ?_,hx.2⟩
    rintro rfl
    rw [first_zero] at hs
    exact lt_irrefl _ hs.1
  · rw [label_ret v hx,v.yr _ hx]
    refine ⟨hx.1.lt_of_ne ?_,hx.2⟩
    rintro rfl
    rw [last_zero] at hs
    exact lt_irrefl _ hs.2

theorem drag_pos {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : 0 < v.a (v.Y (label v s)) :=
  v.damping _ (position v hs)

theorem moving {s : ℝ} (hs : s ∈ Icc 0 (τ E)) (hv : DX v.V (E,v.out v.h) ≠ 0) :
    DX v.Y (label v s) ≠ 0 ∨ DX v.V (label v s) ≠ 0 := by
  rcases branches v hs with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [label_out v hx]
    rcases hx.2.eq_or_lt with he | hl
    · rw [he]; exact .inr hv
    · exact .inl (v.vo _ ⟨hx.1,hl⟩).2
  · rw [label_ret v hx]
    rcases hx.2.eq_or_lt with he | hl
    · rw [he,← v.turn]; exact .inr hv
    · exact .inl (v.vr _ ⟨hx.1,hl⟩).2

theorem rate_ne {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) (hv : DX v.V (E,v.out v.h) ≠ 0) :
    DX (elapsed v.Y v.V v.a v.b) (label v s) ≠ 0 := by
  have h := Ioo_subset_Icc_self hs
  have hp := jet v h
  have ha := (drag_pos v hs).ne'
  intro hn
  rcases moving v h hv with h₁ | h₂
  · exact mul_ne_zero ha h₁ (hp.height.symm.trans (by rw [hn,mul_zero]))
  · exact h₂ ((hp.velocity ha).trans (by rw [hn,mul_zero]))

theorem trace_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) (hv : DX v.V (E,v.out v.h) ≠ 0) :
    HasDerivAt (trace v) (DX (elapsed v.Y v.V v.a v.b) (label v s))⁻¹ s := by
  have h := Icc_mem_nhds hs.1 hs.2
  exact HasDerivAt.of_local_left_inverse ((trace_cont v).continuousAt h)
    (derivative_DX (jet v (Ioo_subset_Icc_self hs)).clock)
    (rate_ne v hs hv) (Eventually.mono h fun _ hi => inverse v hi)

theorem eval_cont {f : Family} (hf : ∀ s ∈ Icc 0 (τ E), ContinuousAt f (label v s)) :
    ContinuousOn (eval v f) (Icc 0 (τ E)) := fun s hs =>
  (hf s hs).comp_continuousWithinAt (continuousWithinAt_const.prodMk (trace_cont v s hs))

theorem eval_deriv {s d : ℝ} {f : Family} (hs : s ∈ Ioo 0 (τ E)) (hv : DX v.V (E,v.out v.h) ≠ 0)
    (hf : ContDiffAt ℝ ω f (label v s))
    (he : DX f (label v s) = d*DX (elapsed v.Y v.V v.a v.b) (label v s)) :
    HasDerivAt (eval v f) d s := by
  apply ((derivative_DX hf).comp s (trace_deriv v hs hv)).congr_deriv
  rw [he,mul_assoc,mul_inv_cancel₀ (rate_ne v hs hv),mul_one]

theorem speed_out {s : ℝ} (hs : s ∈ Ico 0 (firstTime v v.h)) : 0 < eval v v.V s := by
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc v.pos.le (first_cont v)
    (show s ∈ Icc (firstTime v 0) (firstTime v v.h) from (first_zero v).symm ▸ Ico_subset_Icc_self hs)
  rw [eval,Function.comp_apply,label_out v hx]
  exact (v.vo _ ⟨hx.1,hx.2.lt_of_ne (by intro h; exact hs.2.ne (congrArg _ h))⟩).1

theorem speed_ret {s : ℝ} (hs : s ∈ Ioc (firstTime v v.h) (τ E)) : eval v v.V s < 0 := by
  have hh : s ∈ Icc (lastTime v v.h) (lastTime v 0) := by
    rw [last_turn,last_zero]
    exact Ioc_subset_Icc_self hs
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc' v.pos.le (last_cont v) hh
  rw [eval,Function.comp_apply,label_ret v hx]
  exact (v.vr _ ⟨hx.1,hx.2.lt_of_ne (by intro h; rw [h,last_turn] at hs; exact lt_irrefl _ hs.1)⟩).1

theorem speed_turn : eval v v.V (firstTime v v.h) = 0 := by
  rw [eval,Function.comp_apply,label_out v (right_mem_Icc.mpr v.pos.le),v.rest]

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

def column₂ := fun s => eval v (fixed v.Y v.V v.a v.b) s / deriv τ E
def column₁ := eval v v.V + column₂ v
def dc₂ := fun s => eval v (speedFixed v.Y v.V v.a v.b) s / deriv τ E
def dc₁ := eval v (accel v.Y v.V v.a v.b) + dc₂ v
def slopeAlong := slope v.a v.b ∘ eval v v.Y

theorem difference (s : ℝ) : column₁ v s-column₂ v s = eval v v.V s := add_sub_cancel_right _ _

theorem speed_cont : ContinuousOn (eval v v.V) (Icc 0 (τ E)) :=
  eval_cont v (fun _ hs => (jet v hs).evo.velocity.continuousAt)
theorem c₂_cont : ContinuousOn (column₂ v) (Icc 0 (τ E)) :=
  (eval_cont v (fun _ hs => (jet v hs).fixed_smooth.continuousAt)).div_const _
theorem c₁_cont : ContinuousOn (column₁ v) (Icc 0 (τ E)) := (speed_cont v).add (c₂_cont v)

variable (hv : DX v.V (E,v.out v.h) ≠ 0)
include hv

theorem velocity_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (eval v v.V) (eval v (accel v.Y v.V v.a v.b) s) s := by
  have h := jet v (Ioo_subset_Icc_self hs)
  exact eval_deriv v hs hv h.evo.velocity (h.velocity (drag_pos v hs).ne')

theorem c₂_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : HasDerivAt (column₂ v) (dc₂ v s) s := by
  have h := jet v (Ioo_subset_Icc_self hs)
  exact (eval_deriv v hs hv h.fixed_smooth (h.first (drag_pos v hs).ne')).div_const _

theorem c₁_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : HasDerivAt (column₁ v) (dc₁ v s) s :=
  (velocity_deriv v hv hs).add (c₂_deriv v hv hs)

theorem dc₂_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (dc₂ v) (-dc₂ v s - slopeAlong v s * column₂ v s) s := by
  have h := jet v (Ioo_subset_Icc_self hs)
  have hp := (drag_pos v hs).ne'
  convert! (eval_deriv v hs hv (h.speed_smooth hp) (h.second hp)).div_const (deriv τ E) using 1
  simp only [dc₂,column₂,slopeAlong,eval,Function.comp_apply]
  ring

theorem dc₁_deriv {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (dc₁ v) (-dc₁ v s - slopeAlong v s * column₁ v s) s := by
  have h := jet v (Ioo_subset_Icc_self hs)
  have hp := (drag_pos v hs).ne'
  convert! (eval_deriv v hs hv (h.smooth_accel hp) (h.accel_deriv hp)).add (dc₂_deriv v hv hs) using 1
  simp only [dc₁,column₁,slopeAlong,eval,Function.comp_apply, Pi.add_apply]
  ring

theorem negative_turn : eval v (accel v.Y v.V v.a v.b) (firstTime v v.h) < 0 := by
  have hs := turn v
  have hp := jet v (Ioo_subset_Icc_self hs)
  have hh := hp.velocity (drag_pos v hs).ne'
  have hne : eval v (accel v.Y v.V v.a v.b) (firstTime v v.h) ≠ 0 := by
    intro he
    rw [eval,Function.comp_apply] at he
    rw [he,zero_mul,label_out v (right_mem_Icc.mpr v.pos.le)] at hh
    exact hv hh
  refine lt_of_le_of_ne ?_ hne
  by_contra! hl
  have hneg : deriv (-eval v v.V) (firstTime v v.h) < 0 := by
    rw [(velocity_deriv v hv hs).neg.deriv]; exact neg_neg_of_pos hl
  obtain ⟨z,hz,hi⟩ := ((falls hneg).and (Ioo_mem_nhdsLT hs.1)).exists
  have hb := neg_lt_neg_iff.mp hz
  rw [speed_turn] at hb
  exact hb.not_ge (speed_out v (Ioo_subset_Ico_self hi)).le

theorem wr_eq {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    wr (column₁ v) (column₂ v) s = 1/deriv τ E := by
  have he := (jet v (Ioo_subset_Icc_self hs)).wronskian (drag_pos v hs).ne'
  rw [inverse v (Ioo_subset_Icc_self hs),Real.exp_neg] at he
  rw [wr,(c₂_deriv v hv hs).deriv,(c₁_deriv v hv hs).deriv]
  simp only [column₁,column₂,dc₁,dc₂,eval,Pi.add_apply,Function.comp_apply]
  linear_combination Real.exp s / deriv τ E * he +
    (deriv τ E)⁻¹ * (mul_inv_cancel₀ (Real.exp_ne_zero s))

end Motion

namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

theorem Jet.row_fixed {Y V : Family} {a b t : ℝ → ℝ} {x ε : ℝ}
    (p : Jet Y V a b (E,t x))
    (hy : Y (E,t x) = x) (hd : DX Y (E,t x) ≠ 0) (ht : ContinuousAt t x)
    (he : ε^2 = 1) (hv : 0 < ε*V (E,t x)) :
    fixed Y V a b (E,t x) = V (E,t x)*Response.A (atRow Y V t) (E,x) := by
  have hr := (p.evo.row hy hd ht he hv).2
  have hn := p.positive.ne'
  have hw := p.evo.logarithmic hy hd ht (hy ▸ p.coeff) (hy ▸ p.source) he hv (hr.symm ▸ hn)
  rw [fixed,hy,(derivative_D p.clock).unique
    (((derivative_D (Traversal.smooth_column p.evo p.coeff p.source)).log hn).neg),hw,hr]
  have hl := right_ne_zero_of_mul hv.ne'
  field_simp
  ring

theorem first_fixed {x : ℝ} (hx : x ∈ Ico 0 v.h) :
    fixed v.Y v.V v.a v.b (E,v.out x) = v.V (E,v.out x)*Response.A v.f (E,x) := by
  have hh := Ico_subset_Icc_self hx
  have h : Jet v.Y v.V v.a v.b (E,v.out x) := ⟨v.ko _ hh,by rw [v.yo _ hh]; exact v.ca _ hh,
    by rw [v.yo _ hh]; exact v.cb _ hh,(v.labels hh).1⟩
  exact h.row_fixed (v.yo _ hh) (v.vo _ hx).2 (v.co _ hh) (ε := 1) (by norm_num)
    (by simpa using (v.vo _ hx).1)

theorem last_fixed {x : ℝ} (hx : x ∈ Ico 0 v.h) :
    fixed v.Y v.V v.a v.b (E,v.ret x) = v.V (E,v.ret x)*Response.A v.g (E,x) := by
  have hh := Ico_subset_Icc_self hx
  have h : Jet v.Y v.V v.a v.b (E,v.ret x) := ⟨v.kr _ hh,by rw [v.yr _ hh]; exact v.ca _ hh,
    by rw [v.yr _ hh]; exact v.cb _ hh,(v.labels hh).2⟩
  exact h.row_fixed (v.yr _ hh) (v.vr _ hx).2 (v.cr _ hh) (ε := -1) (by norm_num)
    (by simpa using (v.vr _ hx).1)

theorem launch_A : Response.A v.f (E,0) = 0 ∧ Response.A v.g (E,0) = -deriv τ E := by
  have hz := left_mem_Ico.mpr v.pos
  obtain ⟨d₀,d₁,_⟩ := jets (v.left hz).1.smooth v.initial
  obtain ⟨e₀,e₁,_⟩ := jets (v.right hz).1.smooth v.final
  norm_num [iteratedDeriv_id] at d₀ d₁
  have hm := (energy_derivatives v.duration v.multiplier).1
  have hM : deriv M E = Real.exp (-τ E) := v.multiplier.eq_of_nhds
  have hp : deriv M E ≠ 0 := by rw [hM]; exact Real.exp_ne_zero _
  constructor
  · rw [Response.A,d₁,zero_div]
  · rw [Response.A,e₀,e₁,hm]
    field_simp

theorem c₂_zero : column₂ v 0 = 0 := by
  have he := label_out v (left_mem_Icc.mpr v.pos.le)
  rw [first_zero] at he
  rw [column₂,eval,Function.comp_apply,he,first_fixed v (left_mem_Ico.mpr v.pos),(launch_A v).1,
    mul_zero,zero_div]

theorem c₁_zero (hd : deriv τ E ≠ 0) : column₁ v (τ E) = 0 := by
  have he := label_ret v (left_mem_Icc.mpr v.pos.le)
  rw [last_zero] at he
  simp only [column₁,column₂,eval,Pi.add_apply,Function.comp_apply,he,
    last_fixed v (left_mem_Ico.mpr v.pos),(launch_A v).2]
  field_simp
  ring

theorem linear_equation {f g k : ℝ → ℝ} {t x : ℝ}
    (h : ∀ s ∈ Ioo 0 t, HasDerivAt f (g s) s) (hx : x ∈ Ioo 0 t)
    (he : HasDerivAt g (-g x-k x*f x) x) :
    HasDerivAt (deriv f) (-deriv f x-k x*f x) x := by
  rw [(h x hx).deriv]
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
  exact (h s hs).deriv

/-- Jacobi columns of a physical excursion with positive duration
variation. Both endpoint values come from the physical energy germs. -/
def columns (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E) : Columns where
  t := τ E
  τ := firstTime v v.h
  U := column₁ v
  V := column₂ v
  a := slopeAlong v
  turn := turn v
  uCont := c₁_cont v
  vCont := c₂_cont v
  uDiff := fun _ hs => (c₁_deriv v hv hs).differentiableAt
  vDiff := fun _ hs => (c₂_deriv v hv hs).differentiableAt
  uEq := fun _ hs => linear_equation (fun _ hx => c₁_deriv v hv hx) hs (dc₁_deriv v hv hs)
  vEq := fun _ hs => linear_equation (fun _ hx => c₂_deriv v hv hx) hs (dc₂_deriv v hv hs)
  launch := c₂_zero v
  finish := c₁_zero v hd.ne'
  outgoing := fun s hs => sub_pos.mp ((difference v s).symm ▸ speed_out v hs)
  returning := fun s hs => sub_neg.mp ((difference v s).symm ▸ speed_ret v hs)
  atTurn := sub_eq_zero.mp ((difference v _).trans (speed_turn v))
  ordinary := by
    rw [(c₁_deriv v hv (turn v)).deriv,(c₂_deriv v hv (turn v)).deriv,dc₁,Pi.add_apply]
    exact add_lt_of_neg_left _ (negative_turn v hv)
  positive := by rw [wr_eq v hv (turn v)]; exact one_div_pos.mpr hd

theorem normalization (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E) :
    (columns v hv hd).ρ = 1/deriv τ E := wr_eq v hv (turn v)

end Motion

end FourCycles.Jacobi
