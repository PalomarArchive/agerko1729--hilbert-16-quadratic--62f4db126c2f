module

public import FourCycles.SectionJets
public import FourCycles.Cubic

@[expose] public section

/-!
# Response data along an ordinary physical excursion

Use distance in the transverse coordinate, measured from the launch
section toward the turning section. The damping may vanish at the
launch, so no inverse of the folded height is used.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section
open Flight

/-- Passage along both regular branches of an analytic kinetic family.
The reference times are continuous at the turn, where they meet.
Only the reference trajectory needs to be split at its turn. -/
structure Traversal (M τ : ℝ → ℝ) (E : ℝ) (test : ℝ → Prop := fun a => 0 < a) where
  Y : Family
  V : Family
  a : ℝ → ℝ
  b : ℝ → ℝ
  h : ℝ
  pos : 0 < h
  damping : ∀ x ∈ Ioc 0 h, test (a x)
  ca : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω a x
  cb : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω b x
  out : ℝ → ℝ
  ret : ℝ → ℝ
  co : ∀ x ∈ Icc 0 h, ContinuousAt out x
  cr : ∀ x ∈ Icc 0 h, ContinuousAt ret x
  ko : ∀ x ∈ Icc 0 h, Kinetic Y V a b (E, out x)
  kr : ∀ x ∈ Icc 0 h, Kinetic Y V a b (E, ret x)
  yo : ∀ x ∈ Icc 0 h, Y (E, out x) = x
  yr : ∀ x ∈ Icc 0 h, Y (E, ret x) = x
  vo : ∀ x ∈ Ico 0 h, 0 < V (E, out x) ∧ DX Y (E, out x) ≠ 0
  vr : ∀ x ∈ Ico 0 h, V (E, ret x) < 0 ∧ DX Y (E, ret x) ≠ 0
  turn : out h = ret h
  rest : V (E, out h) = 0
  initial : (fun u => atRow Y V out (u,0)) =ᶠ[𝓝 E] id
  final : (fun u => atRow Y V ret (u,0)) =ᶠ[𝓝 E] M
  duration : ContDiffAt ℝ 2 τ E
  multiplier : deriv M =ᶠ[𝓝 E] fun u => Real.exp (-τ u)

variable {M τ : ℝ → ℝ} {E : ℝ}

namespace Traversal
variable {test : ℝ → Prop} {x : ℝ}

section Signed
variable (v : Traversal M τ E test)

def f := atRow v.Y v.V v.out
def g := atRow v.Y v.V v.ret
def U (x : ℝ) := column v.Y v.V v.a v.b (E, v.out x)
def R (x : ℝ) := column v.Y v.V v.a v.b (E, v.ret x)
def t (x : ℝ) := Real.log (v.U x / v.R x)

theorem left (hx : x ∈ Ico 0 v.h) : Law v.f (-v.a) v.b (E,x) ∧ D v.f (E,x) = v.U x := by
  have hw := Ico_subset_Icc_self hx
  have he := (v.ko x hw).row (v.yo _ hw) (v.vo _ hx).2 (v.co _ hw)
    (s := 1) (by norm_num) (by simpa using (v.vo _ hx).1)
  rw [show (fun y => -(1:ℝ) * v.a y) = -v.a by ext; simp] at he
  exact he

theorem right (hx : x ∈ Ico 0 v.h) : Law v.g v.a v.b (E,x) ∧ D v.g (E,x) = v.R x := by
  have hw := Ico_subset_Icc_self hx
  have he := (v.kr x hw).row (v.yr _ hw) (v.vr _ hx).2 (v.cr _ hw)
    (s := -1) (by norm_num) (by simpa using (v.vr _ hx).1)
  simp only [neg_neg, one_mul] at he
  exact he

theorem smooth_column {Y V : Family} {a b : ℝ → ℝ} {q : Plane}
    (h : Kinetic Y V a b q) (ha : ContDiffAt ℝ ω a (Y q)) (hb : ContDiffAt ℝ ω b (Y q)) :
    ContDiffAt ℝ ω (column Y V a b) q :=
  (smooth_D ((h.velocity.pow 2).div_const 2)).sub
    (((hb.comp q h.position).sub ((ha.comp q h.position).mul h.velocity)).mul (smooth_D h.position))

theorem smooth_out (hx : x ∈ Icc 0 v.h) : ContDiffAt ℝ ω (column v.Y v.V v.a v.b) (E,v.out x) :=
  smooth_column (v.ko _ hx) (by rw [v.yo _ hx]; exact v.ca _ hx)
    (by rw [v.yo _ hx]; exact v.cb _ hx)

theorem continuous_U : ContinuousOn v.U (Icc 0 v.h) := fun x hx =>
  ((v.smooth_out hx).continuousAt.comp_of_eq (show ContinuousAt (fun y => (E,v.out y)) x from continuousAt_const.prodMk (v.co _ hx)) rfl).continuousWithinAt

theorem continuous_R : ContinuousOn v.R (Icc 0 v.h) := by
  intro x hx
  have h := smooth_column (v.kr _ hx) (by rw [v.yr _ hx]; exact v.ca _ hx)
    (by rw [v.yr _ hx]; exact v.cb _ hx)
  exact (h.continuousAt.comp_of_eq (show ContinuousAt (fun y => (E,v.ret y)) x from continuousAt_const.prodMk (v.cr _ hx)) rfl).continuousWithinAt

theorem energy_f (hx : x ∈ Icc 0 v.h) : v.f (E,x) = energy v.V (E,v.out x) := atRow_eq (v.yo _ hx)
theorem energy_g (hx : x ∈ Icc 0 v.h) : v.g (E,x) = energy v.V (E,v.ret x) := atRow_eq (v.yr _ hx)

theorem energies : ContinuousOn (fun x => v.f (E,x)) (Icc 0 v.h) ∧
    ContinuousOn (fun x => v.g (E,x)) (Icc 0 v.h) := by
  have hf : ContinuousOn (fun x => energy v.V (E,v.out x)) (Icc 0 v.h) := fun x hx =>
    ((((v.ko _ hx).velocity.continuousAt.pow 2).div_const 2).comp_of_eq
      (show ContinuousAt (fun y => (E,v.out y)) x from continuousAt_const.prodMk (v.co _ hx)) rfl).continuousWithinAt
  have hg : ContinuousOn (fun x => energy v.V (E,v.ret x)) (Icc 0 v.h) := fun x hx =>
    ((((v.kr _ hx).velocity.continuousAt.pow 2).div_const 2).comp_of_eq
      (show ContinuousAt (fun y => (E,v.ret y)) x from continuousAt_const.prodMk (v.cr _ hx)) rfl).continuousWithinAt
  exact ⟨hf.congr fun _ hx => v.energy_f hx, hg.congr fun _ hx => v.energy_g hx⟩

end Signed

variable (v : Traversal M τ E)

theorem order (hx : x ∈ Ico 0 v.h) : v.g (E,x) < v.f (E,x) := by
  have ha : StrictAntiOn (fun x => v.f (E,x) - v.g (E,x)) (Icc 0 v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (v.energies.1.sub v.energies.2)
    rw [interior_Icc]
    intro y hy
    have h₁ := (v.left (Ioo_subset_Ico_self hy)).1
    have h₂ := (v.right (Ioo_subset_Ico_self hy)).1
    have he := (h₁.kinetic.sub h₂.kinetic).deriv
    change deriv ((fun x => v.f (E,x)) - (fun x => v.g (E,x))) y = _ at he
    rw [he]
    simp only [Pi.neg_apply]
    have hd := v.damping y (Ioo_subset_Ioc_self hy)
    linarith only [mul_pos hd h₁.positive, mul_pos hd h₂.positive]
  have hh := right_mem_Icc.mpr v.pos.le
  have he := ha (Ico_subset_Icc_self hx) hh hx.2
  change v.f (E,v.h) - v.g (E,v.h) < v.f (E,x) - v.g (E,x) at he
  rw [v.energy_f hh, v.energy_g hh, v.turn, sub_self] at he
  exact sub_pos.mp he

private theorem label_positive {f : Family} {a b : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hc : ContinuousOn a (Icc 0 x)) (h : ∀ y ∈ Icc 0 x, Law f a b (E,y)) (h₀ : 0 < D f (E,0)) :
    0 < D f (E,x) := by
  let F := fun y => -a y / speed f (E,y)
  have he : ContinuousOn F (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    have hv : ContinuousOn (fun y => speed f (E,y)) (Icc 0 x) := by
      intro y hy
      exact ((continuousAt_const.mul (h y hy).kinetic.continuousAt).sqrt).continuousWithinAt
    exact hc.neg.div hv (fun y hy => (h y hy).positive.ne')
  have hd : ContinuousOn (fun y => D f (E,y)) (uIcc 0 x) := by
    rw [uIcc_of_le hx]
    exact fun y hy => (h y hy).label.continuousAt.continuousWithinAt
  have hl : D f (E,x) = Real.exp (-(∫ y in 0..x, F y)) * D f (E,0) := by
    refine linear_damping (Y := fun y => D f (E,y)) countable_empty he hd ?_
    rw [min_eq_left hx, max_eq_right hx]
    intro y hy
    apply (h _ (Ioo_subset_Icc_self hy.1)).label.congr_deriv
    unfold F
    ring
  rw [hl]
  exact mul_pos (Real.exp_pos _) h₀

theorem variations (w : Traversal M τ E test) (hx : x ∈ Ico 0 w.h) :
    0 < D w.f (E,x) ∧ 0 < D w.g (E,x) := by
  have hz : 0 ∈ Ico 0 w.h := ⟨le_rfl, w.pos⟩
  have hi : ∀ y ∈ Icc 0 x, y ∈ Ico 0 w.h := fun _ hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
  have hc : ContinuousOn w.a (Icc 0 x) := fun _ hy =>
    (w.ca _ (Ico_subset_Icc_self (hi _ hy))).continuousAt.continuousWithinAt
  have h₁ := (jets (w.left hz).1.smooth w.initial).1
  have h₂ := (jets (w.right hz).1.smooth w.final).1
  refine ⟨label_positive hx.1 hc.neg (fun y hy => (w.left (hi _ hy)).1) ?_,
    label_positive hx.1 hc (fun y hy => (w.right (hi _ hy)).1) ?_⟩
  · rw [h₁, deriv_id]
    exact zero_lt_one
  · rw [h₂, w.multiplier.eq_of_nhds]
    exact Real.exp_pos _

theorem branches (hx : x ∈ Ico 0 v.h) : Branches v.f v.g v.a v.b (E,x) :=
  ⟨(v.left hx).1, (v.right hx).1, (v.variations hx).1, (v.variations hx).2, v.order hx⟩

theorem labels (hx : x ∈ Icc 0 v.h) : 0 < v.U x ∧ 0 < v.R x := by
  have hopen (y : ℝ) (hy : y ∈ Ico 0 v.h) : 0 < v.U y ∧ 0 < v.R y := by
    rw [← (v.left hy).2, ← (v.right hy).2]
    exact ⟨(v.branches hy).df, (v.branches hy).dg⟩
  rcases hx.2.lt_or_eq with hlt | rfl
  · exact hopen _ ⟨hx.1, hlt⟩
  have hm : StrictMonoOn v.R (Icc 0 v.h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) v.continuous_R
    rw [interior_Icc]
    intro y hy
    have h := v.branches (Ioo_subset_Ico_self hy)
    have he : v.R =ᶠ[𝓝 y] fun t => D v.g (E,t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact (v.right (Ioo_subset_Ico_self ht)).2.symm
    rw [(h.right.label.congr_of_eventuallyEq he).deriv]
    exact mul_pos (v.damping _ (Ioo_subset_Ioc_self hy)) (div_pos h.dg h.right.positive)
  have hp := (hopen 0 ⟨le_rfl,v.pos⟩).2.trans (hm (left_mem_Icc.mpr v.pos.le) hx v.pos)
  exact ⟨by unfold U; rw [v.turn]; exact hp, hp⟩

theorem t_eq (hx : x ∈ Ico 0 v.h) : v.t x = remaining v.f v.g (E,x) := by
  rw [t, remaining, (v.left hx).2, (v.right hx).2]

theorem cont : ContinuousOn v.t (Icc 0 v.h) :=
  (v.continuous_U.div v.continuous_R (fun _ hx => (v.labels hx).2.ne')).log
    (fun _ hx => (div_pos (v.labels hx).1 (v.labels hx).2).ne')

def rate (x : ℝ) := -v.a x * (1 / speed v.f (E,x) + 1 / speed v.g (E,x))

theorem clock (hx : x ∈ Ioo 0 v.h) : HasDerivAt v.t (v.rate x) x := by
  apply (v.branches (Ioo_subset_Ico_self hx)).clock.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact v.t_eq (Ioo_subset_Ico_self hy)

theorem rate_neg (hx : x ∈ Ioo 0 v.h) : v.rate x < 0 := by
  have h := v.branches (Ioo_subset_Ico_self hx)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (v.damping _ (Ioo_subset_Ioc_self hx)))
    (add_pos (one_div_pos.mpr h.left.positive) (one_div_pos.mpr h.right.positive))

theorem decreasing : StrictAntiOn v.t (Icc 0 v.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.cont
  rw [interior_Icc]
  exact fun x hx => (v.clock hx).deriv.symm ▸ v.rate_neg hx

theorem stop : v.t v.h = 0 := by simp [t, U, R, v.turn]

include v in
theorem energy_bounds : 0 < M E ∧ M E < E := by
  have h := v.branches (left_mem_Ico.mpr v.pos)
  have hf : v.f (E,0) = E := v.initial.eq_of_nhds
  have hg : v.g (E,0) = M E := v.final.eq_of_nhds
  exact ⟨hg ▸ h.right.pos, by rw [← hg]; exact h.order.trans_eq hf⟩

theorem start : v.t 0 = τ E := by
  have hz := left_mem_Ico.mpr v.pos
  rw [v.t_eq hz]
  exact (at_launch (v.left hz).1.smooth (v.right hz).1.smooth v.initial v.final
    v.duration v.multiplier v.energy_bounds.1 v.energy_bounds.2).1

include v in
theorem duration_pos : 0 < τ E := by
  have h := v.decreasing (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rwa [v.stop, v.start] at h

/-- Inverse of remaining time on the entire excursion. -/
def X : ℝ → ℝ := Function.invFunOn v.t (Icc 0 v.h)

theorem onto : SurjOn v.t (Icc 0 v.h) (Icc 0 (τ E)) := by
  simpa only [v.stop, v.start] using! intermediate_value_Icc' v.pos.le v.cont

theorem XT (hx : x ∈ Icc 0 v.h) : v.X (v.t x) = x :=
  v.decreasing.injOn.leftInvOn_invFunOn hx

theorem TX (hx : x ∈ Icc 0 (τ E)) : v.t (v.X x) = x := v.onto.rightInvOn_invFunOn hx
theorem X_mem (hx : x ∈ Icc 0 (τ E)) : v.X x ∈ Icc 0 v.h := v.onto.mapsTo_invFunOn hx

theorem X_regular (hx : x ∈ Ioc 0 (τ E)) : v.X x ∈ Ico 0 v.h := by
  have hw := Ioc_subset_Icc_self hx
  have hh := v.X_mem hw
  refine ⟨hh.1, lt_of_le_of_ne hh.2 ?_⟩
  intro he
  have h := v.TX hw
  rw [he, v.stop] at h
  exact hx.1.ne h

theorem X_interior (hx : x ∈ Ioo 0 (τ E)) : v.X x ∈ Ioo 0 v.h := by
  have h := v.X_regular (Ioo_subset_Ioc_self hx)
  refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
  intro he
  have hh := v.TX (Ioo_subset_Icc_self hx)
  rw [← he, v.start] at hh
  exact hx.2.ne' hh

theorem X_cont : ContinuousOn v.X (Icc 0 (τ E)) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨v.t '' (Icc 0 v.h ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn (v.cont.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨v.X x, ⟨v.X_mem h.2, h.1⟩, v.TX h.2⟩, h.2⟩
  · rintro ⟨⟨w, hw, rfl⟩, hx⟩
    exact ⟨show v.X (v.t w) ∈ u by rw [v.XT hw.1]; exact hw.2, hx⟩

theorem X_deriv (hx : x ∈ Ioo 0 (τ E)) : HasDerivAt v.X (v.rate (v.X x))⁻¹ x := by
  have hh := v.X_interior hx
  have hnear := Icc_mem_nhds hx.1 hx.2
  exact HasDerivAt.of_local_left_inverse (v.X_cont.continuousAt hnear) (v.clock hh)
    (v.rate_neg hh).ne (Filter.Eventually.mono hnear (fun _ hy => v.TX hy))

def z (t : ℝ) := ratio v.f v.g (E,v.X t)
def T (t : ℝ) := one v.f v.g (E,v.X t)
def G (t : ℝ) := two v.f v.g (E,v.X t)

theorem z_bounds (hx : x ∈ Ioc 0 (τ E)) : 0 < v.z x ∧ v.z x < 1 := by
  have hh := (v.branches (v.X_regular hx)).speeds
  exact Response.z_bounds hh.1 hh.2

/-- Response equations (3.8) on open time. -/
theorem response (hx : x ∈ Ioo 0 (τ E)) :
    HasDerivAt v.T (v.T x / (2*v.z x) - B x (v.z x)) x ∧
    HasDerivAt v.G (v.G x / v.z x + C x (v.z x)) x := by
  have hh := v.X_interior hx
  have hy := Ioo_subset_Ico_self hh
  have h := v.branches hy
  have hxt := v.X_deriv hx
  have he := (v.t_eq hy).symm.trans (v.TX (Ioo_subset_Icc_self hx))
  have hn := (v.rate_neg hh).ne
  constructor
  · apply (h.first.comp x hxt).congr_deriv
    rw [he]
    exact mul_inv_cancel_right₀ hn _
  · apply (h.second.comp x hxt).congr_deriv
    rw [he]
    exact mul_inv_cancel_right₀ hn _

theorem data :
    let p := Real.sqrt (2*E)
    let n := Real.sqrt (2*M E)
    v.z (τ E) = Response.z p n ∧
    v.T (τ E) = Response.T (Q (τ E) p n) (deriv τ E) ∧
    v.G (τ E) = Response.G (Q (τ E) p n) (deriv τ E) (iteratedDeriv 2 τ E) := by
  have hz := left_mem_Ico.mpr v.pos
  have he : v.X (τ E) = 0 := by rw [← v.start, v.XT (left_mem_Icc.mpr v.pos.le)]
  unfold z T G
  rw [he]
  exact (at_launch (v.left hz).1.smooth (v.right hz).1.smooth v.initial v.final
    v.duration v.multiplier v.energy_bounds.1 v.energy_bounds.2).2

/-- Package the actual kinetic family as the arc of a direct comparison
once the regular turn expansion is established. -/
def arcOfExpansion
    (he : ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 (τ E)) ∧
      ∀ x ∈ Ioc 0 (τ E), v.z x = x/6+x^3*w x) : Cubic.Arc M E where
  τ := τ
  duration_pos := v.duration_pos
  smooth := v.duration
  energy := v.multiplier
  p := Real.sqrt (2*E)
  n := Real.sqrt (2*M E)
  n_pos := Real.sqrt_pos.mpr (mul_pos zero_lt_two v.energy_bounds.1)
  p_gt := Real.sqrt_lt_sqrt (mul_nonneg zero_le_two v.energy_bounds.1.le)
    (mul_lt_mul_of_pos_left v.energy_bounds.2 zero_lt_two)
  launch := by rw [Real.sq_sqrt (by linarith [v.energy_bounds.1, v.energy_bounds.2])]; ring
  terminal := by rw [Real.sq_sqrt (by linarith [v.energy_bounds.1])]; ring
  z := v.z
  T := v.T
  G := v.G
  z_eq := v.data.1
  T_eq := v.data.2.1
  G_eq := v.data.2.2
  z_pos := fun _ hx => (v.z_bounds hx).1
  expansion := he
  response := fun _ hx => (v.response hx).2

end Traversal
end
end FourCycles.Response
