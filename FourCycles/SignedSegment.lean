module

public import FourCycles.SignedClock
public import FourCycles.SignedCurve
public import FourCycles.MeasuredCurve

@[expose] public section

/-!
# The positive-time part of the signed excursion

The inverse clock extends to zero on a closed interval, ending
either at the first zero of remaining duration or at the turn.
The comparison uses only the part preceding this endpoint.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response.Trial
noncomputable section
variable {M τ : ℝ → ℝ} {E x l t : ℝ}

structure Segment (w : Trial M τ E) (l : ℝ) where
  fold : Fold w l
  h : ℝ
  bound : h ∈ Ioc 0 l
  stop : w.t h = 0
  edge : h = w.h ∨ (h < l ∧ 0 < gap w h)

theorem Fold.segment {w : Trial M τ E} (hf : Fold w l) (hd : 0 < τ E) :
    Nonempty (Segment w l) := by
  obtain ⟨s,hs,ht,he⟩ := hf.middle hd
  exact ⟨⟨hf,s,hs,ht,he⟩⟩

namespace Segment
variable {w : Trial M τ E} (v : Segment w l)

theorem pos : 0 < v.h := v.bound.1
theorem inside : v.h ≤ w.h := v.bound.2.trans v.fold.end_le
theorem decreasing : StrictAntiOn w.t (Icc 0 v.h) :=
  v.fold.falling.mono (Icc_subset_Icc_right v.bound.2)
theorem cont : ContinuousOn w.t (Icc 0 v.h) := v.fold.cont.mono (Icc_subset_Icc_right v.inside)
theorem regular (hx : x ∈ Ico 0 v.h) : x ∈ Ico 0 w.h := ⟨hx.1,hx.2.trans_le v.inside⟩
theorem damping (x : ℝ) (hx : x ∈ Ioo 0 v.h) : 0 < w.a x := v.fold.before x ⟨hx.1,hx.2.trans_le v.bound.2⟩

theorem branches (hx : x ∈ Ico 0 v.h) : Branches w.f w.g w.a w.b (E,x) := by
  have hr := v.regular hx
  have hh : 0 ≤ gap w v.h := by
    rcases v.edge with ht | he
    · rw [ht,gap,rest_f,rest_g,sub_self]
    exact he.2.le
  have h := v.fold.descending ⟨hx.1,(hx.2.trans_le v.bound.2).le⟩ (Ioc_subset_Icc_self v.bound) hx.2
  exact ⟨(w.left hr).1,(w.right hr).1,(w.variations hr).1,(w.variations hr).2,sub_pos.mp (hh.trans_lt h)⟩

theorem rate_neg (hx : x ∈ Ioo 0 v.h) : rate w x < 0 := by
  have h := v.branches (Ioo_subset_Ico_self hx)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (v.damping _ hx))
    (add_pos (one_div_pos.mpr h.left.positive) (one_div_pos.mpr h.right.positive))

include v in
theorem energy_bounds : 0 < M E ∧ M E < E := by
  have h := v.branches (left_mem_Ico.mpr v.pos)
  have hf : w.f (E,0) = E := w.initial.eq_of_nhds
  have hg : w.g (E,0) = M E := w.final.eq_of_nhds
  exact ⟨hg ▸ h.right.pos, by rw [← hg]; exact h.order.trans_eq hf⟩

include v in
theorem duration_pos : 0 < τ E := by
  have h := v.decreasing (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rwa [v.stop, start w] at h

/-- Inverse of remaining time on the part up to zero partial duration. -/
def X : ℝ → ℝ := Function.invFunOn w.t (Icc 0 v.h)

theorem onto : SurjOn w.t (Icc 0 v.h) (Icc 0 (τ E)) := by
  simpa only [v.stop, w.start] using! intermediate_value_Icc' v.pos.le v.cont

theorem XT (hx : x ∈ Icc 0 v.h) : v.X (w.t x) = x :=
  v.decreasing.injOn.leftInvOn_invFunOn hx

theorem TX (hx : x ∈ Icc 0 (τ E)) : w.t (v.X x) = x := v.onto.rightInvOn_invFunOn hx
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
  rw [← he, w.start] at hh
  exact hx.2.ne' hh

theorem X_cont : ContinuousOn v.X (Icc 0 (τ E)) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨w.t '' (Icc 0 v.h ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn (v.cont.mono inter_subset_left)).isClosed, ?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨v.X x, ⟨v.X_mem h.2, h.1⟩, v.TX h.2⟩, h.2⟩
  · rintro ⟨⟨y, hw, rfl⟩, hx⟩
    exact ⟨show v.X (w.t y) ∈ u by rw [v.XT hw.1]; exact hw.2, hx⟩

theorem X_deriv (hx : x ∈ Ioo 0 (τ E)) : HasDerivAt v.X (w.rate (v.X x))⁻¹ x := by
  have hh := v.X_interior hx
  have hnear := Icc_mem_nhds hx.1 hx.2
  exact HasDerivAt.of_local_left_inverse (v.X_cont.continuousAt hnear) (clock w ⟨hh.1,hh.2.trans_le v.inside⟩)
    (v.rate_neg hh).ne (Filter.Eventually.mono hnear (fun _ hy => v.TX hy))

def z (t : ℝ) := ratio w.f w.g (E,v.X t)
def T (t : ℝ) := one w.f w.g (E,v.X t)
def G (t : ℝ) := two w.f w.g (E,v.X t)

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
  have he := (t_eq w (v.regular hy)).symm.trans (v.TX (Ioo_subset_Icc_self hx))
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
  have he : v.X (τ E) = 0 := by rw [← w.start, v.XT (left_mem_Icc.mpr v.pos.le)]
  unfold z T G
  rw [he]
  exact (at_launch (w.left (v.regular hz)).1.smooth (w.right (v.regular hz)).1.smooth w.initial w.final
    w.duration w.multiplier v.energy_bounds.1 v.energy_bounds.2).2

def force (_v : Segment w l) (x : ℝ) := -w.b x / w.a x
def slope (x : ℝ) := deriv v.force x / w.a x
def p (t : ℝ) := speed w.f (E,v.X t)
def n (t : ℝ) := speed w.g (E,v.X t)
def σ (t : ℝ) := v.force (v.X t) * (v.p t + v.n t) / (4 * (v.p t * v.n t))
def input (t : ℝ) := v.slope (v.X t)

theorem force_smooth (hx : x ∈ Ioo 0 v.h) : ContDiffAt ℝ ω v.force x :=
  ((w.cb _ (Ico_subset_Icc_self (v.regular (Ioo_subset_Ico_self hx)))).neg).div (w.ca _ (Ico_subset_Icc_self (v.regular (Ioo_subset_Ico_self hx)))) (v.damping x hx).ne'

theorem slope_eq (hx : x ∈ Ioo 0 v.h) :
    discriminant w.a w.b x = w.a x^3 * (1/4-v.slope x) := by
  have ha := (w.ca _ (Ico_subset_Icc_self (v.regular (Ioo_subset_Ico_self hx)))).differentiableAt (by simp)
  have hb := (w.cb _ (Ico_subset_Icc_self (v.regular (Ioo_subset_Ico_self hx)))).differentiableAt (by simp)
  have hn := (v.damping x hx).ne'
  have he := (hb.hasDerivAt.neg.fun_div ha.hasDerivAt hn).deriv
  change deriv v.force x = _ at he
  rw [slope,he,discriminant,Pi.neg_apply]
  field_simp
  ring

theorem velocities (ht : t ∈ Ioc 0 (τ E)) : 0 < v.n t ∧ v.n t < v.p t :=
  (v.branches (v.X_regular ht)).speeds

theorem z_eq (t : ℝ) : v.z t = (v.p t - v.n t)/(v.p t + v.n t) := rfl

theorem speed_derivatives (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt v.p ((v.force (v.X t) + v.p t) * v.n t / (v.p t + v.n t)) t ∧
    HasDerivAt v.n ((v.force (v.X t) - v.n t) * v.p t / (v.p t + v.n t)) t := by
  have hx := v.X_interior ht
  have hs := v.branches (Ioo_subset_Ico_self hx)
  have hp := hs.left.positive.ne'
  have hn := hs.right.positive.ne'
  have ha := (v.damping _ hx).ne'
  have hsum := (add_pos hs.left.positive hs.right.positive).ne'
  have hsum' := (add_pos hs.right.positive hs.left.positive).ne'
  have ke := (((hs.left.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero hs.left.pos.ne')).comp t (v.X_deriv ht))
  have kn := (((hs.right.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero hs.right.pos.ne')).comp t (v.X_deriv ht))
  change HasDerivAt v.p (2 * (-w.a (v.X t) * v.p t + w.b (v.X t)) / (2*v.p t) * (w.rate (v.X t))⁻¹) t at ke
  change HasDerivAt v.n (2 * (w.a (v.X t) * v.n t + w.b (v.X t)) / (2*v.n t) * (w.rate (v.X t))⁻¹) t at kn
  refine ⟨ke.congr_deriv ?_,kn.congr_deriv ?_⟩ <;> unfold p n rate force <;> field_simp <;> ring

theorem force_derivative (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt (v.force ∘ v.X) (-v.input t * v.p t * v.n t / (v.p t + v.n t)) t := by
  have hx := v.X_interior ht
  have h := (v.force_smooth hx).differentiableAt (by simp)
  apply (h.hasDerivAt.comp t (v.X_deriv ht)).congr_deriv
  have ha := (v.damping _ hx).ne'
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  have hp' := hn.trans hp
  change deriv v.force (v.X t) * (-w.a (v.X t)*(1/v.p t+1/v.n t))⁻¹ = _
  unfold input slope
  field_simp
  ring

/-- Response equations of Lemma 3.5. -/
theorem input_equations (ht : t ∈ Ioo 0 (τ E)) :
    HasDerivAt v.z ((1-(v.z t)^2)*(1/2-2*v.z t*v.σ t)) t ∧
    HasDerivAt v.σ (-(1+3*(v.z t)^2)*(v.σ t)^2+v.z t*v.σ t-v.input t/4) t := by
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  obtain ⟨hd,he⟩ := v.speed_derivatives ht
  have hv := (add_pos (hn.trans hp) hn).ne'
  have h := hd.add he
  have hP := hn.trans hp
  have hσ := ((v.force_derivative ht).mul h).fun_div ((hd.mul he).const_mul 4)
    (by change 4 * (v.p t * v.n t) ≠ 0; positivity)
  refine ⟨((hd.sub he).fun_div h hv).congr_deriv ?_, hσ.congr_deriv ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply,σ,v.z_eq]
    field_simp
    ring
  · simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply,σ,v.z_eq]
    field_simp
    ring

theorem T_cont : ContinuousOn v.T (Ioc 0 (τ E)) := by
  intro t ht
  have hx := v.X_regular ht
  have h := v.branches hx
  have hc : ContinuousAt (fun x => scale w.f w.g (E,x)) (v.X t) :=
    ((Real.continuous_exp.continuousAt.comp (h.clock.continuousAt.div_const 2)).mul
      (continuousAt_const.mul (h.left.kinetic.continuousAt.sub h.right.kinetic.continuousAt))).div
      h.left.label.continuousAt h.df.ne'
  exact ((w.variation_cont (v.regular hx)).mul hc).comp_continuousWithinAt ((v.X_cont.mono Ioc_subset_Icc_self) t ht)

theorem T_neg (ht : t ∈ Ioc 0 (τ E)) : v.T t < 0 := by
  have hx := v.X_regular ht
  have hv := v.fold.negative ⟨hx.1,hx.2.trans_le v.bound.2⟩
  have h := v.branches hx
  exact mul_neg_of_neg_of_pos hv (div_pos
    (mul_pos (Real.exp_pos _) (mul_pos zero_lt_two (sub_pos.mpr h.order))) h.df)

theorem z_cont : ContinuousOn v.z (Ioc 0 (τ E)) := by
  intro t ht
  have hx := v.X_regular ht
  have h := v.branches hx
  have hp : ContinuousAt (fun x => speed w.f (E,x)) (v.X t) :=
    (continuousAt_const.mul h.left.kinetic.continuousAt).sqrt
  have hn : ContinuousAt (fun x => speed w.g (E,x)) (v.X t) :=
    (continuousAt_const.mul h.right.kinetic.continuousAt).sqrt
  exact ((hp.sub hn).div (hp.add hn) (add_pos h.left.positive h.right.positive).ne').comp_continuousWithinAt
    ((v.X_cont.mono Ioc_subset_Icc_self) t ht)

theorem X_lim : Tendsto v.X (𝓝[>] 0) (𝓝[<] v.h) := by
  have he : v.X 0 = v.h := by rw [← v.stop,v.XT (right_mem_Icc.mpr v.pos.le)]
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := v.X_cont 0 (left_mem_Icc.mpr v.duration_pos.le)
    rw [ContinuousWithinAt,he] at ht
    exact ht.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT v.duration_pos))
  · filter_upwards [Ioc_mem_nhdsGT v.duration_pos] with t ht
    exact (v.X_regular ht).2

def signed (hs : ∀ᶠ t in 𝓝[>] 0, t/4 < v.z t ∧ v.σ t < 1/(2*t)) :
    Order.Signed (τ E) :=
  ⟨v.z,v.σ,v.input,fun _ ht => v.z_bounds ht,v.z_cont,fun _ ht => (v.input_equations ht).1,
    fun _ ht => (v.input_equations ht).2,v.T,v.T_cont,fun _ ht => (v.response ht).1,fun _ ht => v.T_neg ht,hs⟩

end Segment
end
end FourCycles.Response.Trial
