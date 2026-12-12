module

public import FourCycles.StarFields
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Strict trapping between consecutive levels for the auxiliary rational examples

The trapping theorem applies to any given solution segment, in either time
orientation. Global existence and analyticity of a return are separate.
-/

namespace FourCycles.Barriers
open Set Filter
open scoped Topology
noncomputable section

/-- The strict boundary derivative also excludes a later endpoint contact. -/
theorem fence {a b k : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (ha : f a ≤ k)
    (hb : ∀ x ∈ Icc a b, f x = k → g x < 0) :
    ∀ x ∈ Ioc a b, f x < k := by
  have hle : ∀ x ∈ Icc a b, f x ≤ k := fun x hx =>
    image_le_of_deriv_right_lt_deriv_boundary
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Ico_subset_Icc_self hy)).hasDerivWithinAt)
      ha (fun y => hasDerivAt_const y k)
      (fun y hy => hb y (Ico_subset_Icc_self hy)) hx
  intro x hx
  have hx' := Ioc_subset_Icc_self hx
  refine (hle x hx').lt_of_ne ?_
  intro he
  have ht := (hd x hx').tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
  have : 0 ≤ g x := by
    apply ge_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    rw [slope_def_field, he]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (hle y ⟨hy.1.le,hy.2.le.trans hx.2⟩))
      (sub_nonpos.mpr hy.2.le)
  exact (hb x hx' he).not_ge this

/-- Remain inside the chart if a barrier rules out its boundary whenever
the path stays in the closed chart up to the proposed endpoint. -/
theorem stay_inside {a b k : ℝ} {r : ℝ → ℝ}
    (hr : ContinuousOn r (Icc a b)) (hstart : r a < k)
    (hno : ∀ x ∈ Ioc a b, (∀ y ∈ Icc a x, r y ≤ k) → r x ≠ k) :
    ∀ x ∈ Icc a b, r x < k := by
  intro x hx
  by_contra! hh
  have hclosed : IsClosed (Icc a b ∩ r ⁻¹' {k}) :=
    hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcp : IsCompact (Icc a b ∩ r ⁻¹' {k}) :=
    isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have H (y : ℝ) (hy : y ∈ Icc a b) (hky : k ≤ r y) :
      ∃ z ∈ Icc a b ∩ r ⁻¹' {k}, z ≤ y := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc hy.1
      (hr.mono (Icc_subset_Icc_right hy.2)) ⟨hstart.le,hky⟩
    exact ⟨z,⟨⟨hz.1,hz.2.trans hy.2⟩,he⟩,hz.2⟩
  obtain ⟨w,hw,_⟩ := H x hx hh
  obtain ⟨z,⟨hz,he⟩,hfirst⟩ := hcp.exists_isLeast ⟨w,hw⟩
  change r z = k at he
  have haz : a < z := hz.1.lt_of_ne (by intro e; subst z; exact hstart.ne he)
  refine hno z ⟨haz,hz.2⟩ ?_ he
  intro y hy
  by_contra! hky
  obtain ⟨v,hv,hvy⟩ := H y ⟨hy.1,hy.2.trans hz.2⟩ hky.le
  have hzy := (hfirst hv).trans hvy
  rw [le_antisymm hy.2 hzy, he] at hky
  exact lt_irrefl _ hky

namespace Data
variable (A : Data)

def radius (u w : ℝ) : ℝ := Real.sqrt (A.I u w)

theorem radius_sq (hA : A.Good) (u w : ℝ) : A.I u w = (A.radius u w)^2 := by
  have hs : 0 < (A.S:ℝ) := by exact_mod_cast hA.1
  have hj : (A.S:ℝ) ≤ A.J := by exact_mod_cast hA.2.2.1
  have hj' := hs.trans_le hj
  exact (Real.sq_sqrt (by unfold I; positivity)).symm

theorem radius_pos (hA : A.Good) (u w : ℝ) (hp : 0 < A.P u w) :
    0 < A.radius u w := by
  have h0 := Real.sqrt_nonneg (A.I u w)
  refine h0.lt_of_ne ?_
  intro he
  have hz : A.radius u w = 0 := he.symm
  have ⟨hu,hw,_⟩ := A.axes u w hA h0 (A.radius_sq hA u w)
  have hu' : u = 0 := abs_nonpos_iff.mp (hu.trans_eq hz)
  have hw' : w = 0 := abs_nonpos_iff.mp (hw.trans_eq hz)
  simp [P,ev,hu',hw'] at hp

/-- A trajectory segment starting between the indicated levels moves
strictly between them in the chosen orientation and stays in the chart. -/
theorem trapped (hA : A.Good) {s lo hi : ℝ}
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi)
    {a b : ℝ} {u w : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (s * (A.toJet.velU (u x) (w x)/A.D)) x)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (s * (A.toJet.velW (u x) (w x)/A.D)) x)
    (hr : A.radius (u a) (w a) < R)
    (hp : A.P (u a) (w a) ∈ Icc (lo^2) (hi^2)) :
    ∀ x ∈ Ioc a b, A.radius (u x) (w x) < R ∧ A.P (u x) (w x) ∈ Ioo (lo^2) (hi^2) := by
  let p x := A.P (u x) (w x)
  let r x := A.radius (u x) (w x)
  let g x := s * A.dot (u x) (w x)
  have hd : ∀ x ∈ Icc a b, HasDerivAt p (g x) x :=
    fun x hx => A.oriented_derivative (hu x hx) (hw x hx)
  have hc : ContinuousOn r (Icc a b) := by
    have hx : ContinuousOn u (Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
    have hy : ContinuousOn w (Icc a b) := fun x hx => (hw x hx).continuousAt.continuousWithinAt
    exact ((hx.pow 2).add (continuousOn_const.mul (hy.pow 2))).sqrt
  have hh := hl.trans hlh
  have H (x : ℝ) (hx : x ∈ Ioc a b) (hbnd : ∀ y ∈ Icc a x, r y ≤ R) :
      p x ∈ Ioo (lo^2) (hi^2) := by
    have hv : ∀ y ∈ Icc a x, HasDerivAt p (g y) y :=
      fun y hy => hd y ⟨hy.1, hy.2.trans hx.2⟩
    constructor
    · have hf : ∀ y ∈ Icc a x, -p y = -(lo^2) → -g y < 0 := by
        intro y hy hpy
        have hy' : p y = lo^2 := neg_inj.mp hpy
        have pos : 0 < p y := hy'.symm ▸ sq_pos_of_pos hl
        exact neg_neg_of_pos (hin (u y) (w y) (r y) (A.radius_pos hA _ _ pos)
          (hbnd y hy) (A.radius_sq hA _ _) hy')
      exact neg_lt_neg_iff.mp (fence (fun y hy => (hv y hy).fun_neg)
        (neg_le_neg hp.1) hf x ⟨hx.1,le_rfl⟩)
    · have hf : ∀ y ∈ Icc a x, p y = hi^2 → g y < 0 := by
        intro y hy hpy
        have pos : 0 < p y := hpy.symm ▸ sq_pos_of_pos hh
        have := hout (u y) (w y) (r y) (A.radius_pos hA _ _ pos)
          (hbnd y hy) (A.radius_sq hA _ _) hpy
        simpa only [neg_mul,neg_pos] using this
      exact fence hv hp.2 hf x ⟨hx.1,le_rfl⟩
  have hclosed : ∀ x ∈ Icc a b, r x < R := by
    apply stay_inside hc hr
    intro x hx hb he
    have upper := (H x hx hb).2
    have lower := (A.estimates (u x) (w x) hA (by norm_num [R] : 0 < R) le_rfl
      (by rw [A.radius_sq hA]; exact congrArg (fun t : ℝ => t^2) he)).1
    change 999/1000*R^2 < p x at lower
    nlinarith only [upper,lower,hh,hR]
  intro x hx
  exact ⟨hclosed x ⟨hx.1.le,hx.2⟩, H x hx (fun y hy => (hclosed y ⟨hy.1,hy.2.trans hx.2⟩).le)⟩
end Data

namespace Mark
variable (M : Mark)

def u (z : Plane) : ℝ := z.2 - M.m
def w (z : Plane) : ℝ := (z.1 - M.x - M.d * M.u z) / M.T

theorem point_coords (h : M.T ≠ 0) (z : Plane) : M.point (M.u z) (M.w z) = z := by
  ext <;> simp [point,u,w, mul_div_cancel₀ _ h]

theorem chart_derivatives {J : Jet} (hj : M.Realizes J) {z : ℝ → Plane} {t s : ℝ}
    (hz : HasDerivAt z (s • M.params.field.eval (z t)) t) :
    HasDerivAt (fun x => M.u (z x)) (s * (J.velU (M.u (z t)) (M.w (z t))/J.D)) t ∧
    HasDerivAt (fun x => M.w (z x)) (s * (J.velW (M.u (z t)) (M.w (z t))/J.D)) t := by
  have ht : M.T ≠ 0 := (div_pos hj.2.1 hj.1).ne'
  have he := M.velocities J hj (M.u (z t)) (M.w (z t))
  rw [M.point_coords ht] at he
  rw [he] at hz
  have h1 : HasDerivAt (fun x => (z x).1) (s * (M.d * (J.velU (M.u (z t)) (M.w (z t))/J.D)
      + M.T * (J.velW (M.u (z t)) (M.w (z t))/J.D))) t := hz.fst
  have h2 : HasDerivAt (fun x => (z x).2) (s * (J.velU (M.u (z t)) (M.w (z t))/J.D)) t := hz.snd
  have hu : HasDerivAt (fun x => M.u (z x)) _ t := h2.sub_const M.m
  refine ⟨hu, ?_⟩
  convert! (((h1.sub_const M.x).fun_sub (hu.const_mul M.d)).div_const M.T) using 1
  apply (eq_div_iff ht).mpr
  ring

/-- Strict trapping for the original polynomial field. -/
theorem trapped {A : Data} (hj : M.Realizes A.toJet) (hA : A.Good) {s lo hi : ℝ}
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ Data.R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi)
    {a b : ℝ} {z : ℝ → Plane}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (s • M.params.field.eval (z t)) t)
    (hr : A.radius (M.u (z a)) (M.w (z a)) < Data.R)
    (hp : A.P (M.u (z a)) (M.w (z a)) ∈ Icc (lo^2) (hi^2)) :
    ∀ t ∈ Ioc a b, A.radius (M.u (z t)) (M.w (z t)) < Data.R ∧
      A.P (M.u (z t)) (M.w (z t)) ∈ Ioo (lo^2) (hi^2) :=
  A.trapped hA hl hlh hR hin hout
    (fun t ht => (M.chart_derivatives hj (hz t ht)).1)
    (fun t ht => (M.chart_derivatives hj (hz t ht)).2) hr hp

end Mark
end
end FourCycles.Barriers
