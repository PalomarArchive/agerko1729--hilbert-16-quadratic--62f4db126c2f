module

public import FourCycles.JacobiTest

@[expose] public section

/-!
# Curvature order at the turn and on the two legs (Lemma 15.7)

Violation of the turn order would force a descent of the rate ratio.
An energy estimate requires more time than is available on the exterior
outgoing arc. The last declarations assemble this criterion with the
matched-flight estimates of §§14–15.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

/-! ## Excluding maxima of the curvature ratio (Lemma 15.7) -/

private theorem interior_max {H : ℝ → ℝ} {b x : ℝ}
    (hc : ContinuousOn H (Icc 0 b)) (hx : x ∈ Ioo 0 b)
    (h₀ : H 0 < H x) (h₁ : H b < H x) :
    ∃ y ∈ Ioo 0 b, H x ≤ H y ∧ IsLocalMax H y := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, Ioo_subset_Icc_self hx⟩ hc
  have hxy : H x ≤ H y := hmax (Ioo_subset_Icc_self hx)
  have h₀y : 0 < y := hy.1.lt_of_ne (fun he => (h₀.trans_le hxy).ne (congrArg H he))
  have hyb : y < b := hy.2.lt_of_ne (fun he => (h₁.trans_le hxy).ne' (congrArg H he))
  exact ⟨y, ⟨h₀y, hyb⟩, hxy, hmax.isLocalMax (Icc_mem_nhds h₀y hyb)⟩

private theorem second_at_max {H : ℝ → ℝ} {x : ℝ} (hm : IsLocalMax H x)
    (hc : ContinuousAt H x) : deriv (deriv H) x ≤ 0 := by
  by_contra! hh
  have hmin := isLocalMin_of_deriv_deriv_pos hh hm.deriv_eq_zero hc
  have he : H =ᶠ[𝓝 x] fun _ => H x := by
    filter_upwards [hm, hmin] with r h₁ h₂
    exact le_antisymm h₁ h₂
  have hzero := he.deriv.deriv_eq
  simp at hzero
  exact hh.ne' hzero

/-- In the late branch the comparison function can be restarted at a
putative maximum, with negative derivative in outward distance there. -/
structure Replacement (x y : ℝ) where
  G : ℝ → ℝ
  cont : ContinuousOn G (Icc 0 x)
  start : G 0 < 1
  finish : G x = y
  outward : deriv G x < 0
  noMaximum : ∀ r ∈ Ioo 0 x, ¬ IsLocalMax G r

theorem Replacement.impossible {x y : ℝ} (g : Replacement x y) (hx : 0 < x) (hy : 1 ≤ y) :
    False := by
  have hd := (differentiableAt_of_deriv_ne_zero g.outward.ne).hasDerivAt
  have hm := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE x)).eventually
    (eventually_lt_nhds g.outward)
  obtain ⟨r, hs, hr⟩ := (hm.and (Ioo_mem_nhdsLT hx)).exists
  have hg : g.G x < g.G r := by
    have hs' : (g.G r - g.G x) / (r-x) < 0 := by simpa [slope, div_eq_inv_mul] using hs
    rw [div_lt_iff_of_neg (sub_neg.mpr hr.2), zero_mul, sub_pos] at hs'
    exact hs'
  have h₀ : g.G 0 < g.G r := ((g.start.trans_le hy).trans_eq g.finish.symm).trans hg
  obtain ⟨u, hu, _, hu'⟩ := interior_max g.cont hr h₀ hg
  exact g.noMaximum u hu hu'

/-- On the rising-slope portion `H = (Ze/Zi)^(1/5)`. The remaining
portion may have nonpositive interior curvature. The local hypotheses
refer only to the smooth stationary test or to a replacement there. -/
structure CurvatureOrder (F : ℝ → ℝ) (b : ℝ) where
  d : ℝ
  H : ℝ → ℝ
  cont : ContinuousOn H (Ico 0 d)
  start : H 0 < 1
  earlyPos : ∀ x ∈ Ioo 0 d, 0 < F x → 1 < H x
  earlyNeg : ∀ x ∈ Ioo 0 d, F x < 0 → H x < 1
  stationary : ∀ x ∈ Ioo 0 d, 1 ≤ H x → deriv H x = 0 →
    0 < deriv (deriv H) x ∨ Nonempty (Replacement x (H x))
  late : ∀ x ∈ Ioo 0 b, d ≤ x → 0 ≤ F x

/-- The third derivative can change sign only from negative to positive
in outward order. No bound is needed beyond the specified endpoint `b`. -/
theorem CurvatureOrder.order {F : ℝ → ℝ} {b : ℝ} (c : CurvatureOrder F b) :
    LastPositive F b := by
  intro x y hx hxy hy hp
  rcases le_or_gt c.d y with hlate | hearly
  · exact c.late y ⟨hx.trans hxy, hy⟩ hlate
  by_contra! hn
  have h₁ := c.earlyPos x ⟨hx, hxy.trans hearly⟩ hp
  have h₂ := c.earlyNeg y ⟨hx.trans hxy, hearly⟩ hn
  have hc := c.cont.mono (show Icc (0 : ℝ) y ⊆ Ico 0 c.d from
    fun _ hz => ⟨hz.1, hz.2.trans_lt hearly⟩)
  obtain ⟨r, hr, hxr, hm⟩ := interior_max hc ⟨hx, hxy⟩ (c.start.trans h₁) (h₂.trans h₁)
  have hval := h₁.le.trans hxr
  rcases c.stationary r ⟨hr.1, hr.2.trans hearly⟩ hval hm.deriv_eq_zero with hh | hg
  · exact hh.not_ge (second_at_max hm (hc.continuousAt (Icc_mem_nhds hr.1 hr.2)))
  · obtain ⟨g⟩ := hg
    exact g.impossible hr.1 hval

/-! ## The forbidden descent in Lemma 15.7 -/

private theorem first_descent {B : ℝ → ℝ} {T v : ℝ} (ht : 0 < T)
    (hc : ContinuousOn B (Icc 0 T)) (hv : v < B 0) (hw : B T < v) :
    ∃ x ∈ Ioo 0 T, B x = v ∧ ∀ u ∈ Ico 0 x, v < B u := by
  let S := Icc 0 T ∩ B ⁻¹' Iic v
  have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc v
  obtain ⟨x, hx, hmin⟩ := hs.exists_isLeast (show S.Nonempty from ⟨T, ⟨ht.le, le_rfl⟩, hw.le⟩)
  have hx₁ : 0 < x := hx.1.1.lt_of_ne (by rintro rfl; exact hv.not_ge hx.2)
  have hb : B x = v := by
    obtain ⟨u, hu, hvu⟩ := intermediate_value_Icc' hx₁.le
      (hc.mono (Icc_subset_Icc_right hx.1.2)) ⟨hx.2, hv.le⟩
    have hm : x ≤ u := hmin ⟨⟨hu.1, hu.2.trans hx.1.2⟩, hvu.le⟩
    rwa [le_antisymm hu.2 hm] at hvu
  have hx₂ : x < T := hx.1.2.lt_of_ne (fun h => hw.ne (h ▸ hb))
  refine ⟨x, ⟨hx₁, hx₂⟩, hb, ?_⟩
  intro u hu
  by_contra! h
  exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans hx.1.2⟩, h⟩)

/-- The square-root descent requires both a small deficit and a long flight. -/
theorem descent_bounds {B : ℝ → ℝ} {T δ : ℝ} (ht : 0 < T) (hδ : 0 < δ)
    (h₀ : 1 < B 0) (h₁ : B T = 1)
    (hc : ContinuousOn B (Icc 0 T)) (hd : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ B x)
    (hd' : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ (deriv B) x)
    (hsmall : -deriv B 0 ≤ (B 0 - (B 0)⁻¹)/10)
    (hacc : ∀ x ∈ Ioo 0 T, Real.sqrt (B 0) < B x →
      δ * (B x - 1/(B x)^3) ≤ deriv (deriv B) x) :
    δ < 1/75 ∧ 5/2 < T := by
  have hB : 0 < B 0 := lt_trans zero_lt_one h₀
  let v := Real.sqrt (B 0)
  have hv₂ : v^2 = B 0 := Real.sq_sqrt hB.le
  have hv : 1 < v := by nlinarith only [hv₂, Real.sqrt_nonneg (B 0), h₀]
  obtain ⟨p, hp, heq, hbefore⟩ := first_descent (v := v) ht hc
    (by nlinarith only [hv, hv₂]) (by rwa [h₁])
  have hsub : Icc (0 : ℝ) p ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt hp.2⟩
  have hpos : ∀ x ∈ Icc (0 : ℝ) p, 1 < B x := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hxp
    · rwa [heq]
    · exact hv.trans (hbefore x ⟨hx.1, hxp⟩)
  have hh : ∀ x ∈ Ioo (0 : ℝ) p,
      δ * (B x - 1/(B x)^3) ≤ deriv (deriv B) x :=
    fun x hx => hacc x ⟨hx.1, hx.2.trans hp.2⟩ (hbefore x ⟨hx.1.le, hx.2⟩)
  have hcont : ContinuousOn (deriv B) (Icc 0 p) := fun x hx =>
    (hd' x (hsub hx)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv B) (Icc 0 p) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    have hb := hpos x (Ioo_subset_Icc_self hx)
    have hg : 1 / (B x)^3 < 1 := by
      rw [div_lt_one (by positivity)]
      exact one_lt_pow₀ hb (by norm_num)
    exact (mul_pos hδ (sub_pos.mpr (hg.trans hb))).trans_le (hh x hx)
  have hneg : ∀ x ∈ Ico (0 : ℝ) p, deriv B x < 0 := by
    intro x hx
    obtain ⟨y, hy, hh'⟩ := exists_hasDerivAt_eq_slope B (deriv B) hx.2
      (hc.mono (Icc_subset_Icc hx.1 hp.2.le))
      (fun y hy => (hd y ⟨hx.1.trans hy.1.le, hy.2.trans hp.2⟩).hasDerivAt)
    have hm := hmono ⟨hx.1, hx.2.le⟩ ⟨hx.1.trans hy.1.le, hy.2.le⟩ hy.1
    rw [hh', heq] at hm
    exact hm.trans (div_neg_of_neg_of_pos (sub_neg.mpr (hbefore x hx)) (sub_pos.mpr hx.2))
  let E := fun x => (deriv B x)^2 - δ * ((B x)^2 + 1/(B x)^2)
  have hE : ∀ x ∈ Icc (0 : ℝ) p, HasDerivAt E
      (2 * deriv B x * (deriv (deriv B) x - δ*(B x - 1/(B x)^3))) x := by
    intro x hx
    have hn := (zero_lt_one.trans (hpos x hx)).ne'
    have hx' := ((hd x (hsub hx)).hasDerivAt).pow 2
    have hy' := ((hd' x (hsub hx)).hasDerivAt).pow 2
    convert! hy'.sub ((hx'.add ((hasDerivAt_const x (1 : ℝ)).div hx'
      (pow_ne_zero _ hn))).const_mul δ) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hdec : AntitoneOn E (Icc 0 p) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hE x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hE x (Ioo_subset_Icc_self hx)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [hneg x ⟨hx.1.le, hx.2⟩]) (sub_nonneg.mpr (hh x hx))
  have henergy := hdec ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1.le
  unfold E at henergy
  rw [heq, hv₂] at henergy
  have ha := hneg 0 ⟨le_rfl, hp.1⟩
  have hG : 0 < B 0 - (B 0)⁻¹ := by linarith only [ha, hsmall]
  constructor
  · have hi : 0 < B 0 + (B 0)⁻¹ - 2 := by
      have he : B 0 + (B 0)⁻¹ - 2 = (B 0-1)^2 / B 0 := by field_simp; ring
      rw [he]; positivity
    have he : (B 0)^2 + 1/(B 0)^2 - B 0 - 1/B 0 =
        3/4 * (B 0 - (B 0)⁻¹)^2 + (B 0 + (B 0)⁻¹ - 2)^2/4 := by field_simp; ring
    have hgap : 3/4 * δ * (B 0 - (B 0)⁻¹)^2 < (deriv B 0)^2 := by
      nlinarith only [henergy, sq_nonneg (deriv B p), congrArg (δ * ·) he,
        mul_pos hδ (sq_pos_of_pos hi)]
    by_contra! hg
    nlinarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (B 0 - (B 0)⁻¹)), hgap,
      pow_le_pow_left₀ (neg_nonneg.mpr ha.le) hsmall 2]
  · have hloss : (B 0 - (B 0)⁻¹)/4 ≤ B 0 - v := by
      have he : B 0 - v - (B 0 - (B 0)⁻¹)/4 =
          (v-1)^2 * (3*v^2+2*v+1) / (4*B 0) := by
        rw [← hv₂]; field_simp; ring
      rw [← sub_nonneg, he]; positivity
    obtain ⟨y, hy, hm⟩ := exists_hasDerivAt_eq_slope B (deriv B) hp.1
      (hc.mono (Icc_subset_Icc_right hp.2.le))
      (fun x hx => (hd x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt)
    have hlt := hmono ⟨le_rfl, hp.1.le⟩ (Ioo_subset_Icc_self hy) hy.1
    rw [hm, sub_zero, heq, lt_div_iff₀ hp.1] at hlt
    by_contra! hg
    nlinarith only [hlt, hloss, mul_le_mul_of_nonneg_right hsmall hp.1.le,
      mul_le_mul_of_nonneg_left (hp.2.le.trans hg) hG.le]

private theorem monotone_derivative {f d : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ Icc a b, 0 ≤ d x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(h x (interior_subset hx)).deriv]
  exact hd x (interior_subset hx)

/-- The chord estimate with height normalized by the exterior turn height.
Only the lower bound at height zero is used there. -/
theorem chord_estimate {l Φ : ℝ → ℝ} {μ x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hl : ∀ u ∈ Ioc (0 : ℝ) 1, l u < μ)
    (hΦ : ∀ u ∈ Ioc (0 : ℝ) 1, Φ u = (μ - l u)^(-(2/3 : ℝ)))
    (h₀ : 0 ≤ Φ 0) (hc : ConcaveOn ℝ (Icc 0 1) Φ) :
    μ - l x ≤ (μ - l 1) * x^(-(3/2 : ℝ)) := by
  have h₁ : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hq := hc.2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    hx.1.le (sub_nonneg.mpr hx.2) (show x + (1-x) = 1 by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, hΦ x hx, hΦ 1 h₁] at hq
  have hch : x * (μ - l 1)^(-(2/3 : ℝ)) ≤ (μ - l x)^(-(2/3 : ℝ)) :=
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hx.2) h₀)).trans hq
  have hl₁ := sub_pos.mpr (hl _ h₁)
  have hlx := sub_pos.mpr (hl _ hx)
  have hp := Real.rpow_pos_of_pos hl₁ (-(2/3 : ℝ))
  have ht := Real.rpow_le_rpow_of_nonpos (mul_pos hx.1 hp) hch (show -(3/2 : ℝ) ≤ 0 by norm_num)
  rw [Real.mul_rpow hx.1.le hp.le, ← Real.rpow_mul hl₁.le, ← Real.rpow_mul hlx.le,
    show -(2/3 : ℝ)*(-(3/2)) = 1 by norm_num, Real.rpow_one, Real.rpow_one, mul_comm] at ht
  exact ht

/-- The dimensionless exterior force `V(x) = W(Hx)/H` at its turn. -/
theorem chord_force_lower {V Φ : ℝ → ℝ} {μ : ℝ}
    (hd : ∀ u ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ V u)
    (hl : ∀ u ∈ Ioc (0 : ℝ) 1, deriv V u < μ)
    (hΦ : ∀ u ∈ Ioc (0 : ℝ) 1, Φ u = (μ - deriv V u)^(-(2/3 : ℝ)))
    (h₀ : 0 ≤ Φ 0) (hc : ConcaveOn ℝ (Icc 0 1) Φ)
    (hV : 0 < V (1/9)) : 8*μ/9 - 4*(μ - deriv V 1) < V 1 := by
  let Q := fun x : ℝ => V x - (μ*x + 2*(μ - deriv V 1)*x^(-(1/2 : ℝ)))
  let d := fun x : ℝ => deriv V x - μ + (μ - deriv V 1) * x^(-(3/2 : ℝ))
  have hsub : Icc (1/9 : ℝ) 1 ⊆ Ioc 0 1 := fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  have hder : ∀ x ∈ Icc (1/9 : ℝ) 1, HasDerivAt Q (d x) x := by
    intro x hx
    have hp := Real.hasDerivAt_rpow_const (p := -(1/2)) (Or.inl (hsub hx).1.ne')
    convert! (hd x (hsub hx)).hasDerivAt.sub (((hasDerivAt_id x).const_mul μ).add
      (hp.const_mul (2*(μ - deriv V 1)))) using 1
    rw [show -(1/2 : ℝ) - 1 = -(3/2) by norm_num]
    unfold d
    ring
  have hm := monotone_derivative hder (fun x hx => by
    unfold d
    linarith only [chord_estimate (hsub hx) hl hΦ h₀ hc])
  have he := hm (show (1/9 : ℝ) ∈ Icc (1/9) 1 by norm_num)
    (show (1 : ℝ) ∈ Icc (1/9) 1 by norm_num) (by norm_num)
  have hpow : (1/9 : ℝ)^(-(1/2 : ℝ)) = 3 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9), Real.sqrt_nonneg 9]
  unfold Q at he
  rw [hpow, Real.one_rpow] at he
  linarith only [he, hV]

theorem chord_force {V Φ : ℝ → ℝ} {μ δ : ℝ}
    (hd : ∀ u ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ V u)
    (hl : ∀ u ∈ Ioc (0 : ℝ) 1, deriv V u < μ)
    (hΦ : ∀ u ∈ Ioc (0 : ℝ) 1, Φ u = (μ - deriv V u)^(-(2/3 : ℝ)))
    (h₀ : 0 ≤ Φ 0) (hc : ConcaveOn ℝ (Icc 0 1) Φ)
    (hV : 0 < V (1/9)) (hμ : μ < 1/4) (hδ : δ = 1/4 - deriv V 1) (hsmall : δ < 1/75) :
    2/9 - 4/75 < V 1 := by
  linarith only [chord_force_lower hd hl hΦ h₀ hc hV, hμ, hδ, hsmall]

/-- A positive integrating factor gives the same comparison as the
convolution with `u exp(u/2)` used in the paper. Here distances are
normalized by turn height. -/
theorem distance_lower {Y : ℝ → ℝ} {v t : ℝ} (ht : 0 ≤ t)
    (hy : Y 0 = 0) (hy' : deriv Y 0 = 0)
    (hd : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ Y x)
    (hdd : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ (deriv Y) x)
    (hforce : ∀ x ∈ Icc 0 t, v ≤ deriv (deriv Y) x - deriv Y x + Y x / 4) :
    v * (4 + (2*t-4)*Real.exp (t/2)) ≤ Y t := by
  let E := fun x : ℝ => Real.exp (-x/2)
  let F := fun x : ℝ => E x * (Y x - 4*v) - v * (2*x-4)
  let d := fun x : ℝ => E x * (deriv Y x - Y x / 2 + 2*v) - 2*v
  have he : ∀ x, HasDerivAt E (-E x/2) x := by
    intro x
    convert! (((hasDerivAt_id x).neg.div_const 2).exp) using 1
    unfold E
    simp only [Pi.neg_apply, id_eq]
    ring
  have hf : ∀ x ∈ Icc 0 t, HasDerivAt F (d x) x := by
    intro x hx
    convert! ((he x).mul ((hd x hx).hasDerivAt.sub_const (4*v))).sub
      ((((hasDerivAt_id x).const_mul 2).sub_const 4).const_mul v) using 1
    unfold d
    ring
  have hd' : ∀ x ∈ Icc 0 t, HasDerivAt d
      (E x * (deriv (deriv Y) x - deriv Y x + Y x/4 - v)) x := by
    intro x hx
    convert! ((he x).mul ((((hdd x hx).hasDerivAt.sub
      ((hd x hx).hasDerivAt.div_const 2)).add_const (2*v)))).sub_const (2*v) using 1
    simp only [Pi.sub_apply]
    ring
  have hmono := monotone_derivative hd' (fun x hx =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hforce x hx)))
  have hinit : d 0 = 0 := by simp [d, E, hy, hy']
  have hnon : ∀ x ∈ Icc 0 t, 0 ≤ d x := fun x hx =>
    hinit ▸ hmono ⟨le_rfl, ht⟩ hx hx.1
  have hh := monotone_derivative hf hnon ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hinit' : F 0 = 0 := by simp [F, E, hy]; ring
  rw [hinit'] at hh
  unfold F E at hh
  rw [neg_div, Real.exp_neg, sub_nonneg] at hh
  have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_pos (t/2)).le
  rw [← mul_assoc (Real.exp _) (Real.exp _)⁻¹, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at hmul
  nlinarith only [hmul]

theorem duration_upper {Y : ℝ → ℝ} {v T : ℝ} (hv : 2/9 - 4/75 < v)
    (hy : Y 0 = 0) (hy' : deriv Y 0 = 0)
    (hd : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ Y x)
    (hdd : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ (deriv Y) x)
    (hforce : ∀ x ∈ Ico 0 T, v ≤ deriv (deriv Y) x - deriv Y x + Y x / 4)
    (hymax : ∀ x ∈ Ico 0 T, Y x ≤ 1) : T ≤ 5/2 := by
  by_contra! hT
  have hs : Icc (0 : ℝ) (5/2) ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt hT⟩
  have hh := distance_lower (show (0 : ℝ) ≤ 5/2 by norm_num) hy hy'
    (fun x hx => hd x (hs hx)) (fun x hx => hdd x (hs hx)) (fun x hx => hforce x (hs hx))
  norm_num at hh
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5/4)) (show 0 ≤ v by linarith only [hv])
  linarith only [he, hv, hh, hymax (5/2) ⟨by norm_num, hT⟩]

/-! ## The common Jacobi coordinate in exterior elapsed time -/

variable {tE tiEE teEE : ℝ}

def coordinate (e : SingularFlight tE teEE) (σ u : ℝ) := e.C.r (e.C.τ + σ*u)

/-- `B = sqrt(R)` in outward exterior time. -/
def B (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) (σ u : ℝ) :=
  Real.sqrt (i.J (coordinate e σ u) / e.J (coordinate e σ u))

def deficitAt (i : SingularFlight tE tiEE) (r : ℝ) := 1/4 - Columns.invariant i.J r

variable (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE)

private theorem coordinate_open {σ u : ℝ} (hs : e.C.τ + σ*u ∈ Ioo 0 e.C.t) :
    coordinate e σ u ∈ Ioo (0 : ℝ) 1 := by
  rw [← e.C.r_image_open]
  exact ⟨_, hs, rfl⟩

private theorem coordinate_deriv {σ u : ℝ} (hs : e.C.τ + σ*u ∈ Ioo 0 e.C.t) :
    HasDerivAt (coordinate e σ) (σ * e.J (coordinate e σ u)) u := by
  convert! (e.C.r_deriv hs).comp u (((hasDerivAt_id u).const_mul σ).const_add e.C.τ) using 1
  rw [coordinate, e.rate.eqRate _ (Ioo_subset_Icc_self hs)]
  ring

private theorem B_data {σ u : ℝ} (hs : e.C.τ + σ*u ∈ Icc 0 e.C.t) :
    0 < B i e σ u ∧ i.J (coordinate e σ u) = B i e σ u ^ 2 * e.J (coordinate e σ u) := by
  have hx : coordinate e σ u ∈ Icc (0 : ℝ) 1 := by rw [← e.C.r_image]; exact ⟨_, hs, rfl⟩
  have hp := div_pos (i.rate.pos hx) (e.rate.pos hx)
  exact ⟨Real.sqrt_pos.2 hp, (div_eq_iff (e.rate.pos hx).ne').mp (Real.sq_sqrt hp.le).symm⟩

private def B₁ (σ u : ℝ) :=
  σ * (deriv i.J (coordinate e σ u) - B i e σ u ^ 2 * deriv e.J (coordinate e σ u)) /
    (2 * B i e σ u)

private theorem B_first {σ u : ℝ} (hs : e.C.τ + σ*u ∈ Ioo 0 e.C.t) :
    HasDerivAt (B i e σ) (B₁ i e σ u) u := by
  have hx := coordinate_open e hs
  have hxe := e.rate.pos (Ioo_subset_Icc_self hx)
  have hxi := i.rate.pos (Ioo_subset_Icc_self hx)
  have hr := coordinate_deriv e hs
  have hi := (i.rate.diff₀ _ hx).hasDerivAt.comp u hr
  have he := (e.rate.diff₀ _ hx).hasDerivAt.comp u hr
  obtain ⟨hb, heq⟩ := B_data i e (Ioo_subset_Icc_self hs)
  convert! (hi.div he hxe.ne').sqrt (div_pos hxi hxe).ne' using 1
  unfold B₁
  simp only [Function.comp_apply, Pi.div_apply]
  rw [← B]
  field_simp
  rw [heq]
  ring

/-- The rate quotient satisfies the Pinney equation of Lemma 15.7 on
both legs, with the two forces evaluated at the same Jacobi coordinate. -/
theorem ratio_equation {σ u : ℝ} (hσ : σ = -1 ∨ σ = 1) (hs : e.C.τ + σ*u ∈ Ioo 0 e.C.t) :
    HasDerivAt (deriv (B i e σ))
      (deficitAt e (coordinate e σ u) * B i e σ u - deficitAt i (coordinate e σ u) / B i e σ u ^ 3) u := by
  have hx := coordinate_open e hs
  have hr := coordinate_deriv e hs
  have hi := (i.rate.diff₁ _ hx).hasDerivAt.comp u hr
  have he := (e.rate.diff₁ _ hx).hasDerivAt.comp u hr
  obtain ⟨hb, heq⟩ := B_data i e (Ioo_subset_Icc_self hs)
  have hd := B_first i e hs
  have hn := (mul_pos (show (0:ℝ) < 2 by norm_num) hb).ne'
  have hder := ((hi.sub ((hd.pow 2).mul he)).const_mul σ).div (hd.const_mul 2) hn
  have hl : deriv (B i e σ) =ᶠ[𝓝 u] B₁ i e σ := by
    have hv : Continuous (fun u : ℝ => e.C.τ + σ*u) := by fun_prop
    filter_upwards [(hv.tendsto u).eventually (Ioo_mem_nhds hs.1 hs.2)] with y hy
    exact (B_first i e hy).deriv
  convert! hder.congr_of_eventuallyEq hl using 1
  simp only [Pi.pow_apply, Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
  unfold B₁ deficitAt Columns.invariant
  rw [heq]
  generalize B i e σ u = v at hb ⊢
  field_simp
  rcases hσ with rfl | rfl <;> ring

/-- Exterior force normalized by its turn height, with normalized
distance from that turn on the outgoing leg. -/
structure ExteriorArc (T δ : ℝ) where
  V : ℝ → ℝ
  Φ : ℝ → ℝ
  μ : ℝ
  diff : ∀ u ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ V u
  slope : ∀ u ∈ Ioc (0 : ℝ) 1, deriv V u < μ
  power : ∀ u ∈ Ioc (0 : ℝ) 1, Φ u = (μ - deriv V u)^(-(2/3 : ℝ))
  section_nonneg : 0 ≤ Φ 0
  concavity : ConcaveOn ℝ (Icc 0 1) Φ
  force : 0 < V (1/9)
  muBound : μ < 1/4
  deficit : δ = 1/4 - deriv V 1
  Y : ℝ → ℝ
  start : Y 0 = 0
  rest : deriv Y 0 = 0
  first : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ Y x
  second : ∀ x ∈ Ico 0 T, DifferentiableAt ℝ (deriv Y) x
  height : ∀ x ∈ Ico 0 T, Y x ∈ Ico (0 : ℝ) 1
  ode : ∀ x ∈ Ico 0 T, deriv (deriv Y) x - deriv Y x = V (1 - Y x)

theorem ExteriorArc.short {T δ : ℝ} (a : ExteriorArc T δ) (hδ : δ < 1/75) : T ≤ 5/2 := by
  have hw := chord_force a.diff a.slope a.power a.section_nonneg a.concavity a.force a.muBound a.deficit hδ
  refine duration_upper hw a.start a.rest a.first a.second ?_ (fun x hx => (a.height x hx).2.le)
  intro x hx
  have hh := a.height x hx
  have hm : 1 - a.Y x ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr hh.2, sub_le_self _ hh.1⟩
  let f := fun u : ℝ => u/4 - a.V u
  have hsub : Icc (1 - a.Y x) 1 ⊆ Ioc (0 : ℝ) 1 :=
    fun _ hy => ⟨hm.1.trans_le hy.1, hy.2⟩
  have hd : ∀ u ∈ Icc (1 - a.Y x) 1, HasDerivAt f (1/4 - deriv a.V u) u :=
    fun u hu => ((hasDerivAt_id u).div_const 4).sub (a.diff _ (hsub hu)).hasDerivAt
  have hmono := monotone_derivative hd
    (fun u hu => sub_nonneg.mpr ((a.slope _ (hsub hu)).trans a.muBound).le)
  have hb := hmono ⟨le_rfl, hm.2⟩ ⟨hm.2, le_rfl⟩ hm.2
  unfold f at hb
  linarith only [hb, a.ode x hx]

private theorem acceleration {b b₀ δ δe δi : ℝ} (hb : 0 < b) (hb₀ : 0 < b₀)
    (hb' : Real.sqrt b₀ < b) (he : δ ≤ δe) (hi : δi ≤ δ + b₀^2*(δe - δ)) :
    δ * (b - 1/b^3) ≤ δe*b - δi/b^3 := by
  have hb₂ : b₀ ≤ b^2 := by
    nlinarith only [Real.sq_sqrt hb₀.le, pow_le_pow_left₀ (Real.sqrt_nonneg b₀) hb'.le 2]
  have hb₄ : b₀^2 ≤ b^4 := by nlinarith only [pow_le_pow_left₀ hb₀.le hb₂ 2]
  have heq : δe*b - δi/b^3 - δ * (b - 1/b^3) = ((δe-δ)*b^4 + δ - δi)/b^3 := by
    field_simp
    ring
  rw [← sub_nonneg, heq]
  exact div_nonneg (by nlinarith only [mul_le_mul_of_nonneg_left hb₄ (sub_nonneg.mpr he), hi])
    (pow_nonneg hb.le _)

private theorem outgoing_open {u : ℝ} (hu : u ∈ Ico 0 e.C.τ) :
    e.C.τ + -1*u ∈ Ioo 0 e.C.t := by constructor <;> linarith [hu.1, hu.2, e.C.turn.2]

private theorem b_continuous : ContinuousOn (B i e (-1)) (Icc 0 e.C.τ) := by
  have h : Continuous (fun u : ℝ => e.C.τ + -1*u) := by fun_prop
  have hm : MapsTo (fun u : ℝ => e.C.τ + -1*u) (Icc 0 e.C.τ) (Icc 0 e.C.t) := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2, e.C.turn.2]
  have hr : ContinuousOn (coordinate e (-1)) (Icc 0 e.C.τ) := e.C.r_cont.comp h.continuousOn hm
  have hrm : MapsTo (coordinate e (-1)) (Icc 0 e.C.τ) (Icc 0 1) := by
    rw [← e.C.r_image]
    exact fun u hu => ⟨_, hm hu, rfl⟩
  exact ((i.jCont.comp hr hrm).div (e.jCont.comp hr hrm)
    (fun u hu => (e.rate.pos (hrm hu)).ne')).sqrt

/-- The two descent estimates contradict one another on the outgoing leg
of the given matched pair. -/
theorem outgoing_obstruction (a : ExteriorArc e.C.τ e.δ) (hδ : 0 < e.δ)
    (hmatch : i.J 0 = e.J 0)
    (h₀ : 1 < B i e (-1) 0)
    (hsmall : -deriv (B i e (-1)) 0 ≤ (B i e (-1) 0 - (B i e (-1) 0)⁻¹)/10)
    (horder : ∀ r ∈ Ioo (0 : ℝ) (1/2), e.δ ≤ deficitAt e r ∧
      deficitAt i r ≤ e.δ + (B i e (-1) 0)^2 * (deficitAt e r - e.δ)) : False := by
  have h₁ : B i e (-1) e.C.τ = 1 := by
    have hn := (e.rate.pos (show (0 : ℝ) ∈ Icc 0 1 by norm_num)).ne'
    simp [B, coordinate, e.C.r_start, hmatch, hn]
  have hacc : ∀ u ∈ Ioo 0 e.C.τ, Real.sqrt (B i e (-1) 0) < B i e (-1) u →
      e.δ * (B i e (-1) u - 1 / (B i e (-1) u)^3) ≤ deriv (deriv (B i e (-1))) u := by
    intro u hu hb
    have hs := outgoing_open e ⟨hu.1.le, hu.2⟩
    have hlt := e.C.r_strictMono (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self e.C.turn)
      (show e.C.τ + -1*u < e.C.τ by linarith [hu.1])
    rw [e.C.r_turn] at hlt
    obtain ⟨he, hi⟩ := horder _ ⟨(coordinate_open e hs).1, hlt⟩
    rw [(ratio_equation i e (Or.inl rfl) hs).deriv]
    exact acceleration (B_data i e (Ioo_subset_Icc_self hs)).1 (zero_lt_one.trans h₀) hb he hi
  obtain ⟨hd, ht⟩ := descent_bounds e.C.turn.1 hδ h₀ h₁ (b_continuous i e)
    (fun _ hx => (B_first i e (outgoing_open e hx)).differentiableAt)
    (fun _ hx => (ratio_equation i e (Or.inl rfl) (outgoing_open e hx)).differentiableAt)
    hsmall hacc
  exact ht.not_ge (a.short hd)

/-! ## The slope gain on a leg with nondecreasing comparison ratio -/

/-- The two cut positions are the passage of the replacement height and
the interior slope minimum. On the part before the replacement height
the interior slope is above the exterior turn slope. Between the two
cuts the force curvatures have the indicated order. -/
structure GainOrder (i e : Curve) where
  a : ℝ
  b : ℝ
  start : 0 < a
  cuts : a ≤ b
  last : b < 1/2
  near : ∀ x ∈ Icc 0 a, discriminant e ≤ excess i x
  middle : ∀ x ∈ Icc a b, e.F₃ x ≤ i.F₃ x
  outer : ∀ x ∈ Ico b (1/2), excess i b ≤ excess i x

private theorem excess_deriv (v : Curve) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1/2)) :
    HasDerivAt (excess v) (2 * v.F x * v.F₃ x) x := by
  convert! (((v.first x hx).const_mul 2).mul (v.third x hx)).sub ((v.second x hx).pow 2) using 1
  ring

variable {i e : Curve}

theorem GainOrder.gain (g : GainOrder i e) {A : ℝ} (hA : 0 ≤ A)
    (hi : ∀ r ∈ Icc (0 : ℝ) (1/2), 0 < i.F r) (he : ∀ r ∈ Icc (0 : ℝ) (1/2), 0 < e.F r)
    (he' : ∀ r ∈ Ioo (0 : ℝ) (1/2), e.F₃ r ≤ 0)
    (hbd : ∀ r ∈ Icc (0 : ℝ) (1/2), i.F r ≤ A * e.F r) :
    ∀ r ∈ Ioo (0 : ℝ) (1/2), discriminant e + A * (excess e r - discriminant e) ≤ excess i r := by
  have hseg : Icc g.a g.b ⊆ Ioo (0 : ℝ) (1/2) :=
    fun _ hx => ⟨g.start.trans_le hx.1, hx.2.trans_lt g.last⟩
  have hnear : ∀ r ∈ Ioc (0 : ℝ) g.a, discriminant e + A * (excess e r - discriminant e) ≤
      excess i r := by
    intro r hr
    have hg := excess_le_turn e he he' ⟨hr.1, (hr.2.trans g.cuts).trans_lt g.last⟩
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hg))).trans
      (g.near r ⟨hr.1.le, hr.2⟩)
  let V := fun r => excess i r - A * excess e r
  have hd : ∀ r ∈ Icc g.a g.b, HasDerivAt V (2*i.F r*i.F₃ r - A*(2*e.F r*e.F₃ r)) r := by
    intro r hr
    have ht := Ioo_subset_Ico_self (hseg hr)
    exact (excess_deriv i ht).sub ((excess_deriv e ht).const_mul A)
  have hm := monotone_derivative hd (fun r hr => by
    have ht := hseg hr
    have hp := Ioo_subset_Icc_self ht
    nlinarith only [mul_le_mul_of_nonneg_left (g.middle r hr) (hi r hp).le,
      mul_le_mul_of_nonpos_right (hbd r hp) (he' r ht)])
  have hmid : ∀ r ∈ Icc g.a g.b, discriminant e + A*(excess e r - discriminant e) ≤ excess i r := by
    intro r hr
    have h₀ := hm ⟨le_rfl, g.cuts⟩ hr hr.1
    unfold V at h₀
    linarith only [h₀, hnear g.a ⟨g.start, le_rfl⟩]
  intro r hr
  rcases le_total r g.a with h | h
  · exact hnear r ⟨hr.1, h⟩
  rcases le_total r g.b with h' | h'
  · exact hmid r ⟨h, h'⟩
  have hsub : Icc g.b r ⊆ Ioo (0 : ℝ) (1/2) :=
    fun _ hx => ⟨(g.start.trans_le g.cuts).trans_le hx.1, hx.2.trans_lt hr.2⟩
  have hdec := monotone_derivative
    (fun x (hx : x ∈ Icc g.b r) => (excess_deriv e (Ioo_subset_Ico_self (hsub hx))).neg)
    (fun x hx => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (he x (Ioo_subset_Icc_self (hsub hx))).le) (he' x (hsub hx))))
  have hu : excess e r ≤ excess e g.b :=
    neg_le_neg_iff.mp (hdec ⟨le_rfl, h'⟩ ⟨h', le_rfl⟩ h')
  linarith only [mul_le_mul_of_nonneg_left hu hA, hmid g.b ⟨g.cuts, le_rfl⟩, g.outer r ⟨h', hr.2⟩]

/-- The bound on slope gain excludes an interior maximum of the rate
ratio above one. Positivity somewhere therefore places its maximum at
the turn. -/
theorem GainOrder.turn_max (g : GainOrder i e)
    (hi : ∀ r ∈ Icc (0 : ℝ) (1/2), 0 < i.F r) (he : ∀ r ∈ Icc (0 : ℝ) (1/2), 0 < e.F r)
    (he' : ∀ r ∈ Ioo (0 : ℝ) (1/2), e.F₃ r ≤ 0) (hδ : discriminant e < 0)
    (hend : i.F (1/2) = e.F (1/2)) (hp : ∃ r ∈ Ioo (0 : ℝ) (1/2), e.F r < i.F r) :
    1 < i.F 0 / e.F 0 ∧ ∀ r ∈ Icc (0 : ℝ) (1/2), i.F r ≤ i.F 0 / e.F 0 * e.F r := by
  let R := i.F / e.F
  have hc : ContinuousOn R (Icc (0 : ℝ) (1/2)) := i.cont.div e.cont (fun x hx => (he x hx).ne')
  obtain ⟨r, hr, hr'⟩ := hp
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨r, Ioo_subset_Icc_self hr⟩ hc
  have hA : 1 < R p :=
    ((one_lt_div (he _ (Ioo_subset_Icc_self hr))).mpr hr').trans_le (hm (Ioo_subset_Icc_self hr))
  have hbd : ∀ y ∈ Icc (0 : ℝ) (1/2), i.F y ≤ R p * e.F y :=
    fun y hy => (div_le_iff₀ (he y hy)).mp (hm hy)
  rcases eq_or_lt_of_le hp.1 with rfl | hp₀
  · exact ⟨hA, hbd⟩
  rcases eq_or_lt_of_le hp.2 with rfl | hp₁
  · have heq : R (1/2) = 1 := by
      change i.F (1/2) / e.F (1/2) = _
      rw [hend, div_self (he _ hp).ne']
    exact (hA.ne' heq).elim
  have hp' : p ∈ Ioo (0 : ℝ) (1/2) := ⟨hp₀, hp₁⟩
  have heq : i.F p = R p * e.F p := (div_mul_cancel₀ _ (he p hp).ne').symm
  have hs := (excess_le_turn e he he' hp').trans_lt hδ
  have hc' := (slope_at_maximum i e hA hp' (hi _ hp) hs hbd heq).1
  have hg := g.gain (by linarith : 0 ≤ R p) hi he he' hbd p hp'
  have h₀ : R p < R p ^ 2 := by nlinarith
  exfalso
  nlinarith only [hc', hg, mul_lt_mul_of_neg_right h₀ hs, mul_lt_mul_of_neg_right hA hδ]

/-- The modified comparison ratio on the rising-slope portion of one
half, in outward distance. Beyond the replacement height the comparison
uses the actual curvature on the original orbit. -/
structure ModifiedRatio (i e : Curve) where
  H : ℝ → ℝ
  a : ℝ
  b : ℝ
  start : 0 < a
  cuts : a ≤ b
  last : b < 1/2
  near : ∀ x ∈ Icc 0 a, discriminant e ≤ excess i x
  middle : ∀ x ∈ Ico a b, 1 ≤ H x → e.F₃ x ≤ i.F₃ x
  atMin : e.F₃ b ≤ i.F₃ b
  outer : ∀ x ∈ Ico b (1/2), excess i b ≤ excess i x
  cont : ContinuousOn H (Ico 0 b)
  atTurn : ContinuousAt H 0
  second : deriv H 0 = 0 → 0 < deriv (deriv H) 0
  tests : ∀ x ∈ Ioo 0 b, Nonempty (LocalComparison H x)

theorem ModifiedRatio.noMaximum (m : ModifiedRatio i e) (x : ℝ) (hx : x ∈ Ioo 0 m.b) :
    ¬ IsLocalMax m.H x := by
  obtain ⟨p⟩ := m.tests x hx
  exact p.no_max

/-- A modified ratio initially at least one, with nonnegative outward
derivative, supplies the slope gain bound. -/
theorem ModifiedRatio.gain (m : ModifiedRatio i e) (ha : 1 ≤ m.H 0)
    (hder : 0 ≤ deriv m.H 0) : Nonempty (GainOrder i e) := by
  have hfirst : ∀ᶠ y in 𝓝[>] (0 : ℝ), m.H 0 ≤ m.H y := by
    rcases eq_or_lt_of_le hder with hh | hh
    · exact nhdsWithin_le_nhds (isLocalMin_of_deriv_deriv_pos (m.second hh.symm) hh.symm m.atTurn)
    · exact (grows hh).mono (fun _ hy => hy.le)
  refine ⟨⟨m.a, m.b, m.start, m.cuts, m.last, m.near, ?_, m.outer⟩⟩
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx'
  · exact m.atMin
  apply m.middle x ⟨hx.1, hx'⟩
  by_contra! hneg
  have hx₀ := m.start.trans_le hx.1
  obtain ⟨y, hy, hy'⟩ := (hfirst.and (Ioo_mem_nhdsGT hx₀)).exists
  have hc := m.cont.mono (show Icc (0 : ℝ) x ⊆ Ico 0 m.b from
    fun _ hz => ⟨hz.1, hz.2.trans_lt hx'⟩)
  obtain ⟨p, hp, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y, Ioo_subset_Icc_self hy'⟩ hc
  have hymax : m.H y ≤ m.H p := hm (Ioo_subset_Icc_self hy')
  have hp₁ : p < x := hp.2.lt_of_ne (by
    rintro rfl
    exact hneg.not_ge (ha.trans (hy.trans hymax)))
  rcases eq_or_lt_of_le hp.1 with rfl | hp₀
  · have hym : IsMaxOn m.H (Icc 0 x) y := fun _ hz => (hm hz).trans hy
    exact m.noMaximum y ⟨hy'.1, hy'.2.trans hx'⟩ (hym.isLocalMax (Icc_mem_nhds hy'.1 hy'.2))
  · exact m.noMaximum p ⟨hp₀, hp₁.trans hx'⟩ (hm.isLocalMax (Icc_mem_nhds hp₀ hp₁))

variable (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE)

theorem leg_pos (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    0 < (i.leg σ hs).F x := by
  apply i.rate.pos
  rcases hs with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]

theorem leg_exterior (hZ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z x)
    (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    (e.leg σ hs).F₃ x ≤ 0 := by
  have hu : point σ x ∈ Ioo (0 : ℝ) 1 := by
    rcases hs with rfl | rfl <;> unfold point <;> constructor <;> linarith [hx.1, hx.2]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (hZ _ hu)

theorem leg_excess (σ : ℝ) (hs : σ = -1 ∨ σ = 1) (x : ℝ) :
    excess (i.leg σ hs) x = -4 * deficitAt i (point σ x) := by
  simp only [excess, deficitAt, Columns.invariant, SingularFlight.leg, Flight.half]
  rcases hs with rfl | rfl <;> ring

private theorem b₀_eq (σ : ℝ) : B i e σ 0 = Real.sqrt (i.J (1/2) / e.J (1/2)) := by
  simp only [B, coordinate, mul_zero, add_zero, e.C.r_turn]

theorem b₀_sq (σ : ℝ) : (B i e σ 0)^2 = i.J (1/2) / e.J (1/2) := by
  rw [b₀_eq, Real.sq_sqrt (div_nonneg (i.rate.pos (by norm_num)).le (e.rate.pos (by norm_num)).le)]

private theorem b₀_gt_one (σ : ℝ) (h : 1 < i.J (1/2) / e.J (1/2)) : 1 < B i e σ 0 := by
  rw [b₀_eq]
  have h₁ := Real.sq_sqrt (zero_lt_one.trans h).le
  nlinarith only [h, h₁, Real.sqrt_nonneg (i.J (1/2) / e.J (1/2))]

theorem b₀_deriv (σ : ℝ) :
    deriv (B i e σ) 0 =
      σ * (deriv i.J (1/2) - i.J (1/2) / e.J (1/2) * deriv e.J (1/2)) / (2 * B i e σ 0) := by
  have heq := (B_first i e (σ := σ) (u := 0) (by simpa using e.C.turn)).deriv
  simpa only [B₁, coordinate, mul_zero, add_zero, e.C.r_turn, b₀_sq] using heq

/-- The scaled logarithmic derivative of the modified ratio at the
turn, with positive time directed towards the returning endpoint. -/
def turnTest := deriv (B i e 1) 0 - (B i e 1 0 - (B i e 1 0)⁻¹)/10

/-- The modified curvature ratios and their initial value and logarithmic
derivative constraints on the two legs. -/
structure TurnComparison where
  arc : ExteriorArc e.C.τ e.δ
  m : ∀ σ (hs : σ = -1 ∨ σ = 1), ModifiedRatio (i.leg σ hs) (e.leg σ hs)
  common : ∀ σ hs, (m σ hs).H 0 = (m 1 (Or.inr rfl)).H 0
  pos : 0 < i.Z (1/2)
  mPos : ∀ σ hs, 0 < (m σ hs).H 0
  dominates : ∀ σ hs, e.Z (1/2) ≤ ((m σ hs).H 0)^5 * i.Z (1/2)
  tangent : ∀ σ hs, e.J (1/2) * B i e 1 0 * deriv (m σ hs).H 0 =
    (m σ hs).H 0 * (σ * turnTest i e)

private theorem ratio_deriv_nonpos (U V : Curve)
    (hpos : 0 < V.F 0)
    (hmax : ∀ x ∈ Icc (0 : ℝ) (1/2), U.F x ≤ U.F 0 / V.F 0 * V.F x) :
    U.F₁ 0 - U.F 0 / V.F 0 * V.F₁ 0 ≤ 0 := by
  let F := fun x => U.F x - U.F 0 / V.F 0 * V.F x
  have hz : F 0 = 0 := by simp [F, hpos.ne']
  have hx₀ : (0 : ℝ) ∈ Ico 0 (1/2) := by norm_num
  have hd : HasDerivAt F (U.F₁ 0 - U.F 0 / V.F 0 * V.F₁ 0) 0 :=
    (U.first 0 hx₀).sub ((V.first 0 hx₀).const_mul _)
  by_contra! hn
  rw [← hd.deriv] at hn
  obtain ⟨x, hx, hx'⟩ := ((grows hn).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1/2 by norm_num))).exists
  rw [hz] at hx
  exact hx.not_ge (sub_nonpos.mpr (hmax x (Ioo_subset_Icc_self hx')))

/-- Lemma 15.7, turn comparison from the modified ratios. A violation
forces a nondecreasing modified ratio on one half. The returning half
would have a positive outward derivative at a maximum. The outgoing
half is excluded by the two incompatible duration bounds. -/
theorem TurnComparison.modified_turn {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (c : TurnComparison i e) (heδ : 0 < e.δ) (heZ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z x)
    (hstart : i.J 0 = e.J 0) (hend : i.J 1 = e.J 1)
    (hp : ∀ σ (hs : σ = -1 ∨ σ = 1), ∃ x ∈ Ioo (0 : ℝ) (1/2),
      (e.leg σ hs).F x < (i.leg σ hs).F x) :
    (c.m 1 (Or.inr rfl)).H 0 < 1 := by
  by_contra! hwrong
  have hB : 0 < B i e 1 0 := (B_data i e (σ := 1) (u := 0) (by
    simpa using Ioo_subset_Icc_self e.C.turn)).1
  have hmid := e.rate.pos (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  have hg : ∀ σ (hs : σ = -1 ∨ σ = 1), 0 ≤ σ * turnTest i e →
      ∃ g : GainOrder (i.leg σ hs) (e.leg σ hs),
        1 < i.J (1/2) / e.J (1/2) ∧ ∀ r ∈ Icc (0 : ℝ) (1/2),
          (i.leg σ hs).F r ≤ i.J (1/2) / e.J (1/2) * (e.leg σ hs).F r := by
    intro σ hs hdir
    have hval : 1 ≤ (c.m σ hs).H 0 := by rwa [c.common]
    have hder : 0 ≤ deriv (c.m σ hs).H 0 := by
      apply nonneg_of_mul_nonneg_right _ (mul_pos hmid hB)
      rw [c.tangent]
      exact mul_nonneg (c.mPos σ hs).le hdir
    obtain ⟨g⟩ := (c.m σ hs).gain hval hder
    have he : discriminant (e.leg σ hs) < 0 := by
      rw [SingularFlight.discriminant_leg]
      linarith
    have hmatch : (i.leg σ hs).F (1/2) = (e.leg σ hs).F (1/2) := by
      change i.J (point σ (1/2)) = e.J (point σ (1/2))
      rcases hs with rfl | rfl
      · rwa [show point (-1) (1/2) = 0 by norm_num [point]]
      · rwa [show point 1 (1/2) = 1 by norm_num [point]]
    have hh := g.turn_max (leg_pos i σ hs) (leg_pos e σ hs) (leg_exterior e heZ σ hs) he hmatch (hp σ hs)
    refine ⟨g, ?_⟩
    simpa only [SingularFlight.leg, Flight.half, point, mul_zero, add_zero] using hh
  rcases le_total 0 (turnTest i e) with hr | hl
  · obtain ⟨g, hval, hb⟩ := hg 1 (Or.inr rfl) (by simpa using hr)
    have ht := b₀_gt_one i e 1 hval
    have hy : (B i e 1 0)⁻¹ < B i e 1 0 := (inv_lt_one_of_one_lt₀ ht).trans ht
    have hv : 0 < deriv (B i e 1) 0 := by unfold turnTest at hr; linarith
    have hmax : ∀ x ∈ Icc (0 : ℝ) (1/2), (rightLeg i).F x ≤
        (rightLeg i).F 0 / (rightLeg e).F 0 * (rightLeg e).F x := by
      simpa only [rightLeg, SingularFlight.leg, Flight.half, point, mul_zero, add_zero] using hb
    have hnon := ratio_deriv_nonpos (rightLeg i) (rightLeg e)
      (leg_pos e 1 (Or.inr rfl) 0 (by norm_num)) hmax
    simp only [rightLeg, SingularFlight.leg, Flight.half, point, one_mul, add_zero] at hnon
    rw [b₀_deriv, one_mul] at hv
    exact hv.not_ge (div_nonpos_of_nonpos_of_nonneg hnon (by positivity))
  · obtain ⟨g, hval, hb⟩ := hg (-1) (Or.inl rfl) (by simpa using hl)
    have heq : B i e (-1) 0 = B i e 1 0 := by rw [b₀_eq, b₀_eq]
    have hv : -deriv (B i e (-1)) 0 = deriv (B i e 1) 0 := by
      rw [b₀_deriv, b₀_deriv, heq]
      ring
    refine outgoing_obstruction i e c.arc heδ hstart (b₀_gt_one i e _ hval) ?_ ?_
    · rw [hv, heq]
      exact sub_nonpos.mp hl
    have he := leg_pos e (-1) (Or.inl rfl)
    have he' := leg_exterior e heZ (-1) (Or.inl rfl)
    have hgain := g.gain (zero_lt_one.trans hval).le (leg_pos i (-1) (Or.inl rfl)) he he' hb
    intro r hr
    have hx : 1/2-r ∈ Ioo (0 : ℝ) (1/2) := by constructor <;> linarith [hr.1, hr.2]
    have hh := hgain _ hx
    have hh' := excess_le_turn _ he he' hx
    rw [leg_excess, leg_excess, SingularFlight.discriminant_leg,
      show point (-1) (1/2-r) = r by unfold point; ring] at hh
    rw [leg_excess, SingularFlight.discriminant_leg,
      show point (-1) (1/2-r) = r by unfold point; ring] at hh'
    rw [b₀_sq]
    constructor <;> linarith only [hh, hh']

theorem TurnComparison.turn_order {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (c : TurnComparison i e) (heδ : 0 < e.δ) (heZ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z x)
    (hstart : i.J 0 = e.J 0) (hend : i.J 1 = e.J 1)
    (hp : ∀ σ (hs : σ = -1 ∨ σ = 1), ∃ x ∈ Ioo (0 : ℝ) (1/2),
      (e.leg σ hs).F x < (i.leg σ hs).F x) :
    e.Z (1/2) < i.Z (1/2) := by
  have hl := c.modified_turn heδ heZ hstart hend hp
  have hs : (1 : ℝ) = -1 ∨ (1 : ℝ) = 1 := Or.inr rfl
  have hm := pow_lt_one₀ (c.mPos 1 hs).le hl (show 5 ≠ 0 by decide)
  linarith only [c.dominates 1 hs, mul_lt_mul_of_pos_right hm c.pos]

/-- The original curvature ratio is the modified one multiplied by the
ratio of original to modified interior comparison functions. It increases
outwards up to the replacement cut and equals one after that cut.
Beyond `stop` the interior slope is again above the exterior. -/
structure RisingShape {i e : Curve} (m : ModifiedRatio i e) where
  scale : ℝ → ℝ
  positive : ∀ x ∈ Ioo 0 m.b, 0 < scale x ∧ 0 < m.H x
  bound : ∀ x ∈ Ioo 0 m.b, scale x ≤ 1
  monotone : MonotoneOn scale (Ioo 0 m.b)
  interior : ∀ x ∈ Ioo 0 m.b, i.F₃ x < 0
  ratio : ∀ x ∈ Ioo 0 m.b, (scale x * m.H x)^5 * i.F₃ x = e.F₃ x
  stop : ℝ
  late : ∀ x ∈ Ico m.b stop, e.F₃ x ≤ i.F₃ x
  highSlope : ∀ x ∈ Ioo stop (1/2), excess e x ≤ excess i x

/-- Once the true ratio passes one, the modified ratio exceeds its
initial value. It can no longer decrease, because it has no maximum
in the open interval. Monotonicity of the scale transfers this order
to the original ratio. -/
theorem RisingShape.order {i e : Curve} {m : ModifiedRatio i e}
    (s : RisingShape m) (ht : m.H 0 < 1) {p : ℝ} (hp : p ≤ s.stop) :
    LastPositive (combine 1 i e).F₃ p := by
  intro x y hx hxy hy hpos
  have hh : e.F₃ x < i.F₃ x := by simpa [combine] using hpos
  suffices h : e.F₃ y ≤ i.F₃ y by simpa [combine] using h
  rcases le_or_gt m.b y with hl | hr
  · exact s.late _ ⟨hl, hy.trans_le hp⟩
  have hx' : x ∈ Ioo 0 m.b := ⟨hx, hxy.trans hr⟩
  have hy' : y ∈ Ioo 0 m.b := ⟨hx.trans hxy, hr⟩
  obtain ⟨h₁, h₂⟩ := s.positive x hx'
  have hcross : 1 < s.scale x * m.H x := by
    by_contra! hn
    have hb := pow_le_one₀ (mul_nonneg h₁.le h₂.le) hn (n := 5)
    have hmul := mul_le_mul_of_nonpos_right hb (s.interior x hx').le
    rw [one_mul, s.ratio _ hx'] at hmul
    exact hh.not_ge hmul
  have hm : m.H 0 < m.H x :=
    (ht.trans hcross).trans_le (mul_le_of_le_one_left h₂.le (s.bound x hx'))
  have hinc : m.H x ≤ m.H y := by
    by_contra! hn
    have hc := m.cont.mono (show Icc (0 : ℝ) y ⊆ Ico 0 m.b from
      fun r hu => ⟨hu.1, hu.2.trans_lt hr⟩)
    obtain ⟨r, hrr, _, hm'⟩ := interior_max hc ⟨hx, hxy⟩ hm hn
    exact m.noMaximum r ⟨hrr.1, hrr.2.trans hr⟩ hm'
  have hg := hcross.le.trans (mul_le_mul (s.monotone hx' hy' hxy.le) hinc h₂.le (s.positive y hy').1.le)
  have hmul := mul_le_mul_of_nonpos_right (one_le_pow₀ hg (n := 5)) (s.interior y hy').le
  rwa [one_mul, s.ratio _ hy'] at hmul

theorem RisingShape.at_low_slope {i e : Curve} {m : ModifiedRatio i e}
    (s : RisingShape m) (ht : m.H 0 < 1) {p : ℝ} (hp : p < 1/2) (hl : excess i p < excess e p) :
    LastPositive (combine 1 i e).F₃ p := by
  refine s.order ht ?_
  by_contra! hn
  exact hl.not_ge (s.highSlope _ ⟨hn, hp⟩)

/-- Affine estimates in the strictly positive case, before the outgoing
envelope test. The switch inequality is from Lemma 15.11. -/
structure SwitchData (i : SingularFlight tE tiEE) (e : SingularFlight tE teEE) : Prop where
  affine : EarlyBounds e.aTurn (deriv (i.J - e.J) (1/2)) e.δ e.C.t
  nPos : 0 < -deriv e.J (1/2)
  nBound : -deriv e.J (1/2) < 5/12
  hBound : Real.sqrt (1/128) < e.hTurn
  switch : i.aTurn < i.J (1/2) / e.J (1/2) * e.aTurn

/-- Inputs to the high-slope proof in terms of the modified comparison
functions. This formulation derives curvature order, peak location,
the two envelope inequalities, and the central sign. -/
structure CurvaturePair (d3 : ℝ) where
  tE : ℝ
  tiEE : ℝ
  teEE : ℝ
  i : SingularFlight tE tiEE
  e : SingularFlight tE teEE
  duration : d3 = Real.exp (-e.C.t) * (tiEE - teEE)
  time : i.C.t = e.C.t
  launch : i.C.U 0 = e.C.U 0
  finish : i.C.V i.C.t = e.C.V e.C.t
  lower : 0 < e.δ
  upper : i.δ < 0
  exterior : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ e.Z r
  positive : ∀ σ (hs : σ = -1 ∨ σ = 1), ∃ x ∈ Ioo (0 : ℝ) (1/2),
    (e.leg σ hs).F x < (i.leg σ hs).F x
  comparison : TurnComparison i e
  shape : ∀ σ hs, RisingShape (comparison.m σ hs)
  early : e.J (1/2) < i.J (1/2) → SwitchData i e ∧ 1/2 ≤ (shape (-1) (Or.inl rfl)).stop

def CurvaturePair.comparisons {d3 : ℝ} (p : CurvaturePair d3) : ComparisonPair d3 := by
  have h₀ : p.i.J 0 = p.e.J 0 := by
    rw [p.i.rate.rate_start, p.e.rate.rate_start, p.launch, p.i.wronskian, p.e.wronskian]
  have h₁ : p.i.J 1 = p.e.J 1 := by
    rw [p.i.rate.rate_end, p.e.rate.rate_end, p.finish, p.time, p.i.wronskian, p.e.wronskian]
  have ht := p.comparison.modified_turn p.lower p.exterior h₀ h₁ p.positive
  have hmod : ∀ σ hs, (p.comparison.m σ hs).H 0 < 1 := by
    intro σ hs
    rwa [p.comparison.common]
  refine ⟨p.tE, p.tiEE, p.teEE, p.i, p.e, p.duration, p.time, p.launch, p.finish,
    p.comparison.turn_order p.lower p.exterior h₀ h₁ p.positive, p.lower, p.upper,
    p.exterior, ?_, p.positive, ?_⟩
  · exact fun σ hs x hx hlow => (p.shape σ hs).at_low_slope (hmod σ hs) hx.2 hlow
  · intro h
    obtain ⟨s, hb⟩ := p.early h
    exact ⟨s.affine, s.nPos, s.nBound, s.hBound, s.switch,
      (p.shape (-1) (Or.inl rfl)).order (hmod (-1) (Or.inl rfl)) hb⟩

/-- Conditional Theorem 15.18 starting from the comparison functions. -/
theorem CurvaturePair.sign {d3 : ℝ} (p : CurvaturePair d3) : d3 < 0 := p.comparisons.sign

end FourCycles.Jacobi
