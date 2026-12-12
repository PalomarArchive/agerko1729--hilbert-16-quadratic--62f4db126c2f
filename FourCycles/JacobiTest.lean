module

public import FourCycles.JacobiComparison
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Curvature tests of §§14–15

The inputs to the algebraic comparisons are the projected force formulas
and interval bounds of §12. Derivatives with respect to height are
represented by their values at the specified position.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

/-- Pointwise form of the interior Jacobi expression. -/
def interiorExpression (l W D S v : ℝ) := l - 6/25 + D*W + 4*(D*v)/5 + S*(D*v)^2

/-- Lemma 14.3, first test, for every signed velocity. -/
theorem interior_test {l W D S v α : ℝ} (hD : 0 < D) (hα : α < 1)
    (hS : 0 < S + 1 - α)
    (hdisc : (1+3*α)^2/100 < (l - 6/25 + α*D*W) * (S + 1 - α))
    (hv : D*v^2 < W + 3*v/5) : 0 < interiorExpression l W D S v := by
  have hp := mul_pos (sub_pos.mpr hα) (mul_pos hD (sub_pos.mpr hv))
  have hq : 0 < (S + 1 - α) *
      (interiorExpression l W D S v - (1-α)*D*(W+3*v/5-D*v^2)) := by
    unfold interiorExpression
    nlinarith only [hdisc, sq_nonneg ((S + 1 - α)*(D*v) + (1+3*α)/10)]
  linarith only [hp, pos_of_mul_pos_right hq hS.le]

theorem interior_late_iff {l D W : ℝ} (h : 0 < D * W) :
    1/4 < l + 5 * D * W / 9 ↔ 9/5 * max 0 (1/4 - l) < D * W := by
  rcases le_total l (1/4) with hl | hl
  · rw [max_eq_right (sub_nonneg.mpr hl)]
    constructor <;> intro hh <;> linarith
  · rw [max_eq_left (sub_nonpos.mpr hl)]
    constructor <;> intro hh <;> linarith

/-- The late-branch replacement in Lemma 15.7. Here
`y = -W ξ'/ξ²` is strictly positive. -/
theorem replacement_positive {l ξ x y : ℝ} (hξ : ξ = 9/5*(1/4-l))
    (hpos : 0 < ξ) (hy : 0 < y) :
    0 < l - 6/25 + ξ + 4*x/5 + (1 + l/ξ + y) * x^2 := by
  have hL : 6/25 < l + ξ := by linarith
  have hd : 0 ≤ (l + ξ)^2 - 2 * (l + ξ) / 5 + 4*l/25 := by
    rw [hξ]
    nlinarith only [sq_nonneg (l - 3/16)]
  by_cases hx : x = 0
  · subst x
    linarith
  have hn : 0 ≤ (l + ξ) * (ξ * (l - 6/25 + ξ + 4*x/5) + (ξ + l) * x^2) := by
    nlinarith only [mul_nonneg hpos.le hd, sq_nonneg ((l + ξ)*x + 2*ξ/5)]
  have hh := nonneg_of_mul_nonneg_right hn (show 0 < l + ξ by linarith)
  have hq : 0 ≤ l - 6/25 + ξ + 4*x/5 + (1 + l/ξ) * x^2 := by
    apply nonneg_of_mul_nonneg_right _ hpos
    convert! hh using 1
    field_simp
  nlinarith only [hq, mul_pos hy (sq_pos_of_ne_zero hx)]

/-- Stationarity of the ratio of comparison functions implies the
velocity inequality in the first interior test, on either leg. -/
theorem stationary_test {vi ve Wi We Di De Ji Je : ℝ}
    (hv : 0 < vi * ve) (hi : 0 < Ji) (he : 0 < Je) (hDe : 0 ≤ De)
    (hreturn : -5*We/3 < ve)
    (heq : (3/5 + Wi/vi - Di*vi)/Ji = (3/5 + We/ve + De*ve)/Je) :
    Di*vi^2 < Wi + 3*vi/5 := by
  have hvi : vi ≠ 0 := left_ne_zero_of_mul hv.ne'
  have hve : ve ≠ 0 := right_ne_zero_of_mul hv.ne'
  have hext : 0 < We + 3*ve/5 + De*ve^2 := by
    linarith only [hreturn, mul_nonneg hDe (sq_nonneg ve)]
  have hid : (Wi + 3*vi/5 - Di*vi^2) * (ve^2 * Je) =
      (We + 3*ve/5 + De*ve^2) * (vi*ve*Ji) := by
    field_simp at heq
    linear_combination ve/5 * heq
  exact sub_pos.mp (pos_of_mul_pos_left (hid.symm ▸ mul_pos hext (mul_pos hv hi)) (by positivity))

/-! ## Exterior reference slope (Lemma 14.1) -/

/-- Common domain for the lower and upper projections. -/
structure ProjectedDomain (D σ j w : ℝ) : Prop where
  side : (σ = 1 ∧ 0 < D ∧ w ≤ 2*(2*D+5)/(7*(2*D+5)-10)) ∨
    (σ = -1 ∧ 4 < D ∧ w ≤ 2/7)
  jPos : 0 < j
  jBound : j < 2*D/5
  wPos : 0 < w
  wBound : w < 2/5

def gamma (P : ℝ) := 1/4 - 1/(4*P^2)

def refSlope (D σ j w : ℝ) :=
  gamma (2*D+5*σ) - (1-w)^2*(D-2*j+σ)*(D-2*j+j*w)/(2*D+5*σ)^2

theorem refSlope_cap {D σ j w : ℝ} (h : ProjectedDomain D σ j w) :
    refSlope D σ j w - 6/25 ≤ (gamma (2*D+5*σ) - 6/25)*w^2*(3-2*w) := by
  have hP : 0 < 2*D+5*σ := by rcases h.side with ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩ <;> linarith
  have hD : 0 < D := by linarith only [h.jPos, h.jBound]
  have hφ : 0 ≤ 2*(D-2*j+j*w)+(2-w)*(D/5 + σ) := by
    have hjw := mul_pos h.jPos h.wPos
    have hw : 0 < 2 - w := by linarith only [h.wBound]
    rcases h.side with ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩
    · linarith only [hjw, h.jBound, hD, mul_pos hw (show 0 < D/5+1 by linarith)]
    · have hh := mul_lt_mul_of_pos_left (show -(1/5) < D/5-1 by linarith) hw
      linarith only [hjw, hh, h.wPos, h.jBound, hd]
  have hgap := mul_nonneg (sq_nonneg (1-w))
    (mul_nonneg (sub_nonneg.mpr h.jBound.le) hφ)
  have he : (2*D+5*σ)^2 *
      ((gamma (2*D+5*σ) - 6/25)*w^2*(3-2*w) - (refSlope D σ j w - 6/25)) =
      (1-w)^2*((2*D/5-j)*(2*(D-2*j+j*w)+(2-w)*(D/5 + σ))) := by
    unfold refSlope gamma
    generalize hp : 2*D+5*σ = P at hP ⊢
    field_simp
    rw [← hp]
    rcases h.side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he.symm ▸ hgap) (sq_pos_of_pos hP))


private theorem low_width {P : ℝ} (hP : 5 < P) :
    (gamma P - 6/25) * (2*P/(7*P-10))^2 ≤ 1/1125 := by
  have hn : 0 < 7*P - 10 := by linarith
  have hp : P ≠ 0 := by linarith
  have hid : 1/1125 - (gamma P - 6/25) * (2*P/(7*P-10))^2 =
      (2*P-35)^2 / (1125*(7*P-10)^2) := by
    unfold gamma
    generalize hd : 7*P-10 = d at hn ⊢
    field_simp
    rw [← hd]
    ring
  rw [← sub_nonneg, hid]
  positivity

private theorem shape_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    x^2 * (3-2*x) ≤ y^2 * (3-2*y) := by
  have hq : 0 ≤ (3*(x+y) - 2*(x^2+x*y+y^2)) := by
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr (hxy.trans hy)),
      mul_nonneg (hx.trans hxy) (sub_nonneg.mpr hy), sq_nonneg (x-y)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hq]

/-- Uniform reference deficit estimate at the clipped width. -/
theorem ProjectedDomain.width {D σ j w : ℝ} (h : ProjectedDomain D σ j w) :
    ∃ b : ℝ, w ≤ b ∧ 2/7 ≤ b ∧ b ≤ 1 ∧ (gamma (2*D+5*σ) - 6/25)*b^2 ≤ 1/1125 := by
  let P := 2*D+5*σ
  change ∃ b : ℝ, w ≤ b ∧ 2/7 ≤ b ∧ b ≤ 1 ∧ (gamma P - 6/25)*b^2 ≤ 1/1125
  rcases h.side with ⟨hs, hd, hw⟩ | ⟨hs, hd, hw⟩
  · have hP : 5 < P := by unfold P; rw [hs]; linarith
    have hn : 0 < 7*P-10 := by linarith
    refine ⟨2*P/(7*P-10), ?_, (le_div_iff₀ hn).mpr (by linarith),
      (div_le_iff₀ hn).mpr (by linarith), low_width hP⟩
    simpa only [P, hs, mul_one] using hw
  · refine ⟨2/7, hw, le_rfl, by norm_num, ?_⟩
    have hq : gamma P ≤ 1/4 := sub_le_self _ (by positivity)
    linarith

/-- The exterior slope threshold 31/128 used in Lemma 14.1. -/
theorem refSlope_margin {D σ j w : ℝ} (h : ProjectedDomain D σ j w) :
    refSlope D σ j w < 31/128 := by
  let P := 2*D+5*σ
  have hcap := refSlope_cap h
  have hw₃ : 0 ≤ 3 - 2*w := by linarith only [h.wBound]
  rcases le_or_gt (gamma P) (6/25) with hl | hl
  · have hn := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sq_nonneg w)) hw₃
    exact lt_of_le_of_lt (sub_nonpos.mp (hcap.trans hn)) (by norm_num)
  have hw : ∃ b : ℝ, w ≤ b ∧ 2/7 ≤ b ∧ b ≤ 1 ∧ (gamma P - 6/25)*b^2 ≤ 1/1125 := h.width
  obtain ⟨b, hb, hblo, hbhi, hh⟩ := hw
  have hsh := mul_le_mul_of_nonneg_left (shape_mono h.wPos.le hb hbhi) (sub_nonneg.mpr hl.le)
  have hsh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 3 - 2*b by linarith)
  unfold P at hsh hsh'
  nlinarith only [hsh, hsh', hblo, hcap]

/-- The coefficient comparison derived from the angular wall inequalities. -/
theorem wall_coefficient {H j β ν V ρ u : ℝ} (hH : 0 < H) (hj : 0 < j)
    (hr : 0 < ρ) (hr' : ρ < 1) (hwall : 0 < β - ν + V + u)
    (hv : V < ρ * (H*ν - (H-j)*β)/H) (hu : u < (1-ρ)*ν) : 0 < β := by
  have hfactor : 0 < H*(1-ρ)+ρ*j := add_pos (mul_pos hH (sub_pos.mpr hr')) (mul_pos hr hj)
  have hb : 0 < (H*(1-ρ)+ρ*j)*β := by
    nlinarith only [(lt_div_iff₀ hH).mp hv, mul_lt_mul_of_pos_left hu hH, mul_pos hH hwall]
  exact pos_of_mul_pos_right hb hfactor.le

/-- The signed slope correction from the projected residues. The exterior
has negative section displacement `s`, the interior has positive displacement. -/
theorem slope_correction {s m c V N j H : ℝ} (hs : s ≠ 0) (hm : 0 < m) (hc : 0 < c)
    (hv : 0 ≤ V) (hn : 0 ≤ N) (hw : 0 ≤ j*m+(H+m)*s) :
    0 < s * (m*c/s + m*V*N*(j*m+(H+m)*s)/s^3) := by
  have he : s * (m*c/s + m*V*N*(j*m+(H+m)*s)/s^3) =
      m*c + m*V*N*(j*m+(H+m)*s)/s^2 := by field_simp
  rw [he]
  positivity


/-! ## Small exterior deficit in Lemma 15.14 -/

private theorem small_deficit_j {D σ j w δ : ℝ}
    (h : ProjectedDomain D σ j w) (hδ : δ < 9/1000)
    (he : 1/4 + (1-w)^2*(D+σ-2*j)*(D-(2-w)*j) ≤ (2*D+5*σ)^2 * δ) :
    5*D/14 < j := by
  by_contra! hj
  have hD : 0 < D := by linarith only [h.jBound, h.jPos]
  have hw : 0 ≤ 2-w := by linarith only [h.wBound]
  have hs : 0 ≤ 2*D/7 + σ := by
    rcases h.side with ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩ <;> linarith
  have hab : 2*D/7 + σ ≤ D+σ-2*j := by linarith
  have hxy : D*(4+5*w)/14 ≤ D-(2-w)*j := by
    nlinarith only [mul_le_mul_of_nonneg_left hj hw]
  have hq : 0 ≤ -5*w^2 + 4*w + 23/5 := by nlinarith only [h.wPos, h.wBound]
  have hmul : 27/175 ≤ (1-w)^2 * (4+5*w)/14 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h.wBound.le) hq]
  have hprod : 27/175*D ≤ (1-w)^2 * (D-(2-w)*j) := by
    nlinarith only [mul_le_mul_of_nonneg_left hxy (sq_nonneg (1-w)),
      mul_le_mul_of_nonneg_right hmul hD.le]
  have hlarge : 9/1000*(2*D+5*σ)^2 < 1/4 + 27/175*D*(2*D/7+σ) := by
    rcases h.side with ⟨rfl, hd, _⟩ | ⟨rfl, hd, _⟩
    · nlinarith only [sq_nonneg (D - 35/22)]
    · nlinarith only [hd]
  have hmin := mul_le_mul hab hprod (show 0 ≤ 27/175*D by positivity) (hs.trans hab)
  nlinarith only [hmin, hlarge, he, mul_le_mul_of_nonneg_left hδ.le (sq_nonneg (2*D+5*σ))]

/-- The cubic at an exterior point exceeds half the maximum on the
nonnegative ray. -/
theorem cubic_half_max {z s t : ℝ} (hz : 0 ≤ z) (hs : 0 < s)
    (ht : s/3 < t) (ht' : t < 2*s/3) : z^2*(s-z) < 2*(t^2*(s-t)) := by
  have hmax : z^2*(s-z) ≤ 4*s^3/27 := by
    nlinarith only [mul_nonneg (sq_nonneg (3*z-2*s)) (show 0 ≤ 3*z+s by linarith)]
  have hq : 0 < -t^2 + 2*s*t/3 + 2*s^2/9 := by
    nlinarith only [sq_pos_of_pos hs, mul_pos (show 0 < t by linarith) (sub_pos.mpr ht')]
  nlinarith only [hmax, mul_pos (sub_pos.mpr ht) hq]

/-- The exterior slope bound at the turn and the corresponding interior
cubic bound imply `1/4 - W'i < 2δ` on the whole interior projection. -/
theorem small_deficit {D σ j w B δ z l : ℝ} (h : ProjectedDomain D σ j w)
    (hδ : δ < 9/1000) (hB : 0 < B) (hz : 0 ≤ z)
    (he : 1/4 + (1-w)^2*(D+σ-2*j)*(D-(2-w)*j) ≤ (2*D+5*σ)^2 * δ)
    (het : B * (j*(1-w))^2 * (D-j-j*(1-w)) ≤ gamma (2*D+5*σ) - (1/4-δ))
    (hi : gamma (2*D+5*σ) - l ≤ B * z^2*(D-j-z)) : 1/4 - l < 2*δ := by
  have hj := small_deficit_j h hδ he
  have hs : 0 < D-j := by linarith only [h.jBound, h.jPos]
  have ht : (D-j)/3 < j*(1-w) := by
    nlinarith only [mul_lt_mul_of_pos_left h.wBound h.jPos, hj]
  have ht' : j*(1-w) < 2*(D-j)/3 := by nlinarith only [h.jBound, mul_pos h.jPos h.wPos]
  have hg : gamma (2*D+5*σ) ≤ 1/4 := sub_le_self _ (by positivity)
  nlinarith only [hi, het, hg, mul_lt_mul_of_pos_left (cubic_half_max hz hs ht ht') hB]


theorem grows {H : ℝ → ℝ} {x : ℝ} (h : 0 < deriv H x) :
    ∀ᶠ y in 𝓝[>] x, H x < H y := by
  have hd := (differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt.sub_const (H x)
  have he := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x)).eventually
    (eventually_gt_nhds h)
  filter_upwards [he, self_mem_nhdsWithin] with y hy hx
  have hp := pos_of_slope_pos hx hy (sub_self (H x))
  exact sub_pos.mp hp


theorem falls {H : ℝ → ℝ} {x : ℝ} (h : deriv H x < 0) :
    ∀ᶠ y in 𝓝[<] x, H x < H y := by
  have hd := (differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt
  have he := ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE x)).eventually
    (eventually_lt_nhds h)
  filter_upwards [he, self_mem_nhdsWithin] with y hy hx
  have hh : (H y - H x) / (y - x) < 0 := by simpa [slope, div_eq_inv_mul] using hy
  rwa [div_lt_iff_of_neg (sub_neg.mpr hx), zero_mul, sub_pos] at hh

private theorem second_grows {H : ℝ → ℝ} {x : ℝ} (hc : ContinuousAt H x)
    (h₁ : deriv H x = 0) (h₂ : 0 < deriv (deriv H) x) :
    ∀ᶠ y in 𝓝[>] x, H x < H y := by
  have hu := grows h₂
  rw [h₁] at hu
  obtain ⟨b, hb, hv⟩ := (nhdsGT_basis x).eventually_iff.mp hu
  have hh : ContinuousOn H (Ico x b) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hj
    · exact hc.continuousWithinAt
    · exact (differentiableAt_of_deriv_ne_zero (hv ⟨hj, hy.2⟩).ne').continuousAt.continuousWithinAt
  have hm : StrictMonoOn H (Ico x b) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) hh
    rw [interior_Ico]
    exact fun _ hy => hv hy
  filter_upwards [Ioo_mem_nhdsGT hb] with y hy
  exact hm ⟨le_rfl, hb⟩ ⟨hy.1.le, hy.2⟩ hy.1

/-- Local smooth continuations of a piecewise-smooth ratio. At an
upward jump the stationary condition is vacuous. At a smooth join
only the right continuation needs the strict stationary test. -/
structure LocalComparison (H : ℝ → ℝ) (x : ℝ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  leftEq : H =ᶠ[𝓝[<] x] left
  rightEq : H =ᶠ[𝓝[>] x] right
  leftAt : H x = left x
  rightAt : H x = right x
  rightCont : ContinuousAt right x
  jump : deriv left x ≤ deriv right x
  stationary : deriv left x = 0 → deriv right x = 0 → 0 < deriv (deriv right) x

/-- Neither a smooth stationary point nor an upward corner can be a
local maximum. -/
theorem LocalComparison.no_max {H : ℝ → ℝ} {x : ℝ} (p : LocalComparison H x) : ¬ IsLocalMax H x := by
  intro h
  have hl : 0 ≤ deriv p.left x := by
    by_contra! hn
    have hv : ∀ᶠ y in 𝓝[<] x, H y ≤ H x := nhdsWithin_le_nhds h
    obtain ⟨y, hy, heq, hg⟩ := (hv.and (p.leftEq.and (falls hn))).exists
    rw [heq, p.leftAt] at hy
    exact hg.not_ge hy
  have hr : ∀ᶠ y in 𝓝[>] x, p.right x < p.right y := by
    rcases eq_or_lt_of_le (hl.trans p.jump) with hz | hp
    · exact second_grows p.rightCont hz.symm (p.stationary (by linarith [p.jump]) hz.symm)
    · exact grows hp
  have hv : ∀ᶠ y in 𝓝[>] x, H y ≤ H x := nhdsWithin_le_nhds h
  obtain ⟨y, hy, heq, hg⟩ := (hv.and (p.rightEq.and hr)).exists
  rw [heq, p.rightAt] at hy
  exact hg.not_ge hy

/-- At a smooth stationary point of a positive ratio of columns the
leading curvature terms are a positive one minus a negative one. -/
theorem ratio_second_pos {H Q R : ℝ → ℝ} {x : ℝ}
    (hprod : Q =ᶠ[𝓝 x] H * R)
    (hH : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H y)
    (hR : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R y)
    (hH' : DifferentiableAt ℝ (deriv H) x) (hR' : DifferentiableAt ℝ (deriv R) x)
    (hpos : 0 < H x) (hr : 0 < R x) (hd : deriv H x = 0)
    (hQ : 0 < deriv (deriv Q) x) (hRneg : deriv (deriv R) x ≤ 0) :
    0 < deriv (deriv H) x := by
  have heq : deriv Q =ᶠ[𝓝 x] deriv H * R + H * deriv R := by
    filter_upwards [hprod.deriv, hH, hR] with y hy hh hr
    rw [hy]
    exact (hh.hasDerivAt.mul hr.hasDerivAt).deriv
  have he := (((hH'.hasDerivAt.mul hR.self_of_nhds.hasDerivAt).add
    (hH.self_of_nhds.hasDerivAt.mul hR'.hasDerivAt)).congr_of_eventuallyEq heq).deriv
  rw [hd] at he
  exact pos_of_mul_pos_left (by
    linarith only [he, hQ, mul_nonpos_of_nonneg_of_nonpos hpos.le hRneg]) hr.le


/-- The common residue and angular wall variables of Lemma 14.1.
`t` is the slope loss relative to the reference profile. -/
structure Residues where
  P : ℝ
  H : ℝ
  j : ℝ
  m : ℝ
  Z : ℝ
  N : ℝ
  w : ℝ
  β : ℝ
  ν : ℝ
  V : ℝ
  c : ℝ
  k : ℝ
  ρ : ℝ
  jPos : 0 < j
  hBound : j < H
  mPos : 0 < m
  mBound : m < P/5
  wPos : 0 < w
  wBound : w < 2/5
  wClip : H*w ≤ m
  nClip : j*w ≤ N
  nBound : N ≤ m
  position : Z = j*(1-w)
  positive : 0 < V
  determinant : c = H*ν-(H-j)*β
  angular : 0 < k
  fraction : 0 < ρ ∧ ρ < 1
  identity : P^2*ν = (P-3*m)*k/j+H*k^2
  wall : -j*k^2/P^2 < β-ν+V
  size : V < ρ*c/H
  width : j*k^2/P^2 < (1-ρ)*ν

namespace Residues

variable (p : Residues)

def R := p.β - p.ν

def K := p.m*p.Z^2*p.N/(p.j*p.w)

theorem hPos : 0 < p.H := p.jPos.trans p.hBound
theorem pPos : 0 < p.P := by linarith only [p.mPos, p.mBound]
theorem nPos : 0 < p.N := (mul_pos p.jPos p.wPos).trans_le p.nClip
theorem zPos : 0 < p.Z := by rw [p.position]; exact mul_pos p.jPos (by linarith only [p.wBound])
theorem kPos : 0 < p.K :=
  div_pos (mul_pos (mul_pos p.mPos (sq_pos_of_pos p.zPos)) p.nPos) (mul_pos p.jPos p.wPos)

theorem det_pos : 0 < p.c :=
  pos_of_mul_pos_right ((div_pos_iff_of_pos_right p.hPos).mp (p.positive.trans p.size)) p.fraction.1.le

theorem coefficient : 0 < p.β := by
  have h := p.wall
  rw [neg_mul, neg_div] at h
  have hs := p.size
  rw [p.determinant] at hs
  exact wall_coefficient p.hPos p.jPos p.fraction.1 p.fraction.2 (by linarith) hs p.width

theorem shift {t : ℝ} (ht : p.m*p.Z^2*p.c/(p.j*p.w) < t) : 0 < t :=
  (div_pos (mul_pos (mul_pos p.mPos (sq_pos_of_pos p.zPos)) p.det_pos)
    (mul_pos p.jPos p.wPos)).trans ht

private theorem clip : 6*p.j*p.P ≤ 25*p.Z*(p.P-3*p.m) := by
  have hl : 3/5*p.j ≤ p.Z := by
    rw [p.position]
    nlinarith only [mul_le_mul_of_nonneg_left p.wBound.le p.jPos.le]
  have hu : 2/5*p.P ≤ p.P-3*p.m := by linarith only [p.mBound]
  nlinarith only [mul_le_mul hl hu (by linarith only [p.pPos]) p.zPos.le]

/-- In the unfavorable residue case the angular loss is quadratic
in the slope loss. -/
theorem quadratic {t : ℝ} (ht : p.m*p.Z^2*p.c/(p.j*p.w) < t) (hr : p.R < 0) :
    p.K*(p.j*p.k^2/p.P^2) ≤ (p.N*p.w/p.m) * (25/6)^2 * t^2 := by
  have hp := p.pPos
  have hm := p.mPos
  have hj := p.jPos
  have hw := p.wPos
  have hz := p.zPos
  have ha := p.angular
  have hn := p.nPos
  have hc : p.j*p.ν ≤ p.c := by
    rw [p.determinant]
    unfold R at hr
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.hBound.le) hr.le]
  have he : (p.P-3*p.m)*p.k ≤ p.P^2*p.c := by
    have h : (p.P-3*p.m)*p.k/p.j ≤ p.P^2*p.ν := by
      rw [p.identity]
      exact le_add_of_nonneg_right (mul_nonneg p.hPos.le (sq_nonneg _))
    nlinarith only [(div_le_iff₀ hj).mp h, mul_le_mul_of_nonneg_left hc (sq_nonneg p.P)]
  have h₁ : p.m*p.Z*p.k ≤ 25/6*p.w*t*p.P := by
    apply le_of_mul_le_mul_left _ (mul_pos hj hp)
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ p.m*p.Z^2),
      mul_le_mul_of_nonneg_left p.clip (by positivity : 0 ≤ p.m*p.Z*p.k),
      mul_le_mul_of_nonneg_left ((div_lt_iff₀ (mul_pos hj hw)).mp ht).le (sq_nonneg p.P)]
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ p.m*p.Z*p.k) h₁ 2
  unfold K
  field_simp
  nlinarith only [h₂]

end Residues


namespace Residues

variable (p : Residues)

def displacement := p.K * (p.R - p.β*p.j*p.w/p.m + p.V*p.N/(p.j*p.w))

def correction := (1-p.H*p.w/p.m)*p.R + p.V*p.N/(p.j*p.w)

theorem displacement_estimate {t : ℝ} (ht : p.m*p.Z^2*p.c/(p.j*p.w) < t) :
    p.K*p.correction < p.displacement + p.N*p.w/p.m*t := by
  have hw := p.wPos
  have hm := p.mPos
  have hn := p.nPos
  have hj := p.jPos
  calc
    _ = p.displacement + p.N*p.w/p.m*(p.m*p.Z^2*p.c/(p.j*p.w)) := by
      unfold correction displacement K R
      rw [p.determinant]
      field_simp
      ring
    _ < _ := by linarith only [mul_lt_mul_of_pos_left ht (div_pos (mul_pos hn hw) hm)]

/-- Lemma 14.1, force loss relative to the reference. -/
theorem force_loss {t : ℝ} (ht : p.m*p.Z^2*p.c/(p.j*p.w) < t) :
    -(p.w*t*(1+(25/6)^2*t)) < p.displacement := by
  have hw := p.wPos
  have hm := p.mPos
  have hn := p.nPos
  have hj := p.jPos
  have hH := p.hPos
  have hv := p.positive
  have he := p.displacement_estimate ht
  have ht' := p.shift ht
  have hfactor : 0 ≤ 1-p.H*p.w/p.m := sub_nonneg.mpr ((div_le_one hm).mpr p.wClip)
  have hN : p.N*p.w/p.m ≤ p.w :=
    (div_le_iff₀ hm).mpr ((mul_le_mul_of_nonneg_right p.nBound hw.le).trans_eq (mul_comm _ _))
  have hr : -(p.N*p.w/p.m*(25/6)^2*t^2) ≤ p.K*p.correction := by
    rcases le_or_gt 0 p.R with h | h
    · unfold correction
      have hk := p.kPos
      exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    have h₁ : p.R ≤ (1-p.H*p.w/p.m)*p.R := by
      have he' := mul_le_mul_of_nonpos_right (sub_le_self (1:ℝ) (by positivity : 0 ≤ p.H*p.w/p.m)) h.le
      simpa only [one_mul] using he'
    have h₂ : p.V ≤ p.V*p.N/(p.j*p.w) :=
      (le_div_iff₀ (mul_pos hj hw)).mpr (mul_le_mul_of_nonneg_left p.nClip hv.le)
    have h₃ : -(p.j*p.k^2/p.P^2) ≤ p.correction := by
      have hl := p.wall
      rw [neg_mul, neg_div] at hl
      exact hl.le.trans (add_le_add h₁ h₂)
    linarith only [mul_le_mul_of_nonneg_left h₃ p.kPos.le, p.quadratic ht h]
  nlinarith only [he, hr, mul_le_mul_of_nonneg_right hN (show 0 ≤ t*(1+(25/6)^2*t) by positivity)]


/-- Slope loss from the two common exterior residue formulas. -/
def slopeLoss (D : ℝ) := p.β*p.Z^2*(D-p.j-p.Z) + p.m*p.Z^2*p.c/(p.j*p.w) +
  p.m*p.V*p.Z^2*p.N*(p.j*p.m-(p.H+p.m)*p.j*p.w)/(p.j*p.w)^3

theorem slope_bound {D : ℝ} (hD : p.j < 2*D/5) (hclip : (p.H+p.m)*p.w ≤ p.m) :
    p.m*p.Z^2*p.c/(p.j*p.w) < p.slopeLoss D := by
  have hw := p.wPos
  have hm := p.mPos
  have hn := p.nPos
  have hj := p.jPos
  have hz := p.zPos
  have hv := p.positive
  have hb := p.coefficient
  have hl : 0 < D-p.j-p.Z := by rw [p.position]; nlinarith only [hD, hj, mul_pos hj hw]
  have h₁ : 0 < p.β*p.Z^2*(D-p.j-p.Z) := by positivity
  have hu : 0 ≤ p.j*p.m-(p.H+p.m)*p.j*p.w := by
    nlinarith only [mul_le_mul_of_nonneg_left hclip hj.le]
  unfold slopeLoss
  exact (lt_add_of_pos_left _ h₁).trans_le (le_add_of_nonneg_right (by positivity))

end Residues


/-- The two projections use `σ = 1` (lower) and `σ = -1`
(upper). `B,S,V` are the common residue coordinates. -/
structure Angular where
  σ : ℝ
  H : ℝ
  P : ℝ
  j : ℝ
  m : ℝ
  v : ℝ
  B : ℝ
  S : ℝ
  V : ℝ
  sign : σ = 1 ∨ σ = -1
  hPos : 0 < H
  pPos : 0 < P
  jPos : 0 < j
  mPos : 0 < m
  h : P = 2*H+3*σ
  mEq : m = j+σ
  energy : S = (gamma P - v*(1-v))/H

namespace Angular

variable (a : Angular)

def B₀ := (a.H-2*a.j)/(a.P^2*a.j^2)
def S₀ := (a.H-a.j)*a.B₀/a.H
def β := a.B-a.B₀
def ν := a.S-a.S₀
def c := a.H*a.S - (a.H-a.j)*a.B
def k := a.σ * (a.P*a.v/a.H-a.m/a.j)
def r := -a.v/a.H
def Q := 1+a.σ*a.H
def C := (1-a.Q)*a.r^2-a.σ*a.r
def e := (1+a.j/a.m)*((a.Q-a.σ*a.P)/a.P^2-a.C)-(a.B+a.V)/a.m
def wall := (a.σ+(2*a.Q-1)*a.r)*(a.r*a.j/a.m-1/a.P)+a.σ*(1+a.j/a.m)*a.r-a.e

theorem determinant : a.c = a.H*a.ν-(a.H-a.j)*a.β := by
  unfold c ν β S₀
  have := a.hPos
  field_simp
  ring

theorem identity : a.P^2*a.ν = (a.P-3*a.m)*a.k/a.j + a.H*a.k^2 := by
  have := a.pPos
  have := a.hPos
  have := a.jPos
  unfold ν S₀ B₀ k
  rw [a.energy]
  unfold gamma
  field_simp
  rw [a.h, a.mEq]
  rcases a.sign with h | h <;> rw [h] <;> ring

/-- Evaluation of the angular wall at the common nullcline point. -/
theorem wall_eq : a.m*a.wall = a.β-a.ν+a.V+a.j*a.k^2/a.P^2 := by
  have := a.mPos
  have := a.pPos
  have := a.hPos
  have := a.jPos
  unfold wall e C Q r β ν S₀ B₀ k
  rw [a.energy]
  unfold gamma
  field_simp
  rw [a.h, a.mEq]
  rcases a.sign with h | h <;> rw [h] <;> ring

end Angular

namespace Angular

variable (a : Angular)

def v₀ := a.H*a.m/(a.P*a.j)

theorem ν_eq : a.H*a.ν = (a.v₀-a.v)*(1-a.v₀-a.v) := by
  have := a.hPos
  have := a.jPos
  have := a.pPos
  unfold ν v₀ S₀ B₀
  rw [a.energy]
  unfold gamma
  field_simp
  rw [a.h, a.mEq]
  rcases a.sign with h | h <;> rw [h] <;> ring

theorem lower_width (hσ : a.σ = 1) (hk : 0 < a.k) (hj : a.j < 2*(a.H-1)/5) :
    0 < 2*a.j/a.P ∧ 2*a.j/a.P < 1 ∧ a.j*a.k^2/a.P^2 < (1-2*a.j/a.P)*a.ν := by
  have hp := a.pPos
  have hh := a.hPos
  have hj' := a.jPos
  have hP := a.h
  have hm := a.mEq
  rw [hσ] at hP hm
  have h₁ : 2*a.j/a.P < 2/5 := (div_lt_iff₀ hp).mpr (by linarith)
  have h₂ : a.j < (1-2*a.j/a.P)*a.H := by
    nlinarith only [hj, hh, mul_lt_mul_of_pos_right h₁ hh]
  have h₃ : a.H*a.k^2 < a.P^2*a.ν := by
    rw [a.identity]
    have hg : 0 < a.P - 3*a.m := by linarith
    exact lt_add_of_pos_left _ (by positivity)
  refine ⟨by positivity, by linarith, (div_lt_iff₀ (sq_pos_of_pos hp)).mpr ?_⟩
  nlinarith only [mul_lt_mul_of_pos_left h₃ (show 0 < 1-2*a.j/a.P by linarith),
      mul_le_mul_of_nonneg_right h₂.le (sq_nonneg a.k)]

private theorem upper_factor {u j : ℝ} (hu : 2 < u) (hclip : j < 2*(u+2)/5) :
    j*(u-1) < (1-j/u)*(u+1)*(u+5) := by
  have hc : 0 < u^3+12*u^2-5*u-20 := by
    nlinarith only [hu, pow_pos (sub_pos.mpr hu) 3, sq_nonneg (u-2)]
  have he : 0 < u*(u-1)+(u+1)*(u+5) := by nlinarith
  have := mul_lt_mul_of_pos_right hclip he
  have hu' : 0 < u := by linarith
  field_simp
  nlinarith only [this, hc]

theorem upper_width {u : ℝ} (hσ : a.σ = -1) (hu : 2 < u) (hH : a.H = u+1)
    (hclip : a.j < 2*(u+2)/5) (hv : 1/3 < a.v) (hord : a.v < a.v₀) :
    0 < a.k ∧ 0 < a.j/u ∧ a.j/u < 1 ∧ a.j*a.k^2/a.P^2 < (1-a.j/u)*a.ν := by
  have hp := a.pPos
  have hh := a.hPos
  have hj := a.jPos
  have hP := a.h
  have hm := a.mEq
  have hu' : 0 < u := by linarith
  rw [hH, hσ] at hP
  rw [hσ] at hm
  have hk : a.k = a.P*(a.v₀-a.v)/a.H := by
    unfold k v₀
    rw [hσ]
    field_simp
    ring
  have h₀ : (2*u+4)*a.v₀ < u+1 := by
    have he : (2*u+4)*a.m < a.P*a.j := by rw [hm, hP]; nlinarith only [hclip]
    unfold v₀
    rw [← mul_div_assoc, div_lt_iff₀ (mul_pos hp hj), ← hH]
    nlinarith only [mul_lt_mul_of_pos_left he hh]
  have hhalf : a.v₀ < 1/2 := by
    by_contra! hn
    nlinarith only [h₀, mul_le_mul_of_nonneg_left hn (show 0 ≤ 2*u+4 by linarith)]
  have h₁ : (u+5)*(a.v₀-a.v) < (u-1)*(1-a.v₀-a.v) := by nlinarith only [h₀, hv]
  have h₂ := upper_factor hu hclip
  have h₃ : a.j*(a.v₀-a.v) < (1-a.j/u)*a.H*(1-a.v₀-a.v) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ u+5 by linarith)
    rw [hH]
    nlinarith only [mul_lt_mul_of_pos_left h₁ hj, mul_lt_mul_of_pos_right h₂
      (show 0 < 1-a.v₀-a.v by linarith)]
  have hd := sub_pos.mpr hord
  refine ⟨by rw [hk]; positivity, div_pos hj hu', (div_lt_one hu').mpr (by linarith), ?_⟩
  have hn : a.ν = (a.v₀-a.v)*(1-a.v₀-a.v)/a.H := (eq_div_iff hh.ne').mpr
    ((mul_comm _ _).trans a.ν_eq)
  have heq : a.j*a.k^2/a.P^2 = (a.j*(a.v₀-a.v))*((a.v₀-a.v)/a.H^2) := by
    rw [hk]; field_simp
  rw [heq, hn]
  convert! mul_lt_mul_of_pos_right h₃ (show 0 < (a.v₀-a.v)/a.H^2 by positivity) using 1
  field_simp

end Angular


namespace Angular

variable (a : Angular)

/-- Wall and clip inequalities put the two projections in the
common domain used by `Residues.force_loss`. -/
def residues (ρ w : ℝ) (hj : a.j < a.H) (hm : a.m < a.P/5)
    (hw : w ∈ Ioo (0:ℝ) (2/5)) (hclip : (a.H+a.m)*w ≤ a.m) (hsize : 2*a.j ≤ a.H+a.m)
    (hv : 0 < a.V) (hk : 0 < a.k) (hρ : 0 < ρ ∧ ρ < 1)
    (wall : 0 < a.wall) (size : a.V < ρ*a.c/a.H) (width : a.j*a.k^2/a.P^2 < (1-ρ)*a.ν) :
    Residues where
  P := a.P
  H := a.H
  j := a.j
  m := a.m
  Z := a.j*(1-w)
  N := a.m-a.j*w
  w := w
  β := a.β
  ν := a.ν
  V := a.V
  c := a.c
  k := a.k
  ρ := ρ
  jPos := a.jPos
  hBound := hj
  mPos := a.mPos
  mBound := hm
  wPos := hw.1
  wBound := hw.2
  wClip := by nlinarith only [hclip, mul_pos a.mPos hw.1]
  nClip := by nlinarith only [hclip, mul_le_mul_of_nonneg_right hsize hw.1.le]
  nBound := sub_le_self _ (mul_nonneg a.jPos.le hw.1.le)
  position := rfl
  positive := hv
  determinant := a.determinant
  angular := hk
  fraction := hρ
  identity := a.identity
  wall := by
    have h := mul_pos a.mPos wall
    rw [a.wall_eq] at h
    rw [neg_mul, neg_div]
    linarith only [h]
  size := size
  width := width

end Angular

end FourCycles.Jacobi
