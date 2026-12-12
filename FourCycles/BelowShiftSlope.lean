module

public import FourCycles.BelowTransition
public import FourCycles.BelowNegative

@[expose] public section

/-! # Exterior curvature under the force modification (§6.3) -/
namespace FourCycles.DoubleParams.Below
open Set Filter
open scoped Topology
noncomputable section
variable {p : DoubleParams} {y l : ℝ}

def slopeL (p : DoubleParams) (l y : ℝ) := p.slope y-l*RS p (δ p-1) y
def curvL (p : DoubleParams) (l y : ℝ) := curv p y-l*RC p (δ p-1) y
def denom (p : DoubleParams) (l y : ℝ) := (1-l)*J p+r p*p.b 1 y
def normalized (p : DoubleParams) (l y : ℝ) :=
  (1-l)*(z p y-δ p)+denom p l y/(1-z p y)

namespace Range
variable (s : Range p)
include s

theorem slope_d (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt p.slope (-p.Fd y*curv p y) y := by
  have hu : p.Fd y ≠ 0 := by
    rcases lt_or_gt_of_ne hn with he|he
    · exact (p.Fd_pos hy.1 (p.A_low s.hp.1 he)).ne'
    exact (p.Fd_neg hy.1 (p.A_middle ⟨he,hy.2⟩)).ne
  exact (sd p s.hp s.hv.ne' hn hy.2).differentiableAt.hasDerivAt.congr_deriv (by unfold curv; field_simp)

theorem slopeL_d (l : ℝ) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt (slopeL p l) (-p.Fd y*curvL p l y) y := by
  apply ((s.slope_d hy hn).sub ((s.Rsd (δ p-1) hy hn).const_mul l)).congr_deriv
  unfold curvL; ring

theorem normalized_eq (l : ℝ) (hn : y ≠ 1) (hy : y < p.K) :
    slopeL p l y = p.γ + a p*z p y^2*normalized p l y := by
  rw [slopeL,regular_eq,slope_eq p s.hp s.hv.ne' hn hy,Ψ_eq]
  unfold normalized denom S₀ pair; ring

theorem modified_down (hc : 3/2 < δ p) (hl : l ≤ 1) (hy : y ∈ Ioo (floor p) 1)
    (hg : p.γ ≤ slopeL p l y) : curvL p l y < 0 := by
  have hy' : y ∈ Ioo 0 p.K := ⟨(floor_pos p s.hq).trans hy.1,hy.2.trans s.hp.1⟩
  have hz := z_pos p s.hp.1 hy'
  have hd := sub_pos.mpr (z_low p s.hp.1 hy.2)
  have hZ := s.zp hy'.2
  have ha := s.ap
  have hr := s.rp
  have hv : 0 ≤ normalized p l y := by
    rw [s.normalized_eq l hy.2.ne hy'.2] at hg
    exact nonneg_of_mul_nonneg_right (by linarith only [hg]) (mul_pos ha (sq_pos_of_pos hz))
  have h₁ : 0 ≤ denom p l y := by
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl)
      (show z p y-δ p≤0 by linarith only [hc,hd])
    unfold normalized at hv
    by_contra! hh
    linarith only [hv,h₂,div_neg_of_neg_of_pos hh hd]
  have hb : 0 < b' p y :=
    div_pos_of_neg_of_neg (by linarith only [bpos p s.hq hy.1]) (Odd.pow_neg (by decide) (sub_neg.mpr hy.2))
  have hn : HasDerivAt (denom p l) (r p*b' p y) y :=
    ((bd p hy.2.ne).const_mul (r p)).const_add _
  have hd' := zd p hy'.2
  have hf := (((hd'.sub_const (δ p)).const_mul (1-l)).add (hn.div (hd'.const_sub 1) hd.ne'))
  change HasDerivAt (normalized p l) _ y at hf
  have hf' : 0 < deriv (normalized p l) y := by
    rw [hf.deriv]
    have ht := sub_nonneg.mpr hl
    rw [mul_neg,sub_neg_eq_add]
    positivity
  have hi := ((((hd'.pow 2).const_mul (a p)).mul hf.differentiableAt.hasDerivAt).const_add p.γ)
  have he : slopeL p l =ᶠ[𝓝 y] fun x => p.γ+a p*z p x^2*normalized p l x := by
    filter_upwards [eventually_ne_nhds hy.2.ne,eventually_lt_nhds hy'.2] with x hx hK
    exact s.normalized_eq l hx hK
  have hpos : 0 < deriv (slopeL p l) y := by
    rw [(hi.congr_of_eventuallyEq he).deriv]
    dsimp
    positivity
  rw [(s.slopeL_d l hy' hy.2.ne).deriv] at hpos
  exact neg_of_mul_pos_right hpos (neg_neg_of_pos (p.Fd_pos hy'.1 (p.A_low s.hp.1 hy.2))).le

theorem lowL (l : ℝ) (hy : y ∈ Ioo (floor p) 1) :
    (1-l)*RS p (δ p-1) y < slopeL p l y-p.γ ∧ curvL p l y < (1-l)*RC p (δ p-1) y := by
  obtain ⟨hp,hq⟩ := s.low_freeze hy
  unfold slopeL curvL
  constructor <;> linarith only [hp,hq]

theorem highL (hy : y ∈ Ioo 1 p.K) : slopeL p 1 y<p.γ := by
  have hz := z_middle p hy
  have hh := mul_neg_of_pos_of_neg (mul_pos s.ap (sq_pos_of_pos (zero_lt_one.trans hz))) (s.high_freeze hy).1
  rw [slopeL,excess_eq p s.hp s.hv.ne' hy.1.ne' hy.2 0,sub_zero,sub_zero,one_mul]
  linarith only [hh]

end Range
end
end FourCycles.DoubleParams.Below
