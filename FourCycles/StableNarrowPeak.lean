module

public import FourCycles.StableSmooth
public import FourCycles.StableReverse

@[expose] public section

/-! # Excluding a stationary adverse maximum for small ratios -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 1500000

variable {p : Params} {b c x y n : ℝ}

namespace Range
variable (w : Range p b c)
include w

theorem left_prefix (h : Conditions p) (a : Peak p n x y) (hy : b < y) : x < b := by
  by_contra! hb
  have hg : p.γ < Saddle.slope p x := by
    have h₀ := a.left.1
    have hz : ζ p.A b c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (a.left.2.trans w.ac).le))
        (sub_nonpos.mpr a.left.2.le))
    rw [w.formula h₀ a.left.2.ne]
    linarith only [mul_nonpos_of_nonneg_of_nonpos w.cfpos.le hz,
      mul_neg_of_pos_of_neg (mul_pos h.alpha h.q) (w.negative_pole a.left)]
  rcases lt_or_ge y c with hc|hc
  · have hv := positive_right (h.A.trans a.right) a.right hy hc
    rw [a.eqn,w.formula (h.A.trans a.right) a.right.ne'] at hg
    linarith only [hg,mul_pos w.cfpos hv,mul_pos (mul_pos h.alpha h.q) (w.positive_pole a.right)]
  have hleft : D2 p x < 0 := div_neg_of_pos_of_neg (left_rise h a.left hg.le)
    (Saddle.heightD_left p a.left.1 a.left.2)
  exact (w.tail_rise hc h.alpha.le).not_ge ((a.curvature.trans (mul_neg_of_pos_of_neg a.nu.1 hleft).le))

/-- It suffices to compare the regular rates at a pair lying below the
upper deficit root. The estimate for the pole also covers the whole tail. -/
theorem exclude (ha : 0 ≤ p.α) (a : Peak p n x y) (hl : x < b) (hr : b < y)
    (hu : y < c → ζ p.A b c y ≤ ζ p.A b c x →
      max b (ξ c) < y ∧ n*(Third.L p x*J p.A b c x) < -(Third.R p y*J p.A b c y)) : False := by
  let u := ζ p.A b c x
  let v := ζ p.A b c y
  let C := cf p
  let D := n*(Third.L p x*J p.A b c x)
  let E := -(Third.R p y*J p.A b c y)
  let F := n*(Third.L p x*JP (index p) p.A x)
  let G := -(Third.R p y*JP (index p) p.A y)
  let H := p.α*p.q*(-π (index p) p.A x)
  let K := p.α*p.q*π (index p) p.A y
  have hy := w.H.1.trans a.right
  have hx := a.left.1
  have h₁ : 0 < u := positive_left a.left hl (hl.trans w.bc)
  have hC : 0 < C := w.cfpos
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg ha w.q.le) (neg_nonneg.mpr (w.negative_pole a.left).le)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg ha w.q.le) (w.positive_pole a.right).le
  have eq : C*(u-v) = H+K := by
    have he := a.eqn
    rw [w.formula hx a.left.2.ne,w.formula hy a.right.ne'] at he
    unfold C u v H K;linarith only [he]
  have hle : v ≤ u := sub_nonneg.mp (nonneg_of_mul_nonneg_right (eq.symm ▸ add_nonneg hH hK) hC)
  have hj := w.left_jump a.left hl
  have hF₀ : 0 < F := mul_pos a.nu.1
    (mul_pos (Third.L_pos p a.left) ((le_max_left _ _).trans_lt hj))
  have hF : D < F := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hj) (Third.L_pos p a.left)) a.nu.1
  have hG : Third.R p y*Third.X p.A y < G := by
    have hv := mul_lt_mul_of_pos_left (w.right_jump a.right) (Third.R_pos p w.H.1 a.right)
    unfold G;linarith only [hv]
  have hleft : n*D2 p x = C*u*D-H*F := by
    rw [w.second hx a.left.2.ne,dz_eq hx a.left.2.ne hl.ne (hl.trans w.bc).ne,
      dp,rate_left p hx]
    unfold C u D H F;ring
  have hright : D2 p y = -C*dz p b c y+K*G := by
    rw [w.second hy a.right.ne',dp,rate_right p hy]
    unfold C K G;ring
  have hh : D2 p y ≤ n*D2 p x := a.curvature
  rw [hleft,hright] at hh
  rcases lt_or_ge y c with hc|hc
  · have h₂ : 0 < v := positive_right hy a.right hr hc
    obtain ⟨hr',hE⟩ := hu hc hle
    change D < E at hE
    have hG' : D < G := (w.pole_rate a.left hl a.right hr'.le hc.le a.nu a.height).trans hG
    have hv : -C*dz p b c y = C*v*E := by
      rw [dz_eq hy a.right.ne' hr.ne' hc.ne,rate_right p hy]
      unfold E v;ring
    rw [hv] at hh
    linarith only [hh,congrArg (fun t => t*D) eq,mul_lt_mul_of_pos_left hE (mul_pos hC h₂),
      mul_le_mul_of_nonneg_left hF.le hH,mul_le_mul_of_nonneg_left hG'.le hK]
  have h₂ : v ≤ 0 := past hy a.right hr hc
  have hgap : 0 < u-v := sub_pos.mpr (h₂.trans_lt h₁)
  let d := D*u/(u-v)
  have hF' : d ≤ F := (div_le_iff₀ hgap).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hF.le h₁.le,mul_nonpos_of_nonneg_of_nonpos hF₀.le h₂])
  have hG' : d < G := ((div_lt_iff₀ hgap).mpr (w.tail_rate a.left hl a.right hc a.nu a.height)).trans hG
  have he : C*u*D = (H+K)*d := by rw [←eq];unfold d;field_simp
  linarith only [he,hh,mul_neg_of_pos_of_neg hC (w.tail_fall hc),
    mul_le_mul_of_nonneg_left hF' hH,mul_le_mul_of_nonneg_left hG'.le hK]

theorem no_peak (h : Conditions p) (hs : b ≤ p.A) (a : Peak p n x y) : False := by
  have hr := hs.trans_lt a.right
  have hl := w.left_prefix h a hr
  exact w.exclude h.alpha.le a hl hr
    (fun hc hv => w.reversed hs a.nu.1 ⟨a.left.1,hl⟩ ⟨a.right,hc⟩ a.height hv)

end Range

end
end FourCycles.One.Stable.Power
