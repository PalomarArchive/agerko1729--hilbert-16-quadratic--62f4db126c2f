module

public import FourCycles.DoubleDuration
public import FourCycles.DoubleMiddle
public import FourCycles.ObliqueSlope

@[expose] public section

/-!
# Reference slopes and neutral upper contacts (§§10.2 and 12.3)

Below the unit root the residual bracket is positive. At an
equal-height contact it therefore is positive on both sides.
The restoring signs also give a direct proof that the lower
exterior slope is negative.
-/

noncomputable section
open Set
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def bracket (y : ℝ) := p.L/p.k-p.U/(y-1)-p.V/(y-p.K)

theorem B_bracket (hp : p.regular) {y : ℝ} (hy : p.A y ≠ 0) :
    p.B y = p.k*p.bracket y+(p.U/(y-1)^2+p.V/(y-p.K)^2)*y := by
  obtain ⟨h₁,h₂⟩ := p.away hy
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  unfold B b bracket
  field_simp
  unfold k
  ring

theorem reference_slope (hp : p.regular) (hq : p.q < 0) (hU : 0 ≤ p.U) (hV : 0 ≤ p.V)
    {y : ℝ} (hy : 0 < y) (hy' : y < 1) (hR : 0 ≤ p.R y) : p.slope y < 0 := by
  have hA := p.A_low hp.1 hy'
  have hk : 0 < p.k := by unfold k; linarith
  have hn : 0 ≤ p.N y := div_nonneg hR hA.le
  have h₁ : 0 < 1+p.K-2*y := by linarith [hp.1]
  have h₂ : 0 < p.k*(1+p.K)*y+2*p.q*y^2 := by
    unfold k
    linarith only [mul_neg_of_neg_of_pos hq (mul_pos hy h₁),
      mul_pos hy (show 0 < 1+p.K by linarith [hp.1])]
  have hbal := p.slope_corrected hp hy.ne' hA.ne'
  have hd := sq_pos_of_ne_zero hp.2.2.2.2
  have hh : 0 ≤ (p.U/(y-1)^2+p.V/(y-p.K)^2)*y^3 := by positivity
  have hh' : 0 ≤ p.k*y^2*p.N y := by positivity
  have hh'' : 2*p.q/(1+2*p.q)^2 < 0 := div_neg_of_neg_of_pos (by linarith) hd
  apply neg_of_mul_neg_right _ hA.le
  linarith only [hbal,hh,hh',div_neg_of_neg_of_pos (neg_neg_of_pos h₂) hd,
    mul_neg_of_pos_of_neg hA hh'']

variable {p} {m c : ℝ} {g : p.Graph m}

theorem Graph.Low.attracts_reference (h : g.Low c) (hp : p.regular) (hq : p.q < 1)
    (hL : 0 < p.L) (hU : 0 < p.U) (hV : 0 < p.V) : g.τ c < g.τ g.l := by
  have hk : 0 < p.k := sub_pos.mpr hq
  have hbr (y : ℝ) (hy : y < 1) : 0 < p.bracket y := by
    unfold bracket
    linarith only [div_pos hL hk,div_neg_of_pos_of_neg hU (sub_neg.mpr hy),
      div_neg_of_pos_of_neg hV (sub_neg.mpr (hy.trans hp.1))]
  have hb (y : ℝ) (hy : 0 < y) (hA : p.A y ≠ 0) (hbr : 0 < p.bracket y) : 0 < p.B y := by
    rw [p.B_bracket hp hA]
    positivity
  have hlow (z : ℝ) (hz : z ∈ Ioo g.l 1) : p.slope z < p.γ := by
    have hA := p.A_low hp.1 hz.2
    exact p.slope_lt (g.lp.trans hz.1) (mul_pos hA (hb z (g.lp.trans hz.1) hA.ne' (hbr z hz.2)))
  refine h.attracts_of_contacts hp (fun z hz => (hlow z hz).trans (p.gamma_lt hp)) ?_
  intro z hz u hu hf he
  have hu' := hu.2.trans_le h.cap
  have hA := p.A_middle ⟨hu.1,hu'⟩
  have hz' := g.lp.trans hz.1
  have hup := zero_lt_one.trans hu.1
  rw [p.D_eq hp hz'.ne' hz.2.ne (hz.2.trans hp.1).ne,
    p.D_eq hp hup.ne' hu.1.ne' hu'.ne,hf] at he
  have hbd : p.S z*p.bracket z = p.S u*p.bracket u := add_left_cancel he
  have hbp := pos_of_mul_pos_right (hbd ▸ mul_pos (p.S_pos hz') (hbr z hz.2)) (p.S_pos hup).le
  exact (hlow z hz).trans (p.slope_gt hup (mul_neg_of_neg_of_pos hA (hb u hup hA.ne hbp)))

/-- A neutral upper contact is witnessed at two visited interior points. -/
structure UpperContact (p : DoubleParams) (ε : ℝ) where
  l : ℝ
  n : ℝ
  low : 1 < l
  inner : l < p.K
  outer : p.K < n
  height : p.F l = p.F n
  force : p.D l = p.D n
  slope : ε*p.slope l ≤ ε*p.slope n

theorem Graph.contact_of_nonneg (g : p.Graph m) (hp : p.regular) (hq : p.q < 1)
    (hL : 0 < p.L) (hU : 0 < p.U) (hV : 0 < p.V) (he : 0 ≤ g.exponent)
    (hb : ∀ y ∈ Ioo p.K g.h, p.slope y < 1/4) :
    ∃ w : p.UpperContact 1, g.l < w.l ∧ w.n < g.h := by
  by_contra! hn
  apply he.not_gt
  refine g.exponent_neg hp.1 (fun c h => h.attracts_reference hp hq hL hU hV) ?_
  intro c h
  refine h.attracts_of_contacts hp hb ?_
  intro z hz u hu hf hd
  by_contra! hs
  let w : p.UpperContact 1 := ⟨u,z,h.floor.trans_lt hu.1,hu.2,hz.1,hf.symm,hd.symm,
    by simpa only [one_mul] using hs⟩
  exact hz.2.not_ge (hn w (h.bot.trans_lt hu.1))

theorem Graph.contact_of_nonpos (g : p.Graph m) (hp : p.regular) (hm : 1 < m)
    (hU : p.U ≤ 0) (he : g.exponent ≤ 0)
    (hb : ∀ y ∈ Ioo 1 p.K, p.slope y < 1/4) :
    ∃ w : p.UpperContact (-1), g.l < w.l ∧ w.n < g.h := by
  obtain ⟨h,hl⟩ := g.high_only hp hm hU
  by_contra! hn
  apply he.not_gt
  apply sub_pos.mpr
  refine h.repels_of_contacts hp (fun z hz => hb z ⟨hl.trans hz.1,hz.2⟩) ?_
  intro u hu z hz hf hd
  by_contra! hs
  let w : p.UpperContact (-1) := ⟨u,z,hl.trans hu.1,hu.2,hz.1,hf,hd,by linarith⟩
  exact hz.2.not_ge (hn w hu.1)

end FourCycles.DoubleParams
