module

public import FourCycles.DoubleMiddle
public import FourCycles.DoubleFlights

@[expose] public section

/-!
# Residue obstructions for physical nests (§6.2)

Equality of the damping primitives cancels the common affine term.
The conditional inequality of the forces at that height therefore
orders only the smooth term and the two residues.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem F_pos (hk : 1 < p.K) (hq : 0 < p.q) (hQ : p.q < 1) {y : ℝ} (hy : 1 ≤ y) :
    0 < p.F y := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hr : 0 < p.k := sub_pos.mpr hQ
  have hs : p.K / ((1 + p.q) * y ^ 2) < (1 + p.K) / (p.q * y) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have h₁ : p.K * p.q < (1 + p.K) * (1 + p.q) := by nlinarith
    have h₂ : y ≤ y ^ 2 := by nlinarith
    have h₃ := (mul_lt_mul_of_pos_right h₁ hp).trans_le
      (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1 + p.K) * (1 + p.q)))
    nlinarith only [h₃]
  apply mul_pos (p.S_pos hp)
  linarith only [hs, one_div_pos.mpr hr]

theorem S_incr (hq : p.q < 1) {x y : ℝ} (hx : 0 < x) (hxy : x < y) : p.S x < p.S y :=
  Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hq)

/-- The regular high-pair term coming from the lower pole decreases. -/
theorem S_over_decr (hq : 0 < p.q) {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    p.S y / (y - 1) < p.S x / (x - 1) := by
  let f := fun y => p.S y / (y - 1)
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt f
      (-(p.S t * (p.q * (t - 1) + 1)) / (t * (t - 1)^2)) t := by
    have h := zero_lt_one.trans ht
    have hn := (sub_pos.mpr ht).ne'
    refine ((p.S_deriv h).div ((hasDerivAt_id' t).sub_const 1) hn).congr_deriv ?_
    dsimp only [k]
    field_simp
    ring
  have h : StrictAntiOn f (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hd t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    have hp := hx.trans ht.1
    have hs := p.S_pos (zero_lt_one.trans hp)
    rw [(hd t hp).deriv, neg_div, neg_lt_zero]
    positivity
  exact h ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

def smoothLow (y : ℝ) := p.L / p.k + p.V / (p.K - y)
def smoothHigh (y : ℝ) := p.L / p.k * p.S y - p.U * (p.S y / (y - 1))

theorem D_low (hp : p.regular) {y : ℝ} (hy : 0 < y) (h : p.A y ≠ 0) :
    p.D y = -p.γ * p.F y + p.S y * p.smoothLow y - p.S y * p.U / (y - 1) := by
  obtain ⟨h₁,h₂⟩ := p.away h
  rw [p.D_eq hp hy.ne' h₁ h₂, smoothLow, show p.K - y = -(y - p.K) by ring, div_neg]
  ring

theorem D_high (hp : p.regular) {y : ℝ} (hy : 0 < y) (h : p.A y ≠ 0) :
    p.D y = -p.γ * p.F y + p.smoothHigh y - p.S y * p.V / (y - p.K) := by
  obtain ⟨h₁,h₂⟩ := p.away h
  rw [p.D_eq hp hy.ne' h₁ h₂, smoothHigh]
  ring

namespace Graph

variable {p} {m : ℝ} (g : Graph p m)

theorem low_active (hk : 1 < p.K) (hm : m < 1) : ∃ c, g.Low c := by
  rcases g.split hk with h | h | ⟨c,h,_⟩
  · exact ⟨_,h⟩
  · exact (h.floor.not_gt (g.mark.1.trans hm)).elim
  · exact ⟨_,h⟩

theorem high_active (hk : 1 < p.K) (hm : p.K < m) : ∃ c, g.High c := by
  rcases g.split hk with h | h | ⟨c,_,h⟩
  · exact (h.cap.not_gt (hm.trans g.mark.2)).elim
  · exact ⟨_,h⟩
  · exact ⟨_,h⟩

/-- A mark below one requires a negative inactive residue and a
strictly positive corrected coefficient, regardless of cuts. -/
theorem low_obstruction (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1) (hm : m < 1) :
    p.U < 0 ∧ p.V < 0 ∧ 0 < p.L := by
  obtain ⟨c,h⟩ := g.low_active hp.1 hm
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hdi : 0 < p.D i := mul_pos (p.S_pos hip)
    (div_pos_of_neg_of_neg (g.above i ⟨hm.trans hi.1,(hi.2.trans_le h.top).le⟩) hia)
  have hpe : 0 < p.S e * p.U / (e - 1) :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (p.S_pos hep) hu) (sub_neg.mpr he.2)
  have hpi : p.S i * p.U / (i - 1) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (p.S_pos hip) hu) (sub_pos.mpr hi.1)
  have hde := hdi.trans_le hd
  rw [p.D_low hp hep hea.ne', ← hf] at hde
  have hf' := mul_pos (p.γ_pos hq) (p.F_pos hp.1 hq hq' hi.1.le)
  have hpos : 0 < p.smoothLow e := pos_of_mul_pos_right (by linarith only [hde,hpe,hf'])
    (p.S_pos hep).le
  rw [p.D_low hp hip hia.ne, p.D_low hp hep hea.ne', ← hf] at hd
  have hh : p.S i * p.smoothLow i < p.S e * p.smoothLow e := by linarith only [hd,hpi,hpe]
  have hv : p.V < 0 := by
    by_contra! hv
    have h₁ := p.S_incr hq' hep (he.2.trans hi.1)
    have h₂ : p.smoothLow e ≤ p.smoothLow i := by
      exact add_le_add_right (div_le_div_of_nonneg_left hv (sub_pos.mpr (hi.2.trans_le h.cap))
        (sub_le_sub_left (he.2.trans hi.1).le _)) _
    exact hh.not_ge (mul_le_mul h₁.le h₂ hpos.le (p.S_pos hip).le)
  refine ⟨hu,hv,?_⟩
  have hve := div_neg_of_neg_of_pos hv (sub_pos.mpr (he.2.trans hp.1))
  have hL : 0 < p.L / p.k := by unfold smoothLow at hpos; linarith only [hpos,hve]
  exact (div_pos_iff_of_pos_right (sub_pos.mpr hq')).mp hL

/-- For a mark above K the two inactive coefficients cannot
simultaneously be nonnegative. -/
theorem high_obstruction (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1) (hm : p.K < m)
    (hl : 0 ≤ p.L) : p.V < 0 ∧ p.U < 0 := by
  obtain ⟨c,h⟩ := g.high_active hp.1 hm
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hi' := h.floor.trans_lt hi.1
  have hip := zero_lt_one.trans hi'
  have hep := zero_lt_one.trans (hp.1.trans he.1)
  have hia := p.A_middle ⟨hi',hi.2⟩
  have hea := p.A_high hp.1 he.1
  have hpi : 0 < p.S i * p.V / (i - p.K) :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (p.S_pos hip) hv) (sub_neg.mpr hi.2)
  have hpe : p.S e * p.V / (e - p.K) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (p.S_pos hep) hv) (sub_pos.mpr he.1)
  rw [p.D_high hp hip hia.ne, p.D_high hp hep hea.ne', hf] at hd
  have hh : p.smoothHigh e < p.smoothHigh i := by linarith only [hd,hpi,hpe]
  refine ⟨hv,lt_of_not_ge fun hu => ?_⟩
  have hxy := hi.2.trans he.1
  apply hh.not_ge
  exact sub_le_sub (mul_le_mul_of_nonneg_left (p.S_incr hq' hip hxy).le
    (div_nonneg hl (sub_nonneg.mpr hq'.le)))
    (mul_le_mul_of_nonneg_left (p.S_over_decr hq hi' hxy).le hu)

theorem middle_U_pos (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hm : m ∈ Ioo 1 p.K) (hl : p.L ≤ 0) : 0 < p.U := by
  by_contra! hu
  obtain ⟨h,h'⟩ := g.high_only hp hm.1 hu
  have hv := g.V_pos hp.1 hm.2 h.stop.le
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.equal_force hp
  have hi' := h'.trans hi.1
  have hip := zero_lt_one.trans hi'
  have hep := zero_lt_one.trans (hp.1.trans he.1)
  have hia := p.A_middle ⟨hi',hi.2⟩
  have hea := p.A_high hp.1 he.1
  have hpi : p.S i * p.V / (i - p.K) < 0 :=
    div_neg_of_pos_of_neg (mul_pos (p.S_pos hip) hv) (sub_neg.mpr hi.2)
  have hpe : 0 < p.S e * p.V / (e - p.K) :=
    div_pos (mul_pos (p.S_pos hep) hv) (sub_pos.mpr he.1)
  rw [p.D_high hp hip hia.ne, p.D_high hp hep hea.ne', hf] at hd
  have hh : p.smoothHigh i < p.smoothHigh e := by linarith only [hd,hpi,hpe]
  have hxy := hi.2.trans he.1
  apply hh.not_ge
  exact sub_le_sub (mul_le_mul_of_nonpos_left (p.S_incr hq' hip hxy).le
    (div_nonpos_of_nonpos_of_nonneg hl (sub_nonneg.mpr hq'.le)))
    (mul_le_mul_of_nonpos_left (p.S_over_decr hq hi' hxy).le hu)

/-- Secant slopes of R strictly decrease above ordinate one. -/
private theorem R_secant (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hl : p.L ≤ 0) {x y z : ℝ} (hx : 1 ≤ x) (hy : x < y) (hz : y < z) :
    (p.R z - p.R y) / (z - y) < (p.R y - p.R x) / (y - x) := by
  have h₁ := zero_lt_one.trans_le hx
  have h₂ := h₁.trans hy
  have h₃ := h₂.trans hz
  have hC : p.C < 0 := by
    have hγ := p.γ_pos hq
    change (1 - p.q) * p.C + p.γ ≤ 0 at hl
    exact neg_of_mul_neg_right (by linarith only [hl,hγ]) (sub_nonneg.mpr hq'.le)
  have hK := hp.1
  have hP : 0 < 1 + 2 * p.q := by linarith
  have hg : 0 < p.chart.g := div_pos (zero_lt_one.trans hK) hP
  have hh : 3 * p.q * p.chart.g < 1 + p.K := by
    have hh' : p.chart.g * (1 + 2 * p.q) = p.K := div_mul_cancel₀ _ hP.ne'
    nlinarith only [hh',mul_pos (sub_pos.mpr hq') hg]
  have hs (t : ℝ) (ht : 1 ≤ t) : 1 / t ≤ 1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le ht)).mpr (by simpa using ht)
  have hu : 1 / x + 1 / y + 1 / z ≤ 3 := by
    linarith only [hs x hx,hs y (hx.trans hy.le),hs z (hx.trans (hy.trans hz).le)]
  have hv : p.q * p.chart.g * (1 / x + 1 / y + 1 / z) - (1 + p.K) < 0 := by
    linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hq hg).le,hh]
  rw [← sub_neg, show (p.R z - p.R y) / (z - y) - (p.R y - p.R x) / (y - x) =
    (z - x) * (p.C + p.chart.g / (x * y * z) *
      (p.q * p.chart.g * (1 / x + 1 / y + 1 / z) - (1 + p.K))) by
    rw [p.R_eq h₁.ne',p.R_eq h₂.ne',p.R_eq h₃.ne']
    field_simp [(sub_pos.mpr hy).ne',(sub_pos.mpr hz).ne']
    ring]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (hy.trans hz))
    (add_neg hC (mul_neg_of_pos_of_neg (by positivity) hv))

theorem middle_V_pos (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hm : m ∈ Ioo 1 p.K) (hl : p.L ≤ 0) : 0 < p.V := by
  rcases le_or_gt p.K g.h with h | h
  · exact g.V_pos hp.1 hm.2 h
  let x := max g.l 1
  have hx : x < m := max_lt g.mark.1 hm.1
  have h₁ := g.below x ⟨le_max_left _ _,hx⟩
  have h₂ := g.above g.h ⟨g.mark.2,le_rfl⟩
  have hd := R_secant hp hq hq' hl (le_max_right g.l 1) (hx.trans g.mark.2) h
  have h₃ : (p.R g.h - p.R x) / (g.h - x) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr (h₂.trans h₁)) (sub_pos.mpr (hx.trans g.mark.2))
  have h₄ := (div_lt_iff₀ (sub_pos.mpr h)).mp (hd.trans h₃)
  have h₅ : p.R p.K < 0 := by linarith only [h₂,h₄]
  exact div_pos (neg_pos.mpr h₅) (sub_pos.mpr hp.1)

end Graph

theorem low_empty {p : DoubleParams} (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (h : p.L ≤ 0 ∨ 0 ≤ p.V) {a : Plane} (ha : 0 < a.2) (hb : a.2 < 1) :
    p.field.nest a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨g,_⟩ := p.graph_of_nest hp ha hc
  obtain ⟨_,hv,hl⟩ := g.low_obstruction hp hq hq' hb
  exact h.elim (fun h => hl.not_ge h) (fun h => hv.not_ge h)

theorem high_empty {p : DoubleParams} (hp : p.regular) (hq : 0 < p.q) (hq' : p.q < 1)
    (hl : 0 ≤ p.L) (hu : 0 ≤ p.U) {a : Plane} (ha : p.K < a.2) :
    p.field.nest a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨g,_⟩ := p.graph_of_nest hp (zero_lt_one.trans (hp.1.trans ha)) hc
  exact (g.high_obstruction hp hq hq' ha hl).2.not_ge hu

end FourCycles.DoubleParams
