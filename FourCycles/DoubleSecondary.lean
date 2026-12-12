module

public import FourCycles.DoubleSides
public import FourCycles.DoubleDuration

@[expose] public section

/-!
# The secondary damping pair at the other indices (§7.3)

After canceling the common affine term, the sign of the residue
bracket controls the slope on the exterior. At a force contact at
equal height the bracket has the same sign on the interior. This
allows the duration test also when the middle segment ends at a cut.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def H (y : ℝ) := p.L / p.k - p.U / (y - 1) - p.V / (y - p.K)
def G (y : ℝ) := p.q * (1 + p.q) * y^2 + p.k * (1 + p.q) * (1 + p.K) * y - p.q * p.k * p.K

theorem H_eq (hp : p.regular) {y : ℝ} (hy : 0 < y) (ha : p.A y ≠ 0) :
    p.S y * p.H y = p.D y + p.γ * p.F y := by
  rw [p.D_eq hp hy.ne' (p.away ha).1 (p.away ha).2, H]
  ring

theorem B_eq (hp : p.regular) {y : ℝ} (ha : p.A y ≠ 0) :
    p.B y = p.k * p.H y + y * (p.U/(y-1)^2 + p.V/(y-p.K)^2) := by
  obtain ⟨h₁,h₂⟩ := p.away ha
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  unfold B H b
  field_simp
  unfold k
  ring

theorem G_eq (hp : p.regular) {y : ℝ} (hy : 0 < y) :
    p.γ * p.F y = p.S y * p.G y / ((1 + 2*p.q)^2 * y^2 * p.k) := by
  have hq := hp.2.1
  have hk : p.k ≠ 0 := sub_ne_zero.mpr hp.2.2.1.symm
  have hy' : 1 + p.q ≠ 0 := by intro h; apply hp.2.2.2.1; linarith
  have hP := hp.2.2.2.2
  unfold G γ F
  field_simp

theorem G_low (hp : p.regular) (hq : p.q < 0) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    0 < p.γ * p.F y := by
  have hK := hp.1
  have hk : 0 < p.k := by unfold k; linarith
  have hP := hp.2.2.2.2
  have hG : 0 < p.G y := by
    rcases le_or_gt 0 (1 + p.q) with h | h
    · have h' : 0 < p.q * y + p.k * (1 + p.K) := by
        unfold k
        nlinarith only [mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr hy'),
          mul_pos hk (zero_lt_one.trans hK), hq,hK]
      rw [show p.G y = (1+p.q)*y*(p.q*y+p.k*(1+p.K)) + (-p.q)*p.k*p.K by unfold G; ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg h hy.le) h'.le)
        (mul_pos (mul_pos (neg_pos.mpr hq) hk) (zero_lt_one.trans hK))
    · have h' : 0 < p.q * (y+1) + p.k * (1+p.K) := by
        unfold k
        nlinarith only [mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr hy'),
          mul_nonneg (neg_nonneg.mpr hq.le) (sub_nonneg.mpr hK.le),hK]
      rw [show p.G y = 2 + p.k*(p.K-1) + (y-1)*(1+p.q)*(p.q*(y+1)+p.k*(1+p.K)) by
        unfold G k; ring]
      have h₂ := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy') h.le) h'.le
      positivity
  rw [p.G_eq hp hy]
  exact div_pos (mul_pos (p.S_pos hy) hG) (by positivity)

theorem G_high (hp : p.regular) (hq : 1 < p.q) {y : ℝ} (hy : p.K ≤ y) :
    p.γ * p.F y < 0 := by
  have hK := hp.1
  have hy' := zero_lt_one.trans_le (hK.le.trans hy)
  have hk : p.k < 0 := sub_neg.mpr hq
  have hG : 0 < p.G y := by
    have h' : 0 < p.q * (y+p.K) + p.k * (1+p.K) := by
      unfold k
      nlinarith only [mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr (hK.le.trans hy)),hK]
    rw [show p.G y = p.K*((1+p.q)*(p.K-1)+2) +
      (y-p.K)*(1+p.q)*(p.q*(y+p.K)+p.k*(1+p.K)) by unfold G k; ring]
    positivity
  rw [p.G_eq hp hy']
  exact div_neg_of_pos_of_neg (mul_pos (p.S_pos hy') hG) (mul_neg_of_pos_of_neg (by positivity) hk)

/-- A positive sum at first powers remains positive at second
powers if the nearer residue is positive. -/
private theorem weighted_sq {a b s t : ℝ} (ha : 0 < a) (hb : a < b) (hs : 0 ≤ s)
    (h : 0 < s/a + t/b) : 0 < s/a^2 + t/b^2 := by
  have hb' := ha.trans hb
  have hr := div_pos h hb'
  have he : s/a^2 + t/b^2 = (s/a+t/b)/b + s*(b-a)/(a^2*b) := by field_simp; ring
  rw [he]
  positivity

theorem H_low {y : ℝ} : p.H y = p.L / p.k + p.U/(1-y) + p.V/(p.K-y) := by
  rw [H,show 1-y = -(y-1) by ring, show p.K-y = -(y-p.K) by ring,div_neg,div_neg]
  ring

theorem low_H_pos (hp : p.regular) (hq : p.q < 0) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hd : 0 < p.D y) : 0 < p.H y := by
  refine pos_of_mul_pos_right ?_ (p.S_pos hy.1).le
  rw [p.H_eq hp hy.1 (p.A_low hp.1 hy.2).ne']
  exact add_pos hd (p.G_low hp hq hy.1 hy.2.le)

theorem high_H_neg (hp : p.regular) (hq : 1 < p.q) {y : ℝ} (hy : p.K < y)
    (hd : p.D y < 0) : p.H y < 0 := by
  have hy' := zero_lt_one.trans (hp.1.trans hy)
  refine neg_of_mul_neg_right ?_ (p.S_pos hy').le
  rw [p.H_eq hp hy' (p.A_high hp.1 hy).ne']
  exact add_neg hd (p.G_high hp hq hy.le)

theorem low_B_pos (hp : p.regular) (hq : p.q < 0) (hl : p.L ≤ 0) (hu : 0 < p.U)
    {y : ℝ} (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) (hh : 0 < p.H y) : 0 < p.B y := by
  have hk : 0 < p.k := sub_pos.mpr (hq.trans zero_lt_one)
  have hA : p.A y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hn) (sub_neg.mpr hy.2).ne
  have h₁ : 0 < p.U / (1-y) + p.V / (p.K-y) := by
    rw [p.H_low] at hh
    linarith only [hh,div_nonpos_of_nonpos_of_nonneg hl hk.le]
  have h₂ : 0 < p.U/(y-1)^2 + p.V/(y-p.K)^2 := by
    rcases lt_or_gt_of_ne hn with h | h
    · rw [show (y-1)^2 = (1-y)^2 by ring, show (y-p.K)^2 = (p.K-y)^2 by ring]
      exact weighted_sq (sub_pos.mpr h) (by linarith [hp.1]) hu.le h₁
    · have h' := div_neg_of_pos_of_neg hu (sub_neg.mpr h)
      have hv : 0 < p.V := (div_pos_iff_of_pos_right (sub_pos.mpr hy.2)).mp
        (by linarith only [h',h₁])
      have hn' := sub_ne_zero.mpr hn
      positivity
  rw [p.B_eq hp hA]
  exact add_pos (mul_pos hk hh) (mul_pos hy.1 h₂)

theorem high_B_pos (hp : p.regular) (hq : 1 < p.q) (hl : p.L ≤ 0) (hv : 0 < p.V)
    {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) (hh : p.H y < 0) : 0 < p.B y := by
  have hk : p.k < 0 := sub_neg.mpr hq
  have hA : p.A y ≠ 0 := mul_ne_zero (sub_pos.mpr hy).ne' (sub_ne_zero.mpr hn)
  have h₁ : 0 < p.V / (y-p.K) + p.U / (y-1) := by
    unfold H at hh
    linarith only [hh,div_nonneg_of_nonpos hl hk.le]
  have h₂ : 0 < p.U/(y-1)^2 + p.V/(y-p.K)^2 := by
    rcases lt_or_gt_of_ne hn with h | h
    · have h' := div_neg_of_pos_of_neg hv (sub_neg.mpr h)
      have hu : 0 < p.U := (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp
        (by linarith only [h',h₁])
      have hn' := sub_ne_zero.mpr hn
      positivity
    · rw [add_comm]
      exact weighted_sq (sub_pos.mpr h) (by linarith [hp.1]) hv.le h₁
  rw [p.B_eq hp hA]
  exact add_pos (mul_pos_of_neg_of_neg hk hh) (mul_pos (zero_lt_one.trans hy) h₂)

theorem low_secondary_slope (hp : p.regular) (hq : p.q < 0) (hl : p.L ≤ 0) (hu : 0 < p.U)
    {y : ℝ} (hy : y ∈ Ioo 0 1) (hd : 0 < p.D y) : p.slope y < p.γ :=
  p.slope_lt hy.1 (mul_pos (p.A_low hp.1 hy.2) (p.low_B_pos hp hq hl hu
    ⟨hy.1,hy.2.trans hp.1⟩ hy.2.ne (p.low_H_pos hp hq hy hd)))

theorem high_secondary_slope (hp : p.regular) (hq : 1 < p.q) (hl : p.L ≤ 0) (hv : 0 < p.V)
    {y : ℝ} (hy : p.K < y) (hd : p.D y < 0) : p.slope y < p.γ :=
  p.slope_lt (zero_lt_one.trans (hp.1.trans hy)) (mul_pos (p.A_high hp.1 hy)
    (p.high_B_pos hp hq hl hv (hp.1.trans hy) hy.ne' (p.high_H_neg hp hq hy hd)))

variable {p} {m c : ℝ} {g : Graph p m}

theorem Graph.Low.secondary (h : g.Low c) (hp : p.regular) (hq : p.q < 0)
    (hl : p.L ≤ 0) (hm : 1 < m) : g.τ c < g.τ g.l := by
  have hu := g.U_pos hp.1 h.start.le hm
  have hD (z : ℝ) (hz : z ∈ Ioo g.l 1) : 0 < p.D z :=
    mul_pos (p.S_pos (g.lp.trans hz.1)) (div_pos (g.below z ⟨hz.1.le,hz.2.trans hm⟩)
      (p.A_low hp.1 hz.2))
  have hs (z : ℝ) (hz : z ∈ Ioo g.l 1) :=
    p.low_secondary_slope hp hq hl hu ⟨g.lp.trans hz.1,hz.2⟩ (hD z hz)
  refine h.attracts_of_contacts hp (fun z hz => (hs z hz).trans (p.gamma_lt hp)) ?_
  intro z hz u hi hf hd
  have ha := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hy := zero_lt_one.trans hi.1
  have hb : 0 < p.H u := by
    refine pos_of_mul_pos_right ?_ (p.S_pos hy).le
    rw [p.H_eq hp hy ha.ne,← hf,← hd]
    exact add_pos (hD z hz) (p.G_low hp hq (g.lp.trans hz.1) hz.2.le)
  exact (hs z hz).trans (p.slope_gt hy (mul_neg_of_neg_of_pos ha
    (p.low_B_pos hp hq hl hu ⟨hy,hi.2.trans_le h.cap⟩ hi.1.ne' hb)))

theorem Graph.High.secondary (h : g.High c) (hp : p.regular) (hq : 1 < p.q)
    (hl : p.L ≤ 0) (hm : m < p.K) : g.τ g.h < g.τ c := by
  have hv := g.V_pos hp.1 hm h.stop.le
  have hD (z : ℝ) (hz : z ∈ Ioo p.K g.h) : p.D z < 0 :=
    mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans (hp.1.trans hz.1)))
      (div_neg_of_neg_of_pos (g.above z ⟨hm.trans hz.1,hz.2.le⟩) (p.A_high hp.1 hz.1))
  have hs (z : ℝ) (hz : z ∈ Ioo p.K g.h) := p.high_secondary_slope hp hq hl hv hz.1 (hD z hz)
  refine h.attracts_of_contacts hp (fun z hz => (hs z hz).trans (p.gamma_lt hp)) ?_
  intro z hz u hi hf hd
  have h' := h.floor.trans_lt hi.1
  have ha := p.A_middle ⟨h',hi.2⟩
  have hy := zero_lt_one.trans h'
  have hb : p.H u < 0 := by
    refine neg_of_mul_neg_right ?_ (p.S_pos hy).le
    rw [p.H_eq hp hy ha.ne,← hf,← hd]
    exact add_neg (hD z hz) (p.G_high hp hq hz.1.le)
  exact (hs z hz).trans (p.slope_gt hy (mul_neg_of_neg_of_pos ha
    (p.high_B_pos hp hq hl hv h' hi.2.ne hb)))

theorem Graph.low_secondary_obstruction (g : Graph p m) (hp : p.regular)
    (hq : p.q < 0) (hm : m < 1) : p.V < 0 ∧ 0 < p.L := by
  obtain ⟨c,h⟩ := g.low_active hp.1 hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  have hk : 0 < p.k := sub_pos.mpr (hq.trans zero_lt_one)
  have hdi : 0 < p.D i := mul_pos (p.S_pos hip)
    (div_pos_of_neg_of_neg (g.above i ⟨hm.trans hi.1,(hi.2.trans_le h.top).le⟩) hia)
  have hp' := p.low_H_pos hp hq ⟨hep,he.2⟩ (hdi.trans_le hd)
  have hh : p.S i * p.H i ≤ p.S e * p.H e := by
    rw [p.H_eq hp hip hia.ne, p.H_eq hp hep hea.ne', hf]
    linarith only [hd]
  have hUe := div_neg_of_neg_of_pos hu (sub_pos.mpr he.2)
  have hv : p.V < 0 := by
    by_contra! hv
    have h₁ := p.S_incr (hq.trans zero_lt_one) hep (he.2.trans hi.1)
    have h₂ : p.H e < p.H i := by
      rw [p.H_low,p.H_low]
      have hUi := div_pos_of_neg_of_neg hu (sub_neg.mpr hi.1)
      have hV := div_le_div_of_nonneg_left hv (sub_pos.mpr (hi.2.trans_le h.cap))
        (sub_le_sub_left (he.2.trans hi.1).le p.K)
      linarith only [hUe,hUi,hV]
    exact hh.not_gt ((mul_lt_mul_of_pos_right h₁ hp').trans (mul_lt_mul_of_pos_left h₂ (p.S_pos hip)))
  rw [p.H_low] at hp'
  have hVe := div_neg_of_neg_of_pos hv (sub_pos.mpr (he.2.trans hp.1))
  exact ⟨hv,(div_pos_iff_of_pos_right hk).mp (by linarith only [hp',hUe,hVe])⟩

theorem Graph.high_secondary_obstruction (g : Graph p m) (hp : p.regular)
    (hq : 1 < p.q) (hm : p.K < m) : p.U < 0 ∧ 0 < p.L := by
  obtain ⟨c,h⟩ := g.high_active hp.1 hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hi' := h.floor.trans_lt hi.1
  have hip := zero_lt_one.trans hi'
  have hep := zero_lt_one.trans (hp.1.trans he.1)
  have hia := p.A_middle ⟨hi',hi.2⟩
  have hea := p.A_high hp.1 he.1
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  have hk : p.k < 0 := sub_neg.mpr hq
  have hdi : p.D i < 0 := mul_neg_of_pos_of_neg (p.S_pos hip)
    (div_neg_of_pos_of_neg (g.below i ⟨(h.bot.trans_lt hi.1).le, hi.2.trans hm⟩) hia)
  have hp' := p.high_H_neg hp hq he.1 (hd.trans_lt hdi)
  have hh : p.S e * p.H e ≤ p.S i * p.H i := by
    rw [p.H_eq hp hip hia.ne, p.H_eq hp hep hea.ne', hf]
    linarith only [hd]
  have hVe := div_neg_of_neg_of_pos hv (sub_pos.mpr he.1)
  have hu : p.U < 0 := by
    by_contra! hu
    have h₁ : p.S e < p.S i := Real.rpow_lt_rpow_of_neg hip (hi.2.trans he.1) hk
    have h₂ : p.H i < p.H e := by
      unfold H
      have hVi := div_pos_of_neg_of_neg hv (sub_neg.mpr hi.2)
      have hU := div_le_div_of_nonneg_left hu (sub_pos.mpr hi')
        (sub_le_sub_right (hi.2.trans he.1).le 1)
      linarith only [hVe,hVi,hU]
    exact hh.not_gt ((mul_lt_mul_of_pos_left h₂ (p.S_pos hip)).trans (mul_lt_mul_of_neg_right h₁ hp'))
  unfold H at hp'
  have hUe := div_neg_of_neg_of_pos hu (sub_pos.mpr (hp.1.trans he.1))
  refine ⟨hu,lt_of_not_ge (fun hL => ?_)⟩
  linarith only [hp',hUe,hVe,div_nonneg_of_nonpos hL hk.le]

theorem low_secondary_empty (hp : p.regular) (hq : p.q < 0) (h : p.L ≤ 0 ∨ 0 ≤ p.V)
    {a : Plane} (ha : 0 < a.2) (hb : a.2 < 1) : p.field.nest a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨g,_⟩ := p.graph_of_nest hp ha hc
  obtain ⟨hv,hl⟩ := g.low_secondary_obstruction hp hq hb
  exact h.elim (fun h => hl.not_ge h) (fun h => hv.not_ge h)

theorem high_secondary_empty (hp : p.regular) (hq : 1 < p.q) (h : p.L ≤ 0 ∨ 0 ≤ p.U)
    {a : Plane} (ha : p.K < a.2) : p.field.nest a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨g,_⟩ := p.graph_of_nest hp (zero_lt_one.trans (hp.1.trans ha)) hc
  obtain ⟨hu,hl⟩ := g.high_secondary_obstruction hp hq ha
  exact h.elim (fun h => hl.not_ge h) (fun h => hu.not_ge h)

theorem negative_secondary_unique (hp : p.regular) (hq : p.q < 0) (hl : p.L ≤ 0)
    (hv : p.V ≤ 0) {a : Plane} (hm : a.2 ∈ Ioo 1 p.K) : (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans hm.1) (-1)
  intro g _
  rw [neg_one_mul,neg_pos]
  exact sub_neg.mpr ((g.low_only hp hm.2 hv).1.secondary hp hq hl hm.1)

theorem large_secondary_unique (hp : p.regular) (hq : 1 < p.q) (hl : p.L ≤ 0)
    (hu : p.U ≤ 0) {a : Plane} (hm : a.2 ∈ Ioo 1 p.K) : (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp (zero_lt_one.trans hm.1) (-1)
  intro g _
  rw [neg_one_mul,neg_pos]
  exact sub_neg.mpr ((g.high_only hp hm.1 hu).1.secondary hp hq hl hm.2)

end FourCycles.DoubleParams
