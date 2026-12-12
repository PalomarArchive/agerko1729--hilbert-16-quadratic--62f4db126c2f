module

public import FourCycles.PrimaryContinuation
public import FourCycles.SignedVariation

@[expose] public section

/-!
# Positive index and negative corrected coefficient (§6)

The secondary slope bound follows by using the restoring sign
at the larger of the tested ordinate and K/(1+K). The latter
row controls the entire remaining lower interval. The primary
count uses the same clockwise quadratic rotation as §7.3.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

private theorem F_fraction (hk : 1 < p.K) (hq : 0 < p.q) (hQ : p.q < 1) {y : ℝ}
    (hy : p.K/(1+p.K) ≤ y) : 0 < p.F y := by
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hr : 0 < p.k := sub_pos.mpr hQ
  have h₁ : p.K*p.q < (1+p.q)*((1+p.K)*y) := by
    have hh := (div_le_iff₀ (by positivity : 0 < 1+p.K)).mp hy
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+p.q),hk]
  have h₂ : p.K/((1+p.q)*y^2) < (1+p.K)/(p.q*y) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_lt_mul_of_pos_right h₁ hy']
  exact mul_pos (p.S_pos hy') (by linarith only [h₂,one_div_pos.mpr hr])

private theorem secondary_weighted (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    (hl : p.L ≤ 0) (hu : 0 < p.U) {y : ℝ} (hy : y ∈ Ioo 0 1)
    (hd : ∀ z ∈ Ico y 1, 0 < p.D z) : 0 < p.U/(y-1)^2 + p.V/(y-p.K)^2 := by
  have hk := hp.1
  let s := p.K/(1+p.K)
  let z := max y s
  have hs : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hz : z ∈ Ico y 1 := ⟨le_max_left _ _,max_lt hy.2 hs⟩
  have hz' := hy.1.trans_le hz.1
  have hb : 0 < p.H z := by
    apply pos_of_mul_pos_right _ (p.S_pos hz').le
    rw [p.H_eq hp hz' (p.A_low hk hz.2).ne']
    exact add_pos (hd z hz) (mul_pos (p.γ_pos hq) (p.F_fraction hk hq hQ (le_max_right _ _)))
  have hV : -p.V < p.U*((p.K-z)/(1-z)) := by
    rw [p.H_low] at hb
    have ha := div_nonpos_of_nonpos_of_nonneg hl (sub_pos.mpr hQ).le
    change p.L/p.k ≤ 0 at ha
    have h₁ : -p.V/(p.K-z) < p.U/(1-z) := by rw [neg_div]; linarith
    have he := (div_lt_iff₀ (sub_pos.mpr (hz.2.trans hk))).mp h₁
    convert! he using 1
    ring
  have hr : p.K < (p.K-y)/(1-y) := by
    apply (lt_div_iff₀ (sub_pos.mpr hy.2)).mpr
    linarith only [mul_pos (sub_pos.mpr hk) hy.1]
  have h₁ : (p.K-z)/(1-z) ≤ ((p.K-y)/(1-y))^2 := by
    rcases max_choice y s with h | h
    · change z = y at h
      rw [h]
      nlinarith only [hk.trans hr]
    change z = s at h
    have he : (p.K-s)/(1-s) = p.K^2 := by
      unfold s
      field_simp
      ring
    rw [h,he]
    exact pow_le_pow_left₀ (zero_lt_one.trans hk).le hr.le 2
  have h₂ := hV.trans_le (mul_le_mul_of_nonneg_left h₁ hu.le)
  rw [div_pow,←mul_div_assoc,lt_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hy.2))] at h₂
  have h₃ := (div_lt_div_iff₀ (sq_pos_of_neg (sub_neg.mpr (hy.2.trans hk)))
    (sq_pos_of_neg (sub_neg.mpr hy.2))).mpr
    (show -p.V*(y-1)^2 < p.U*(y-p.K)^2 by linarith only [h₂])
  rw [neg_div] at h₃
  linarith only [h₃]

variable {p} {m : Plane} {r : ℝ} {hp : p.regular}

theorem RayData.positive_secondary (d : p.RayData hp m r) (hm : p.field.eval m = 0)
    (hK : p.K < m.2) (hq : 0 < p.q) (hQ : p.q < 1) (hL : p.L ≤ 0) (hu : 0 < p.U) :
    ∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4 := by
  have hd (y : ℝ) (hy : y ∈ Ico d.v.rows.l 1) : 0 < p.D y :=
    mul_pos (p.S_pos (d.v.rows.low.trans_le hy.1))
      (div_pos (d.restoring hm hK y ⟨hy.1,hy.2.trans (hp.1.trans hK)⟩) (p.A_low hp.1 hy.2))
  intro y hy
  have hy' := d.v.rows.low.trans_le hy.1
  have hA := p.A_low hp.1 hy.2
  have hb := p.secondary_weighted hp hq hQ hL hu ⟨hy',hy.2⟩
    (fun z hz => hd z ⟨hy.1.trans hz.1,hz.2⟩)
  have h := p.low_slope hp hq hQ hy' hA.ne' (hd y hy) hb.le
  have hh : 2*p.q/(1+2*p.q)^2 ≤ 1/4 := by
    apply (div_le_iff₀ (sq_pos_of_ne_zero hp.2.2.2.2)).mpr
    nlinarith only [sq_nonneg (1-2*p.q)]
  exact (sub_neg.mp (neg_of_mul_neg_right h hA.le)).trans_le hh

theorem Graph.positive_weak (g : Graph p p.K) (hp : p.regular)
    (hq : 0 < p.q) (hQ : p.q < 1) (hl : p.L < 0) : g.exponent < 0 := by
  have hv : p.V = 0 := by rw [V,g.R_mark,neg_zero,zero_div]
  have hH : 0 < p.γ-p.L := sub_pos.mpr (hl.trans (p.γ_pos hq))
  rcases lt_or_ge 0 p.U with hu | hu
  · exact g.exponent_neg hp.1 (fun _ h => h.attracts_pos hp hq hQ hp.1 hv.ge)
      (fun _ h => h.weak_attracts hp (by linarith) hQ hu hl.le hH)
  obtain ⟨h,h'⟩ := g.high_only hp hp.1 hu
  obtain ⟨u,hu',z,hz,hf,hd⟩ := h.equal_force hp
  have h₁ : 1 < u := h'.trans hu'.1
  have h₂ : u < z := hu'.2.trans hz.1
  have hp' := zero_lt_one.trans h₁
  have huA := p.A_middle ⟨h₁,hu'.2⟩
  have hzA := p.A_high hp.1 hz.1
  rw [p.D_high hp hp' huA.ne,p.D_high hp (hp'.trans h₂) hzA.ne',hv,hf] at hd
  have hneg := div_neg_of_neg_of_pos hl (show 0 < p.k from sub_pos.mpr hQ)
  have ha := mul_lt_mul_of_neg_left (p.S_incr hQ hp' h₂) hneg
  have hb := mul_le_mul_of_nonpos_left (p.S_over_decr hq h₁ h₂).le hu
  simp only [mul_zero,zero_div,sub_zero,smoothHigh] at hd
  linarith only [hd,ha,hb]

/-- After the signed trial, only the response transfer on the segment
crossing or touching the second damping zero remains. -/
def CrossedNeutral : Prop :=
  ∀ {p : DoubleParams} {m : Plane} {r H : ℝ} {hp : p.regular} (d : p.RayData hp m r),
    p.field.eval m = 0 → p.K < m.2 → 0 < p.U → d.v.rows.l ≤ 1 →
    (∀ y ∈ Ico d.v.rows.l 1, p.slope y < 1/4) → p.primaryCurvature H →
    deriv (rayReturn p.field m) r = 1 → iteratedDeriv 2 (rayReturn p.field m) r < 0

theorem primary_of_crossed (hc : CrossedNeutral) : PrimaryNeutral := by
  intro p a x hp _ hQ hl hm hu _ _ hcurv hgood hx hh hn
  obtain ⟨d⟩ := p.ray_data hp hgood.1 hm hx hh
  rcases lt_or_ge 1 d.v.rows.l with h | h
  · exact d.ordinary_curvature hcurv h hn
  exact hc d hgood.1 hm hu h (d.secondary_slope hgood.1 hm hQ (p.L_neg hp hl).le hu) hcurv hn

theorem positive_hit (hc : CrossedNeutral) (hp : p.regular) (hq : 0 < p.q)
    (hQ : p.q < 1) (hl : p.L < 0) (he : p.field.eval m = 0) (hm : p.K ≤ m.2) (hr : 0 < r)
    (hh : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : 1 ≤ deriv (rayReturn p.field m) r) :
    p.K < m.2 ∧ (deriv (rayReturn p.field m) r = 1 → iteratedDeriv 2 (rayReturn p.field m) r < 0) := by
  obtain ⟨_,g,_,hd⟩ := graph_of_hit hp he (zero_lt_one.trans (hp.1.trans_le hm)) hr hh
  have hm' : p.K < m.2 := by
    rcases hm.lt_or_eq with h | h
    · exact h
    have hw (y : ℝ) (h : y = p.K) (g : Graph p y) : g.exponent < 0 := by
      subst y
      exact g.positive_weak hp hq hQ hl
    rw [hd,←Real.exp_zero] at hn
    exact ((Real.exp_lt_exp.mpr (hw _ h.symm g)).not_ge hn).elim
  refine ⟨hm',?_⟩
  intro hf
  obtain ⟨c,h⟩ := g.high_active hp.1 hm'
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm'
  have hu : 0 < p.U := by
    by_contra! hb
    have he' := Real.exp_lt_exp.mpr (g.high_repels hp hq hQ hm' hb hl.le)
    rw [Real.exp_zero,←hd,hf] at he'
    exact lt_irrefl _ he'
  have hq' : -1 < p.q := by linarith
  have hs := g.exterior_threshold hp hq' hQ hu hl.le hm'
  have hcurv := p.primary_curvature hp hq' hQ hu hl.le hv hs
  obtain ⟨d⟩ := p.ray_data hp he hm' hr hh
  rcases lt_or_ge 1 d.v.rows.l with h | h
  · exact d.ordinary_curvature hcurv h hf
  exact hc d he hm' hu h (d.positive_secondary he hm' hq hQ hl.le hu) hcurv hf

theorem twist_negative {t : ℝ} (w : (p.twist t).BothRoots)
    (hq : 0 < p.q) (ht : t ∈ Ico 0 1) (hl : p.L < 0) : w.params.L < 0 := by
  have hd := sq_pos_of_neg (sub_neg.mpr ht.2)
  have hb : (t-1)^2 ≤ 1 := by
    nlinarith only [ht.1,mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr ht.2.le)]
  have hc : (1-p.q)*p.C < 0 := by
    change (1-p.q)*p.C+p.γ < 0 at hl
    linarith only [hl,p.γ_pos hq]
  apply lt_of_le_of_lt _ hl
  change (1-p.q)*(p.C/(t-1)^2)+p.γ ≤ (1-p.q)*p.C+p.γ
  rw [←mul_div_assoc,add_le_add_iff_right,div_le_iff₀ hd]
  simpa only [mul_one] using mul_le_mul_of_nonpos_left hb hc.le

theorem positive_twist (hc : CrossedNeutral) (hp : p.regular) (hq : 0 < p.q)
    (hQ : p.q < 1) (hl : p.L < 0) (he : p.field.eval m = 0) (hm : p.K < m.2) :
    p.twistCriterion m (p.reach m.2) := by
  intro t ht x hx hh hn
  have hy := zero_lt_one.trans (hp.1.trans hm)
  have ht' : t ∈ Ico 0 1 := ⟨ht.1,ht.2.trans_lt (p.reach_bound hp hm.le).2⟩
  have he' := (p.twist_stationary t m).mpr he
  have main (w : (p.twist t).BothRoots) (hw : w.s ≤ m.2) :
      w.s < m.2 ∧ (deriv (rayReturn (p.twist t).field m) x = 1 →
        iteratedDeriv 2 (rayReturn (p.twist t).field m) x < 0) := by
    have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr (sub_neg.mpr ht'.2)) w.hr)
    have ha : w.params.K ≤ (w.change.map m).2 := by
      rw [w.ordinate]; exact (div_le_div_iff_of_pos_right w.hr).mpr hw
    obtain ⟨hd,hd'⟩ := ray_derivs w hs he' hy hx hh
    obtain ⟨hk,hcv⟩ := positive_hit hc (p.twist_regular w hp) hq hQ (twist_negative w hq ht' hl)
      (w.change.equilibrium he') ha (mul_pos hs hx) (w.hit_map hs hh) (hd ▸ hn)
    rw [w.ordinate] at hk
    refine ⟨(div_lt_div_iff_of_pos_right w.hr).mp hk,?_⟩
    rw [hd,hd']
    exact fun h => mul_neg_of_pos_of_neg hs (hcv h)
  constructor
  · rcases ht.2.lt_or_eq with h | h
    · exact h
    subst t
    obtain ⟨w,hw,_⟩ := p.both_reach hp hm.le
    exact ((main w hw.le).1.ne hw).elim
  obtain ⟨s,hs,rfl⟩ := p.exists_reach hp hm.le ht
  obtain ⟨w,hw,_⟩ := p.both_reach hp hs.1
  exact (main w (hw.le.trans hs.2)).2

theorem positive_negative_of_crossed (hc : CrossedNeutral) (hp : p.regular)
    (hq : 0 < p.q) (hQ : p.q < 1) (hl : p.L ≤ 0) (hm : 0 < m.2) (hs : p.field.trace m ≠ 0) :
    (p.field.nest m).encard ≤ 2 := by
  by_cases hn : (p.field.nest m).Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  have he : p.field.eval m = 0 := by
    by_contra h
    exact hn (fun _ hx _ _ => (h hx.2.1).elim)
  rcases strong_positive_residual hp hq hQ he hm hs hn with h | h
  · exact twist_two hm (Ico_subset_Icc_self (p.reach_bound hp h.1.le))
      (positive_twist hc hp hq hQ h.2.1 he h.1)
  exact (h.2.1.not_ge hl).elim

end FourCycles.DoubleParams
