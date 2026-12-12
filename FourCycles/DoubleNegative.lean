module

public import FourCycles.DoublePositive
public import FourCycles.FoldedSlope

@[expose] public section

/-! # Two positive roots and a negative index (§7.3) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {a : Plane} {x : ℝ}

theorem Graph.negative_inside {m : ℝ} (g : Graph p m) (hc : g.capped) (hp : p.regular)
    (hq : -1 < p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : m ≤ p.K) : g.exponent < 0 := by
  have hL := p.L_neg hp hl
  have hH : 0 < p.γ - p.L := by
    rw [neg_div] at hl
    linarith only [p.corrected_gt hp hl]
  have hq' : -1 < p.q := by linarith
  have hm' := g.small_lower hp hQ hL.le
  rcases lt_or_ge 0 p.U with hu | hu
  · rcases hm.lt_or_eq with h | h
    · exact g.small_middle_attracts hc hp hq' hQ ⟨hm',h⟩ hu hL.le hH
    · subst m
      exact g.small_weak_attracts hp hq' hQ hu hL.le hH
  have hv : 0 ≤ p.V := by
    obtain ⟨h,_⟩ := g.high_only hp hm' hu
    rcases hm.lt_or_eq with h' | h'
    · exact (g.V_pos hp.1 h' h.stop.le).le
    · subst m
      rw [V,g.R_mark,neg_zero,zero_div]
  exact (g.negative_reflected hp hq hQ hl hm' hm hu hv).elim


/-- A common protocol for upper-root rotations. -/
def HighTest (p : DoubleParams) : Prop :=
  ∀ {a : Plane} {x : ℝ}, p.field.eval a = 0 → p.K ≤ a.2 → 0 < x →
    p.field.FirstHit (markRay a) (launch a x) (launch a x) →
    1 ≤ deriv (rayReturn p.field a) x → p.K < a.2 ∧
      (deriv (rayReturn p.field a) x = 1 → iteratedDeriv 2 (rayReturn p.field a) x < 0)

theorem rotate_high {m : Plane} (hp : p.regular) (he : p.field.eval m = 0) (hm : p.K < m.2)
    (h : ∀ t ∈ Ico 0 1, ∀ w : (p.twist t).BothRoots, w.params.HighTest) :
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
    obtain ⟨hk,hcv⟩ := h t ht' w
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

theorem negative_test (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) : p.HighTest := by
  intro a x he hm ha hh hn
  obtain ⟨_,g,hg,hder⟩ := graph_of_hit hp he (zero_lt_one.trans (hp.1.trans_le hm)) ha hh
  have hm' : p.K < a.2 := by
    by_contra! hb
    rw [hder,←Real.exp_zero] at hn
    exact (Real.exp_lt_exp.mpr (g.negative_inside hg hp hq hQ hl hb)).not_ge hn
  refine ⟨hm',?_⟩
  intro hf
  obtain ⟨c,h⟩ := g.high_active hp.1 hm'
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm'
  have hu : 0 < p.U := by
    by_contra! hb
    have hd := Real.exp_lt_exp.mpr (g.negative_repels hp hq hQ hl hm hb hv.le)
    rw [Real.exp_zero,←hder,hf] at hd
    exact lt_irrefl _ hd
  have hL := p.L_neg hp hl
  have hs := g.exterior_threshold hp hq (hQ.trans zero_lt_one) hu hL.le hm'
  have hcurv := p.primary_curvature hp hq (hQ.trans zero_lt_one) hu hL.le hv hs
  obtain ⟨d⟩ := p.ray_data hp he hm' ha hh
  rcases lt_or_ge 1 d.v.rows.l with h | h
  · exact d.ordinary_curvature hcurv h hf
  exact crossed_neutral d he hm' hu h (d.secondary_slope he hm' hQ hL.le hu) hcurv hf

theorem negative_count (p : DoubleParams) (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) (ha : 0 < a.2) :
    (p.field.nest a).encard ≤ 2 := by
  by_cases hn : (p.field.nest a).Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  have he : p.field.eval a = 0 := by
    by_contra h
    exact hn (fun _ hx _ _ => (h hx.2.1).elim)
  have hm : p.K < a.2 := by
    by_contra! hb
    apply hn
    apply p.unique_of_sign hp ha (-1)
    intro g hg
    rw [neg_one_mul,neg_pos]
    exact g.negative_inside hg hp hq hQ hl hb
  apply twist_two ha (Ico_subset_Icc_self (p.reach_bound hp hm.le))
  apply rotate_high hp he hm
  exact fun _ ht w => negative_test (p.twist_regular w hp) hq hQ (p.twist_gap w hp ht hl)

theorem negative_not_upperFour (p : DoubleParams) (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) : ¬p.field.upperFour := by
  rintro ⟨a,ha,_,h⟩
  have hn := h.trans ((p.field.hyperbolic_count a).trans (p.negative_count hp hq hQ hl ha))
  norm_num at hn

end FourCycles.DoubleParams
