module

public import FourCycles.DoubleWeak
public import FourCycles.SmallReflection
public import FourCycles.PerkoSmall

@[expose] public section

/-!
# Perko's bound reduced to upper-primary amplification (§7.3)

All other configurations at the remaining small negative indices,
including zero-trace marks, have a physical nest of size at most one.
The residual profile satisfies the global curvature inequalities.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable {p : DoubleParams}

theorem Graph.small_lower {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hQ : p.q < 0) (hl : p.L ≤ 0) : 1 < m := by
  rcases lt_trichotomy 1 m with h | h | h
  · exact h
  · subst m
    exact (g.low_weak_exclusion hp hQ hl).elim
  · exact ((g.low_secondary_obstruction hp hQ h).2.not_ge hl).elim

theorem Graph.small_inside {m : ℝ} (g : Graph p m) (hc : g.capped) (hp : p.regular)
    (hq : -(1/2) < p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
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
  exact (g.reflected_exclusion hp hq hQ hl hm' hm hu hv).elim

/-- A nonsingleton nest must be on the primary exterior, with
a negative active residue and a positive secondary residue. -/
theorem small_residual (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0)
    (hl : p.L < -1/(4*(1+2*p.q)^2)) {a : Plane} (ha : 0 < a.2)
    (hn : ¬(p.field.nest a).Subsingleton) :
    p.K < a.2 ∧ 0 < p.U ∧ p.V < 0 ∧ 0 < p.γ-p.L ∧ p.primaryCurvature (p.γ-p.L) := by
  have hm : p.K < a.2 := by
    by_contra! h
    apply hn
    apply p.unique_of_sign hp ha (-1)
    intro g hc
    rw [neg_one_mul,neg_pos]
    exact g.small_inside hc hp hq hQ hl h
  have hc : (p.field.nest a).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hn
    exact hn Set.subsingleton_empty
  obtain ⟨Γ,hΓ⟩ := hc
  obtain ⟨g,hg⟩ := p.graph_of_nest hp ha hΓ
  obtain ⟨c,h⟩ := g.high_active hp.1 hm
  have hv := g.V_neg hp.1 (h.bot.trans_lt h.start).le hm
  have hu := lt_of_not_ge fun h' => hn (p.small_exterior_unique hp hq hQ hl h' hv.le hm.le)
  have hL := p.L_neg hp hl
  have hH : 0 < p.γ - p.L := by
    rw [neg_div] at hl
    linarith only [p.corrected_gt hp hl]
  have hq' : -1 < p.q := by linarith
  have hs := g.exterior_threshold hp hq' (hQ.trans zero_lt_one) hu hL.le hm
  exact ⟨hm,hu,hv,hH,p.primary_curvature hp hq' (hQ.trans zero_lt_one) hu hL.le hv hs⟩

theorem small_negative_of_primary (h : PrimaryBound) : Perko.SmallNegative := by
  intro p hp hq hQ hl a ha
  by_cases hn : (p.field.nest a).Subsingleton
  · exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  obtain ⟨hm,hu,hv,hH,hcurv⟩ := small_residual hp hq hQ hl ha hn
  exact h hp hq hQ hl hm hu hv _ hH.le hcurv

end FourCycles.DoubleParams

namespace FourCycles.Perko

theorem perko_bound_of_primary (h : DoubleParams.PrimaryBound) : PerkoBound :=
  perko_bound_of_small_negative (DoubleParams.small_negative_of_primary h)

end FourCycles.Perko
