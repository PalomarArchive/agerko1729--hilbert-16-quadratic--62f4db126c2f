module

public import FourCycles.SignedRoots
public import FourCycles.ChartTests

@[expose] public section

/-! # All four rows of the reduction, by discriminant and signature -/

namespace FourCycles

/-- Proposition 9.10, independently of selection and the single-orbit test. -/
theorem one_real_direction_bound (F : Field) (ht : F.discT < 0) : NestBound F := by
  intro a
  have hn : ¬ 4 ≤ (F.nest a).encard := by
    intro ha
    obtain ⟨G,hg,_,h₄⟩ := Retention.strongFour_fixed ha
    obtain ⟨c,hc,hd⟩ := Signed.one h₄ (hg.trans_lt ht)
    obtain ⟨p,hr,hh,hf⟩ := Signed.one_root hc hd
    exact opposite_one_excluded p hr hh hf
  apply (ENat.lt_add_one_iff (by simp : (3:ℕ∞) ≠ ⊤)).mp
  simpa only [show (3:ℕ∞)+1=4 from rfl] using lt_of_not_ge hn

/-- Negative definite exclusion of Proposition 11.13. -/
theorem strongFour_negative (F : Field) (h : F.negativeDefinite) : ¬F.strongFour := by
  intro hf
  obtain ⟨c,hc,hl,hu,hC,hs⟩ := Signed.negative hf h
  obtain ⟨p,hp,ht,hq,_,hh⟩ := Signed.three_roots (d := -1) (e := 1) hc hl
    (hu.trans zero_lt_one) hs (by simpa using hu) (by simpa using hC)
  exact negative_index_excluded p hp ht (by simpa using hq) hh

/-- Existence of a positive-C witness as in Proposition 11.13. -/
theorem strongFour_indefinite (F : Field) (ht : 0 < F.discT) (h : F.indefinite) (hf : F.strongFour) :
    ∃ v : Params, v.admissible ∧ 0 < v.C ∧ v.four := by
  obtain ⟨c,hc,hl,hu,hC,hs⟩ := Signed.indefinite hf ht h
  obtain ⟨p,hp,_,hq,hC,hh⟩ := Signed.three_roots (d := 1) (e := 1) hc (by linarith only [hl])
    hu hs (by simpa using hl) (by simpa using hC)
  exact indefinite_reduction p hp (by simpa using hq) (by simpa using hC) hh

/-- Necessary smaller-chart inequalities and negative-C normalization in Proposition 9.11. -/
theorem strongFour_positive (F : Field) (ht : 0 < F.discT) (h : F.positiveDefinite) (hf : F.strongFour) :
    ∃ v : Params, v.admissible ∧ v.C < 0 ∧ v.four := by
  obtain ⟨c,hc,hl,hu,hC,hs⟩ := Signed.positive hf ht h
  obtain ⟨p,hp,hθ,hq,hC,hh⟩ := Signed.three_roots (d := 1) (e := -1) hc (by linarith only [hl])
    hu hs (by simpa using hl) (by simpa using hC)
  exact Definite.positive_signed One.larger_sink middle_sink below_sink_test p hp hθ
    (by simpa using hq) (by simpa using hC) hh

theorem chart_reductions : ChartReductions :=
  ⟨one_real_direction_bound,fun F _ => strongFour_negative F,strongFour_indefinite,strongFour_positive⟩

theorem reduction_by_discriminant : Reduction :=
  reduction_of_charts Retention.generic chart_reductions Retention.normal_persistence

end FourCycles
