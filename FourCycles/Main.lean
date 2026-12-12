module

public import FourCycles.SelectionProof
public import FourCycles.SignedReduction
public import FourCycles.Attainment
public import FourCycles.PhysicalFlights

@[expose] public section

/-!
# Theorem 1.1 and Corollary 1.2

The reduction, extremal selection and single-orbit sign give the bound
in one nest. The distribution theorem gives the plane bound. A rational
perturbation of Shi's field supplies the lower bound.
-/

namespace FourCycles

/-- There are at most two occupied nests. -/
theorem at_most_two_nests (F : Field) : F.marks.encard ≤ 2 :=
  (Set.encard_mono (disk_marks F).subset_good).trans (good_two F)

theorem at_most_one_nest (F : Field) (hH : ∀ z, F.H z ≤ 0) : F.marks.encard ≤ 1 :=
  (Set.encard_mono (disk_marks F).subset_good).trans (good_one F hH)

/-- The three implications and the separate distribution theorem. -/
theorem bound_of_implications (red : Reduction) (sel : Selection)
    (sgn : SingleOrbitTest) (dist : ∀ F, Distribution F) : ProposedBound := by
  intro F
  have hn := one_nest red sel sgn F
  obtain ⟨hp, he, _⟩ := plane_count (disk_marks F) (good_two F) (dist F) hn
  exact ⟨hn, hp, he⟩

/-- Theorem 1.1(i)–(ii) for all real planar quadratic fields, including the equality case. -/
theorem theorem_1_1 : ProposedBound :=
  bound_of_implications reduction_by_discriminant selection single_orbit two_nest_distribution

theorem hilbert_number_eq_four : H2 = 4 :=
  hilbert_number theorem_1_1 attainment

theorem corollary_1_2 (F : Field) (hH : ¬ F.positiveDefinite) :
    F.cycles.encard ≤ 3 :=
  (plane_count (disk_marks F) (good_two F) (two_nest_distribution F) (theorem_1_1 F).1).2.2 hH

end FourCycles
