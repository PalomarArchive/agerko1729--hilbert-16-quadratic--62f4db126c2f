module

public import FourCycles.Discriminant
public import FourCycles.Maximum

@[expose] public section

/-!
# The reduction by discriminant and signature

The dynamical exclusions and coordinate reductions in §§7–11 are
explicit propositions. This module proves exhaustiveness of the cases,
simultaneous avoidance of the two discriminant loci, and removal of
the exceptional C value.
-/

namespace FourCycles
open Filter Set
open scoped Topology

def Field.strongFour (F : Field) : Prop :=
  ∃ a, F.trace a ≠ 0 ∧ 4 ≤ (F.hyperbolicNest a).encard

/-- Simultaneous hyperbolic retention and persistence along the line to
(x²,y²). Only a single occupied nest is needed in this statement. -/
def GenericRetention : Prop :=
  ∀ (F : Field) (a : Plane), 4 ≤ (F.nest a).encard →
    ∃ G : Field, ∀ᶠ t in 𝓝 (0 : ℝ), (G.toSquares t).strongFour

/-- The needed consequences of Propositions 9.10, 9.11 and 11.13.
The last two conclusions allow the additional chart perturbations in
Part II. They do not yet exclude the exceptional surface. -/
structure ChartReductions : Prop where
  one : ∀ F : Field, F.discT < 0 → NestBound F
  negative : ∀ F : Field, 0 < F.discT → F.negativeDefinite → ¬ F.strongFour
  indefinite : ∀ F : Field, 0 < F.discT → F.indefinite → F.strongFour →
    ∃ p : Params, p.admissible ∧ 0 < p.C ∧ p.four
  positive : ∀ F : Field, 0 < F.discT → F.positiveDefinite → F.strongFour →
    ∃ p : Params, p.admissible ∧ p.C < 0 ∧ p.four

def Reduction : Prop :=
  ∀ (F : Field) (a : Plane), 4 ≤ (F.nest a).encard →
    ∃ p : Params, p.admissible ∧ p.nonexceptional ∧ p.four

theorem NestBound.no_strongFour {F : Field} (h : NestBound F) : ¬ F.strongFour := by
  rintro ⟨a, _, hf⟩
  have hsub : F.hyperbolicNest a ⊆ F.nest a := fun _ hs => hs.1
  have hle := (hf.trans (Set.encard_mono hsub)).trans (h a)
  norm_num at hle

theorem ChartReductions.normalize (hc : ChartReductions) {F : Field}
    (ht : F.discT ≠ 0) (hh : F.discH ≠ 0) (hf : F.strongFour) :
    ∃ p : Params, p.admissible ∧ p.four := by
  rcases lt_or_gt_of_ne ht with h₁ | h₃
  · exact ((hc.one F h₁).no_strongFour hf).elim
  rcases F.signatures hh with hpos | hneg | hind
  · obtain ⟨p, ha, _, h₄⟩ := hc.positive F h₃ hpos hf
    exact ⟨p, ha, h₄⟩
  · exact (hc.negative F h₃ hneg hf).elim
  · obtain ⟨p, ha, _, h₄⟩ := hc.indefinite F h₃ hind hf
    exact ⟨p, ha, h₄⟩

theorem reduction_of_charts (hr : GenericRetention) (hc : ChartReductions) (hs : Persistence) :
    Reduction := by
  intro F a hf
  obtain ⟨G, hg⟩ := hr F a hf
  obtain ⟨t, ⟨ht, hh⟩, hfour⟩ := (G.generic_frequently.and_eventually hg).exists
  obtain ⟨p, ha, hp⟩ := hc.normalize ht hh hfour
  exact hs.avoid_exception p ha hp

/-- The three implications used in §16 give the bound in an arbitrary nest. -/
theorem one_nest (reduceField : Reduction) (selectOrbit : Selection)
    (test : SingleOrbitTest) (F : Field) : NestBound F := by
  intro a
  have hn : ¬ 4 ≤ (F.nest a).encard := by
    intro h
    obtain ⟨p, ha, hne, hf⟩ := reduceField F a h
    exact exclude_normal_four selectOrbit test p ha hne hf
  apply (ENat.lt_add_one_iff (by simp : (3 : ℕ∞) ≠ ⊤)).mp
  simpa only [show (3 : ℕ∞) + 1 = 4 from rfl] using lt_of_not_ge hn

end FourCycles
