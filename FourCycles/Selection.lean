module

public import FourCycles.Persistence
public import FourCycles.Survival
public import FourCycles.WingComparison
public import FourCycles.Variation

@[expose] public section

/-!
# Selection at the maximum (Theorem 5.16)

This file separates the dynamical compactness, regularity and variation
inputs from the maximization, limiting zero count, and splitting argument.
-/

namespace FourCycles
open Set Filter Restoration
open scoped Topology

/-- The regular compact section interval at a limiting parameter.
The approximating displacements may come from a subsequence of competitors.
Neither multiple zeros nor a sign for their third derivatives are assumed. -/
structure LimitSection (p : Params) where
  L : ℝ
  R : ℝ
  D : Family
  admissible : p.admissible
  smooth : ∀ r ∈ Icc L R, ContDiffAt ℝ 3 D (r, 0)
  left : slice D 0 L < 0
  right : slice D 0 R ≠ 0
  physical : ∀ᶠ ab in 𝓝 0, Nonempty (RegularSection (p.vary ab) (slice D ab) L R)
  v : ℕ → AffineCoeffs
  competitors : ∀ n, v n ∈ FourCycles.competitors p.q p.C
  tends : Tendsto v atTop (𝓝 p.affine)
  g : ℕ → ℝ → ℝ
  approximating : ∀ n, Nonempty (RegularSection (sliceParams p.q p.C (v n)) (g n) L R)
  zeros : ∀ n, ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
    ZeroAt (g n) L R a ∧ ZeroAt (g n) L R b ∧ ZeroAt (g n) L R c ∧ ZeroAt (g n) L R d
  jets : JetLimit g (slice D 0) L R

/-- The open ODE inputs of Lemmas 5.10–5.13 at a limiting competitor. -/
def ExtremalSections : Prop :=
  ∀ p : Params, Extremal p → ∃ s : LimitSection p, Variation.Comparison s.D p s.L s.R

theorem LimitSection.multiple {p : Params} (s : LimitSection p) :
    FourCountingMultiplicity (slice s.D 0) s.L s.R :=
  s.jets.survives s.left.ne s.right s.zeros

/-- If splitting restored four simple zeros with nonnegative first
parameter, the independent e perturbation would beat the supremum. -/
theorem LimitSection.adverse {p : Params} (s : LimitSection p) (m : Extremal p)
    (hs : Persistence) (v : Variation.Comparison s.D p s.L s.R) :
    Adverse (slice s.D 0) s.L s.R := by
  have h := v.splittingData s.admissible s.smooth s.left s.right s.multiple
  rcases Restoration.split h with bad | restore
  · exact bad
  obtain ⟨ab, ⟨ha, hz⟩, ⟨t⟩, hn⟩ :=
    (restore.and_eventually (s.physical.and (m.no_restoration s.admissible hs))).exists
  exact (hn ha (t.four hz)).elim

/-- The selection implication in Theorem 5.16. The two quadratic
coefficients agree exactly with the coefficients before maximization. -/
theorem selection_of_sections (he : ExtremalSections) (hs : Persistence) : Selection := by
  intro p ha hf
  obtain ⟨m, hq, hC, _, hm⟩ := exists_extremal p ha hf
  obtain ⟨s, v⟩ := he m hm
  have h₀ := s.physical.self_of_nhds
  rw [Params.vary_zero] at h₀
  obtain ⟨t⟩ := h₀
  exact ⟨m, hq, hC, s.admissible, t.adverse (s.adverse hm hs v)⟩

end FourCycles
