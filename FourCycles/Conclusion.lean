module

public import FourCycles.Statement
public import FourCycles.Main
public import FourCycles.CycleIsolation
public import FourCycles.PolynomialField

@[expose] public section

/-! # Translation to the independent formulation in FourCycles.Statement -/
namespace QuadraticODE

open FourCycles
variable (F : Field)

theorem cycles_eq : cycles F.eval = F.cycles := by
  ext Γ
  exact (F.mem_cycles_iff_pointIsolated Γ).symm

theorem nest_eq (a : Point) : nest F.eval a = F.nest a := by
  rw [nest,cycles_eq]
  rfl

theorem distribution_eq : distribution F.eval ↔ ThreeOne F := by
  simp only [distribution,cycles_eq,nest_eq]
  rfl

theorem upper_eq : upper F.eval ↔
    NestBound F ∧ F.cycles.encard ≤ 4 ∧ (F.cycles.encard = 4 → ThreeOne F) := by
  simp only [upper,cycles_eq,nest_eq,distribution_eq,NestBound]

theorem claim_iff : Claim ↔ ProposedBound ∧ Attainment := by
  constructor
  · rintro ⟨h,v,hv,h₄⟩
    refine ⟨fun F => (upper_eq F).mp (h F.eval ((Field.representable_iff _).mp ⟨F,rfl⟩)),?_⟩
    obtain ⟨F,rfl⟩ := (Field.representable_iff v).mpr hv
    rw [cycles_eq] at h₄
    exact ⟨F,h₄.ge⟩
  rintro ⟨h,F,h₄⟩
  refine ⟨?_,F.eval,(Field.representable_iff _).mp ⟨F,rfl⟩,?_⟩
  · intro v hv
    obtain ⟨G,rfl⟩ := (Field.representable_iff v).mpr hv
    exact (upper_eq G).mpr (h G)
  rw [cycles_eq]
  exact le_antisymm (h F).2.1 h₄

/-- Theorem 1.1 and its sharpness for arbitrary pairs of real bivariate polynomials. -/
theorem bound : Claim := claim_iff.mpr ⟨theorem_1_1,FourCycles.attainment⟩

/-- Theorem 1.1(iii), with the supremum taken in the independent formulation. -/
theorem hilbert_number_eq_four : QuadraticODE.H2 = 4 := by
  obtain ⟨hu, v, hv, h₄⟩ := bound
  exact le_antisymm (iSup_le fun w : {v // quadratic v} => (hu w.val w.property).2.1)
    (h₄.ge.trans (le_iSup (fun w : {v // quadratic v} => (cycles w.val).encard) ⟨v, hv⟩))

/-- Corollary 1.2 in the ODE formulation. `Field.H` is the determinant of
the Jacobian of the homogeneous quadratic part. -/
theorem corollary_1_2 (h : ¬ F.positiveDefinite) : (cycles F.eval).encard ≤ 3 := by
  rw [cycles_eq]
  exact FourCycles.corollary_1_2 F h

end QuadraticODE
