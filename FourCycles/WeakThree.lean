module

public import FourCycles.WeakEqual
public import FourCycles.LimitBand

@[expose] public section

/-! # At least three surviving regular zeros in a zero-trace cluster point -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params}

/-- Total multiplicity at least three on a section interval. -/
def Three (f : ℝ → ℝ) (L R : ℝ) : Prop :=
  (∃ x y z, x < y ∧ y < z ∧ Restoration.ZeroAt f L R x ∧
    Restoration.ZeroAt f L R y ∧ Restoration.ZeroAt f L R z) ∨
  (∃ x y, x ≠ y ∧ Restoration.Neutral f L R x ∧ Restoration.ZeroAt f L R y) ∨
  (∃ x, Restoration.Triple f L R x)

namespace Outer
variable (A : Outer p)
include A

theorem weak_ratio (hz : p.α = 0) : p.f p.p < p.θ/p.β := by
  refine A.bounds.ratio.lt_of_ne ?_
  intro he
  obtain ⟨s,hs⟩ := A.flight
  have hr := Params.range_of_angular A.bounds.angular (A.pos.1.trans_le A.pos.2)
  have hθ := A.bounds.angular.2.2.2
  exact hs.not_gt (Saddle.weak_equal_repels hr (by linarith [A.bounds.angular.1])
    (by linarith [p.k_gt A.bounds.angular.2.1]) hz (hθ.trans A.bounds.β_gt) hθ he.symm s)

theorem weak_three (hz : p.α = 0) : ∃ B : A.Band 1, Three A.gap B.L B.R := by
  obtain ⟨B⟩ := A.weak_band hz (A.weak_ratio hz).ne'
  obtain ⟨φ,_,hj,_,hc⟩ := B.jets
  refine ⟨B,hj.survives_three B.left B.right ?_⟩
  intro n
  let q := A.Q (φ n)
  have he (i : Fin 4) (hi : 1 ≤ i) : Restoration.ZeroAt (A.gaps (φ n)) B.L B.R (q.x i) :=
    ⟨hc n i hi,A.fixed (φ n) i⟩
  exact ⟨q.x 1,q.x 2,q.x 3,q.ordered (by decide),q.ordered (by decide),
    he 1 le_rfl,he 2 (by decide),he 3 (by decide)⟩

end Outer


end
end FourCycles.Confinement
