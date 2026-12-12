module

public import FourCycles.FourLower
public import FourCycles.DistributionProof

@[expose] public section

/-!
# Lower bound for the quadratic Hilbert number

The rational field in `Shi.field` supplies the existence conclusion.
This uses trapping regions at both marks. It does not require the
construction of an asymptotic family or an upper bound for an individual nest.
-/

namespace FourCycles
theorem attainment : Attainment := ⟨Shi.field,Shi.four_cycles⟩

theorem hilbert_lower_bound : 4 ≤ H2 :=
  Shi.four_cycles.trans (le_iSup (fun F : Field => F.cycles.encard) Shi.field)

theorem Shi.secondary_exact : (Shi.field.nest (1,0)).encard = 1 := by
  have ha : (0:Plane) ∈ Shi.field.marks :=
    Set.encard_pos.mp (lt_of_lt_of_le (by norm_num) Shi.primary)
  have hb : ((1,0):Plane) ∈ Shi.field.marks :=
    Set.encard_pos.mp (lt_of_lt_of_le (by norm_num) Shi.secondary)
  rcases (two_nest_distribution Shi.field).singleton 0 ha (1,0) hb (by simp [Prod.ext_iff]) with h | h
  · have hf := Shi.primary
    rw [h] at hf
    norm_num at hf
  exact h
end FourCycles
