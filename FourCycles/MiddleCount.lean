module

public import FourCycles.MidRightData
public import FourCycles.MiddleCurve
public import FourCycles.MiddlePole
public import FourCycles.DefiniteMiddle

@[expose] public section

/-! # The middle sink, Proposition 8.9 -/
namespace FourCycles
open Set

theorem middle_sink : Definite.MiddleSink := by
  intro p hp hq hC ha hf
  have h := Saddle.Middle.Gate.of_four hp hq hC ha hf
  apply h.excludes (fun B hB x hx => h.left_power B hB x hx) _ hf
  intro x v hm
  obtain ⟨K,d,hi,hd⟩ := h.right_data v hm
  exact ⟨_,K,d,hi,hd,h.toRange.force_limit,h.toRange.slope_limit⟩

end FourCycles
