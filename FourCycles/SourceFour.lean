module

public import FourCycles.SourceAdvance
public import FourCycles.SlideGap

@[expose] public section

/-!
# The source case with negative angular discriminant (§7)

Four simple matched pairs would give two weak sublevel
points separated by a positive value. Moving the exterior
toward its affine limit preserves this pattern, whereas the
interior comparison against that limit excludes it.
-/
namespace FourCycles.Source
open Set Slide Saddle
noncomputable section
variable {p : Params}

theorem no_four (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0) (ha : p.α < 0) :
    ¬p.field.upperFour := by
  rintro ⟨m,hm,_,hn⟩
  obtain ⟨hg,hi,b,h,⟨q⟩⟩ := Shift.startup hp hc ha hm hn
  obtain ⟨u⟩ := source_four hp hm hn
  have hw := sub_pos.mpr hi
  obtain ⟨h₀,h₁,h₂⟩ := u.b_sign hw
  let v := u.active u.R ⟨u.lt.le,le_rfl⟩
  let f := Measure.outer v.datum hp h.not_one
  have hd : ∀ x ∈ Ioo 0 (min q.low (f.H u.R)), p.γ < f.S x :=
    fun x hx => h.strict v q ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  exact h.clock.no_gap u.active v f (h.interior v q) le_rfl hd h₀ h₁ hw h₂ u.restore
    (h.terminal_pattern q hg hi u)

end
end FourCycles.Source
