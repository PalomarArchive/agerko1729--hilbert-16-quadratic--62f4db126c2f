module

public import FourCycles.Passage
public import FourCycles.Maximum
public import FourCycles.Multiplicity

@[expose] public section

/-!
# The correspondence between zeros and cycles

The geometric input is stated for a common interval of the transverse section.
The derivative and cardinality conclusions are proved here.
-/

namespace FourCycles
open Set Restoration

/-- The ODE content of a one-turn family in the upper chart. Only simple
zeros must be isolated. Injectivity prevents counting two crossings of one orbit. -/
structure RegularSection (p : Params) (D : ℝ → ℝ) (L R : ℝ) where
  focus : Plane
  positive : 0 < focus.2
  sink : p.field.attractingFocus focus
  orbit : ℝ → Orbit
  upper : ∀ r, ZeroAt D L R r → orbit r ⊆ upperHalfPlane
  inside : ∀ r, ZeroAt D L R r → Surrounds (orbit r) focus
  physical : ∀ r, ZeroAt D L R r → ReturnAt p.field (orbit r) (D + id) r
  isolated : ∀ r, ZeroAt D L R r → deriv D r ≠ 0 → orbit r ∈ p.field.cycles
  inj : InjOn orbit {r | ZeroAt D L R r}

namespace RegularSection
variable {p : Params} {D : ℝ → ℝ} {L R : ℝ} (s : RegularSection p D L R)

theorem simple_mem {r : ℝ} (hr : ZeroAt D L R r) (hne : deriv D r ≠ 0) :
    s.orbit r ∈ p.field.cyclesIn s.focus upperHalfPlane := by
  have hd : DifferentiableAt ℝ D r := differentiableAt_of_deriv_ne_zero hne
  refine ⟨⟨⟨s.isolated r hr hne, s.sink.1.1, s.inside r hr⟩,
    D + id, r, s.physical r hr, ?_⟩, s.upper r hr⟩
  rw [deriv_add hd differentiableAt_id, deriv_id]
  simpa using hne

theorem four (s : RegularSection p D L R) (hf : FourSimple D L R) : p.four := by
  obtain ⟨x, y, z, w, hxy, hyz, hzw, hroots⟩ := hf
  let S : Set ℝ := {x, y, z, w}
  have hnum : S.encard = 4 := Set.encard_eq_four.mpr
    ⟨x, y, z, w, hxy.ne, (hxy.trans hyz).ne, (hxy.trans (hyz.trans hzw)).ne,
      hyz.ne, (hyz.trans hzw).ne, hzw.ne, rfl⟩
  have hsub : S ⊆ {r | ZeroAt D L R r} := by
    intro r hr
    exact ⟨(hroots r hr).1, (hroots r hr).2.1⟩
  have hmap : s.orbit '' S ⊆ p.field.cyclesIn s.focus upperHalfPlane := by
    rintro _ ⟨r, hr, rfl⟩
    exact s.simple_mem (hsub hr) (hroots r hr).2.2
  refine ⟨s.focus, s.positive, s.sink, ?_⟩
  rw [← hnum, ← (s.inj.mono hsub).encard_image]
  exact Set.encard_mono hmap

theorem adverse (s : RegularSection p D L R) (ha : Adverse D L R) : p.adverse := by
  obtain ⟨r, hr, h₀, h₁, h₂, h₃⟩ := ha
  have hz : ZeroAt D L R r := ⟨hr, h₀⟩
  have hP := s.physical r hz
  have hc : Contact (D + id) r := by
    apply (contact_iff_displacement (hP.smooth.of_le (by norm_num))).mpr
    rw [add_sub_cancel_right]
    exact ⟨h₀, h₁, h₂⟩
  refine ⟨D + id, r, ⟨s.focus, s.orbit r, s.positive, s.sink, s.upper r hz,
    s.inside r hz, hP, hc⟩, ?_⟩
  rw [← displacement_higher (by decide : 2 ≤ 3) hP.smooth, add_sub_cancel_right]
  exact h₃

end RegularSection
end FourCycles
