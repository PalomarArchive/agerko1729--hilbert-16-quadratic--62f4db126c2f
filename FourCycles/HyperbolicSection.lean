module

public import FourCycles.ReturnMultiplier
public import FourCycles.ReturnFamily
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Section independence of the multiplier

The trajectory of a first return traverses the orbit just once. Two such
parametrizations differ by a time shift and have the same period. This
identifies hyperbolicity on the straight analytic section used in §2.3.
-/

open Set Filter
open scoped Topology

namespace FourCycles

noncomputable section

/-- The forward multiplier is independent of the section and its coordinate. -/
theorem ReturnAt.deriv_eq {F : Field} {Γ : Orbit} {P Q : ℝ → ℝ} {r s : ℝ}
    (hP : ReturnAt F Γ P r) (hQ : ReturnAt F Γ Q s) : deriv P r = deriv Q s := by
  obtain ⟨T, hT, f, hf, hp, hΓ, hn, hd⟩ := hP.multiplier
  obtain ⟨U, hU, g, hg, hq, hΓ', hn', hd'⟩ := hQ.multiplier
  obtain ⟨a, ha⟩ : g 0 ∈ range f := by rw [hΓ, ← hΓ']; exact mem_range_self 0
  have he := (hf.shift a).unique hg (a := 0) (by simpa using ha)
  have hshift (t : ℝ) : f (t + a) = g t := congrFun he t
  have hp' : Function.Periodic g T := by
    intro t
    rw [← hshift, ← hshift, add_right_comm, hp]
  have hq' : Function.Periodic f U := by
    intro t
    have h := hq (t - a)
    rw [← hshift, ← hshift, add_right_comm, sub_add_cancel] at h
    exact h
  have heq : T = U := by
    rcases lt_trichotomy T U with h | h | h
    · exact (hn' T ⟨hT, h⟩ (by simpa using hp' 0)).elim
    · exact h
    · exact (hn U ⟨hU, h⟩ (by simpa using hq' 0)).elim
  subst U
  rw [hd, hd']
  have hp'' : Function.Periodic (fun t => F.trace (f t)) T := fun t => congrArg F.trace (hp t)
  have hh := hp''.intervalIntegral_add_eq 0 a
  simp only [zero_add] at hh
  simp_rw [← hshift]
  rw [intervalIntegral.integral_comp_add_right (fun t => F.trace (f t)), zero_add, add_comm T, hh]

namespace Retention

variable {F : Field} {Γ : Orbit}

/-- Straight analytic first return as a physical return in the sense of §1. -/
theorem Section.return_at (s : Section F Γ) (h : F.PeriodicOrbit Γ) :
    ReturnAt F Γ (s.P (Flow.coefficients F)) 0 := by
  let c := Flow.coefficients F
  have hfix : s.P c 0 = 0 := s.ret_origin
  have hr : (0 : ℝ) ∈ Ioo (-s.d) s.d := ⟨neg_neg_of_pos s.width, s.width⟩
  have ha : AnalyticAt ℝ (s.P c) 0 := (s.analytic_ret.comp (f := fun x : ℝ => (c, x)) (x := 0)
    (analyticAt_const.prod analyticAt_id))
  refine ⟨h, hfix, ha.contDiffAt, s.B.point, -s.d, s.d, hr, ?_,
    (s.B.smooth_point.of_le le_top).contDiffOn, s.B.injective.injOn, ?_, ?_⟩
  · rw [s.B.point_zero]; exact s.pt_mem
  · rw [(s.B.pointD 0).deriv, s.B.point_zero, ← s.vel]
    have hp : 0 < wedge s.B.vel s.B.dir := s.B.normal.symm ▸ s.B.norm_pos
    unfold wedge at hp ⊢
    linarith only [hp]
  · have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), s.P c x ∈ Ioo (-s.d) s.d :=
      ha.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hfix.symm ▸ hr))
    have hfirst : ∀ᶠ x in 𝓝 (0 : ℝ), F.FirstHit (s.B.sectionSet s.d)
        (s.B.point x) (s.B.point (s.P c x)) :=
      ((show ContinuousAt (fun x : ℝ => (c, x)) 0 by fun_prop).eventually s.near_first).mono
        fun x hx => hx.2.2
    exact hnear.and hfirst

theorem Section.positive (s : Section F Γ) (h : F.PeriodicOrbit Γ) :
    0 < deriv (s.P (Flow.coefficients F)) 0 := (s.return_at h).deriv_pos

theorem Section.disp_simple (s : Section F Γ) (h : F.hyperbolic Γ) :
    deriv (fun x => s.disp (Flow.coefficients F, x)) 0 ≠ 0 := by
  obtain ⟨P, r, hp, hn⟩ := h
  have hs := s.return_at hp.periodic
  change deriv (s.P (Flow.coefficients F) - id) 0 ≠ 0
  rw [deriv_sub (hs.smooth.differentiableAt (by norm_num)) differentiableAt_id,
    deriv_id, hs.deriv_eq hp, sub_ne_zero]
  exact hn

theorem section_hyperbolic (h : F.hyperbolic Γ) :
    ∃ s : Section F Γ, deriv (fun x => s.disp (Flow.coefficients F, x)) 0 ≠ 0 := by
  obtain ⟨P, r, hp, hn⟩ := h
  obtain ⟨s⟩ := section_exists hp.periodic
  exact ⟨s, s.disp_simple ⟨P, r, hp, hn⟩⟩

end Retention

end
end FourCycles
