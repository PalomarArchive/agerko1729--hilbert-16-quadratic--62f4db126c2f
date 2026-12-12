module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Transfer between a section coordinate and launch energy

This module transfers the contact conditions of Theorem 16.1.
The local passage identity is an explicit hypothesis. All equations concern
germs at the same crossing. No global inverse or orientation of the section
coordinate is required.
-/

open Filter
open scoped Topology

namespace FourCycles

private theorem c2_of_c3 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 f x :=
  hf.of_le (by norm_num)

private theorem diff_of_c3 {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ f x :=
  hf.differentiableAt (by norm_num)

/-- Section 16. At a contact of the return with the identity through
order two, the marked minus unmarked energy has a corresponding contact.
Its third derivative transforms with a factor positive in either orientation. -/
theorem return_transfer {MI MO χ P : ℝ → ℝ} {r : ℝ}
    (hi : ContDiffAt ℝ 3 MI (χ r)) (ho : ContDiffAt ℝ 3 MO (χ r))
    (hc : ContDiffAt ℝ 3 χ r) (hp : ContDiffAt ℝ 3 P r)
    (hχ : deriv χ r ≠ 0) (hO : 0 < deriv MO (χ r))
    (h : MI ∘ χ =ᶠ[𝓝 r] (MO ∘ χ) ∘ P)
    (hp0 : P r = r) (hp1 : deriv P r = 1) (hp2 : iteratedDeriv 2 P r = 0) :
    (MI - MO) (χ r) = 0 ∧ deriv (MI - MO) (χ r) = 0 ∧
      iteratedDeriv 2 (MI - MO) (χ r) = 0 ∧
      iteratedDeriv 3 P r = (deriv χ r)^2 * iteratedDeriv 3 (MI - MO) (χ r) / deriv MO (χ r) := by
  have hoc : ContDiffAt ℝ 3 (MO ∘ χ) (P r) := by
    rw [hp0]
    exact ho.comp r hc
  have hoc1 := deriv_comp r (diff_of_c3 ho) (diff_of_c3 hc)
  have h0 : MI (χ r) = MO (χ r) := by
    simpa only [Function.comp_apply, hp0] using h.eq_of_nhds
  have h1 : deriv MI (χ r) = deriv MO (χ r) := by
    have hh := h.deriv_eq
    rw [deriv_comp r (diff_of_c3 hi) (diff_of_c3 hc),
      deriv_comp r (diff_of_c3 hoc) (diff_of_c3 hp), hp0, hp1, mul_one, hoc1] at hh
    exact mul_right_cancel₀ hχ hh
  have h2 : iteratedDeriv 2 MI (χ r) = iteratedDeriv 2 MO (χ r) := by
    have hh := h.iteratedDeriv_eq 2
    rw [iteratedDeriv_comp_two (c2_of_c3 hi) (c2_of_c3 hc),
      iteratedDeriv_comp_two (c2_of_c3 hoc) (c2_of_c3 hp), hp0, hp1, hp2,
      one_pow, mul_one, mul_zero, add_zero,
      iteratedDeriv_comp_two (c2_of_c3 ho) (c2_of_c3 hc), h1] at hh
    exact mul_right_cancel₀ (pow_ne_zero _ hχ) (add_right_cancel hh)
  refine ⟨sub_eq_zero.mpr h0, ?_, ?_, ?_⟩
  · rw [deriv_sub (diff_of_c3 hi) (diff_of_c3 ho), h1, sub_self]
  · rw [iteratedDeriv_sub (n := 2) (c2_of_c3 hi) (c2_of_c3 ho), h2, sub_self]
  · have hh := h.iteratedDeriv_eq 3
    rw [iteratedDeriv_comp_three hi hc, iteratedDeriv_comp_three hoc hp,
      hp0, hp1, hp2, iteratedDeriv_comp_three ho hc, hoc1, h1, h2] at hh
    rw [iteratedDeriv_sub (n := 3) hi ho, eq_div_iff hO.ne']
    apply mul_right_cancel₀ hχ
    linear_combination -hh

/-- The next two derivatives of a terminal energy with multiplier `exp (-t)`.
The duration need only be twice continuously differentiable at the crossing. -/
theorem energy_derivatives {M t : ℝ → ℝ} {E : ℝ}
    (ht : ContDiffAt ℝ 2 t E) (hm : deriv M =ᶠ[𝓝 E] fun u => Real.exp (-t u)) :
    iteratedDeriv 2 M E = -(deriv M E * deriv t E) ∧
      iteratedDeriv 3 M E = deriv M E * ((deriv t E)^2 - iteratedDeriv 2 t E) := by
  change deriv M =ᶠ[𝓝 E] Real.exp ∘ (-t) at hm
  have hm0 : deriv M E = Real.exp (-t E) := hm.eq_of_nhds
  constructor
  · rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hm.deriv_eq,
      deriv_comp E Real.differentiableAt_exp (ht.differentiableAt (by norm_num)).neg,
      deriv.neg, Real.deriv_exp, Pi.neg_apply, hm0, mul_neg]
  · have hexp : iteratedDeriv 2 Real.exp = Real.exp := by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
    have ht' : ContDiffAt ℝ 2 (-t) E := ht.neg
    rw [iteratedDeriv_succ' (n := 2), hm.iteratedDeriv_eq 2,
      iteratedDeriv_comp_two Real.contDiff_exp.contDiffAt ht', hexp, Real.deriv_exp,
      deriv.neg, iteratedDeriv_neg, Pi.neg_apply, hm0]
    ring

/-- For two matching multipliers, convert the cubic passage difference to
the difference of second duration variations. -/
theorem duration_transfer {MI MO ti te : ℝ → ℝ} {E : ℝ}
    (hi : ContDiffAt ℝ 3 MI E) (ho : ContDiffAt ℝ 3 MO E)
    (hti : ContDiffAt ℝ 2 ti E) (hte : ContDiffAt ℝ 2 te E)
    (hmi : deriv MI =ᶠ[𝓝 E] fun u => Real.exp (-ti u))
    (hme : deriv MO =ᶠ[𝓝 E] fun u => Real.exp (-te u))
    (h1 : deriv (MI - MO) E = 0) (h2 : iteratedDeriv 2 (MI - MO) E = 0) :
    ti E = te E ∧ deriv ti E = deriv te E ∧
      iteratedDeriv 3 (MI - MO) E = Real.exp (-te E) * (iteratedDeriv 2 te E - iteratedDeriv 2 ti E) := by
  have hm0 : 0 < deriv MO E := by
    rw [hme.eq_of_nhds]
    exact Real.exp_pos _
  rw [deriv_sub (diff_of_c3 hi) (diff_of_c3 ho), sub_eq_zero] at h1
  rw [iteratedDeriv_sub (n := 2) (c2_of_c3 hi) (c2_of_c3 ho), sub_eq_zero] at h2
  have t0 : ti E = te E := by
    rw [hmi.eq_of_nhds, hme.eq_of_nhds] at h1
    exact neg_inj.mp (Real.exp_injective h1)
  obtain ⟨hi2, hi3⟩ := energy_derivatives hti hmi
  obtain ⟨he2, he3⟩ := energy_derivatives hte hme
  have t1 : deriv ti E = deriv te E := by
    rw [hi2, he2, h1, neg_inj] at h2
    exact mul_left_cancel₀ hm0.ne' h2
  refine ⟨t0, t1, ?_⟩
  rw [iteratedDeriv_sub (n := 3) hi ho, hi3, he3, h1, t1, hme.eq_of_nhds]
  ring

/-- Section 16, (16.2). Equal multipliers and equal energy second derivatives
give equal durations and equal first variations. The **exterior minus interior**
second variation has the sign of the return's cubic derivative. -/
theorem return_duration {MI MO χ P ti te : ℝ → ℝ} {r : ℝ}
    (hi : ContDiffAt ℝ 3 MI (χ r)) (ho : ContDiffAt ℝ 3 MO (χ r))
    (hc : ContDiffAt ℝ 3 χ r) (hp : ContDiffAt ℝ 3 P r)
    (hχ : deriv χ r ≠ 0)
    (h : MI ∘ χ =ᶠ[𝓝 r] (MO ∘ χ) ∘ P)
    (hp0 : P r = r) (hp1 : deriv P r = 1) (hp2 : iteratedDeriv 2 P r = 0)
    (hti : ContDiffAt ℝ 2 ti (χ r)) (hte : ContDiffAt ℝ 2 te (χ r))
    (hmi : deriv MI =ᶠ[𝓝 (χ r)] fun E => Real.exp (-ti E))
    (hme : deriv MO =ᶠ[𝓝 (χ r)] fun E => Real.exp (-te E)) :
    ti (χ r) = te (χ r) ∧ deriv ti (χ r) = deriv te (χ r) ∧
      iteratedDeriv 3 P r = (deriv χ r)^2 * (iteratedDeriv 2 te (χ r) - iteratedDeriv 2 ti (χ r)) := by
  have hm0 : 0 < deriv MO (χ r) := by
    rw [hme.eq_of_nhds]
    exact Real.exp_pos _
  obtain ⟨_, h1, h2, h3⟩ := return_transfer hi ho hc hp hχ hm0 h hp0 hp1 hp2
  obtain ⟨t0, t1, t2⟩ := duration_transfer hi ho hti hte hmi hme h1 h2
  refine ⟨t0, t1, ?_⟩
  rw [h3, t2, div_eq_iff hm0.ne', hme.eq_of_nhds]
  ring

end FourCycles
