module

public import FourCycles.EnergyTransit
public import FourCycles.Cubic

@[expose] public section

/-!
# Curvature of a neutral return in physical section coordinates

The second derivative transforms with one oriented section factor.
The common multiplier cancels from the two terminal-energy jets.
-/

open Filter
open scoped Topology

namespace FourCycles.Return
noncomputable section

variable {F : Field} {l : EnergyLine F} {P : ℝ → ℝ} {r E H B T : ℝ}
  (s : EnergyPair l P r E H B T)

theorem EnergyPair.curvature (hp : ContDiffAt ℝ 2 P r) (hf : P r = r) (hn : deriv P r = 1)
    {ti to' : ℝ → ℝ} (hi : ContDiffAt ℝ 2 ti E) (ho : ContDiffAt ℝ 2 to' E)
    (mi : deriv s.i.M =ᶠ[𝓝 E] fun u => Real.exp (-ti u))
    (mo : deriv s.o.M =ᶠ[𝓝 E] fun u => Real.exp (-to' u)) :
    ti E = to' E ∧ iteratedDeriv 2 P r = deriv s.χ r * (deriv to' E - deriv ti E) := by
  have hI : ContDiffAt ℝ 2 s.i.M (s.χ r) := by rw [s.initial]; exact s.i.smooth_map.of_le le_top
  have hO : ContDiffAt ℝ 2 s.o.M (s.χ r) := by rw [s.initial]; exact s.o.smooth_map.of_le le_top
  have hc : ContDiffAt ℝ 2 s.χ r := s.smooth.of_le (by norm_num)
  have hd : ContDiffAt ℝ 2 (s.o.M ∘ s.χ) (P r) := by rw [hf]; exact hO.comp r hc
  have hx := deriv_comp r (hO.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))
  have he : deriv s.i.M E = deriv s.o.M E := by
    have hh := s.identity.deriv_eq
    rw [deriv_comp r (hI.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)),
      deriv_comp r (hd.differentiableAt (by norm_num)) (hp.differentiableAt (by norm_num)),
      hf,hn,mul_one,hx,s.initial] at hh
    exact mul_right_cancel₀ s.regular hh
  have ht : ti E = to' E := neg_injective (Real.exp_injective
    (mi.eq_of_nhds.symm.trans (he.trans mo.eq_of_nhds)))
  refine ⟨ht,?_⟩
  have hh := s.identity.iteratedDeriv_eq 2
  rw [iteratedDeriv_comp_two hI hc,iteratedDeriv_comp_two hd hp,hf,hn,one_pow,mul_one,
    iteratedDeriv_comp_two hO hc,hx,s.initial,(energy_derivatives hi mi).1,
    (energy_derivatives ho mo).1,he] at hh
  apply mul_left_cancel₀ (mul_ne_zero (EnergyArc.increasing s.o s.start s.finish).ne' s.regular)
  linear_combination -hh

theorem EnergyPair.curvature_response (hp : ContDiffAt ℝ 2 P r) (hf : P r = r) (hn : deriv P r = 1)
    (i : Cubic.Arc s.i.M E) (o : Cubic.Arc s.o.M E) :
    i.τ E = o.τ E ∧ iteratedDeriv 2 P r =
      deriv s.χ r * Response.Q (i.τ E) i.p i.n * (o.T (o.τ E) - i.T (i.τ E)) := by
  obtain ⟨ht,he⟩ := s.curvature hp hf hn i.smooth o.smooth i.energy o.energy
  have hl : i.p = o.p := by nlinarith [i.launch,o.launch,i.n_pos,o.n_pos,i.p_gt,o.p_gt]
  have h₁ := i.terminal
  have h₂ := o.terminal
  rw [s.i.landing] at h₁
  rw [s.o.landing] at h₂
  have hr : i.n = o.n := by nlinarith [i.n_pos,o.n_pos]
  have hq : Response.Q (i.τ E) i.p i.n ≠ 0 := (Response.Q_pos i.n_pos i.p_gt).ne'
  refine ⟨ht,?_⟩
  rw [he,i.T_eq,o.T_eq,← ht,← hl,← hr]
  unfold Response.T
  field_simp

end
end FourCycles.Return
