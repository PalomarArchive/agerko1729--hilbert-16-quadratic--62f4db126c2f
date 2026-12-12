module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A signed analytic square root at a double zero

If the derivative is the distance from the zero times a
positive analytic factor, the signed square root is a
regular analytic coordinate.
-/

namespace FourCycles.SquareCoordinate
open Filter
open scoped Topology
noncomputable section

theorem remove_zero {f : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a) (h : f a=0) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u a ∧ u a=deriv f a ∧ ∀ t, f t=(t-a)*u t := by
  obtain ⟨_,hg⟩ := hf
  exact ⟨_,⟨_,hg.has_fpower_series_dslope_fslope⟩,dslope_same f a,
    fun t => (sub_smul_dslope_of_zero h t).symm⟩

theorem remove_two {f g : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a)
    (h : f a=0) (hg : DifferentiableAt ℝ g a)
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt f ((t-a)*g t) t) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u a ∧ 2*u a=g a ∧ ∀ t, f t=(t-a)^2*u t := by
  obtain ⟨v,hv,hv₀,hv'⟩ := remove_zero hf h
  rw [hd.self_of_nhds.deriv,sub_self,zero_mul] at hv₀
  obtain ⟨u,hu,hu₀,hu'⟩ := remove_zero hv hv₀
  have he : (fun t => (t-a)*g t) =ᶠ[𝓝 a] fun t => v t+(t-a)*deriv v t := by
    filter_upwards [hd,hv.eventually_analyticAt] with t ht hv
    have hh := ((hasDerivAt_id t).sub_const a).mul hv.differentiableAt.hasDerivAt
    rw [funext hv'] at ht
    simpa only [one_mul,id_eq] using ht.unique hh
  have hl := ((hasDerivAt_id a).sub_const a).mul hg.hasDerivAt
  have hr := hv.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id a).sub_const a).mul hv.deriv.differentiableAt.hasDerivAt)
  have hh := hl.unique (hr.congr_of_eventuallyEq he)
  simp only [id_eq,sub_self,one_mul,zero_mul,add_zero] at hh
  refine ⟨u,hu,by linarith only [hh,hu₀],?_⟩
  intro t
  rw [hv',hu']
  ring

theorem signed_root {f g : ℝ → ℝ} {a : ℝ} (hf : AnalyticAt ℝ f a)
    (h : f a=0) (hg : DifferentiableAt ℝ g a) (hp : 0 < g a)
    (hd : ∀ᶠ t in 𝓝 a, HasDerivAt f ((t-a)*g t) t) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u a ∧ 0 < u a ∧ 2*(u a)^2=g a ∧
      ∀ᶠ t in 𝓝 a, f t=((t-a)*u t)^2 := by
  obtain ⟨v,hv,hv₀,hv'⟩ := remove_two hf h hg hd
  have hpos : 0 < v a := by linarith only [hp,hv₀]
  let u := fun t => Real.exp (Real.log (v t)/2)
  have hu : AnalyticAt ℝ u a := by
    have hlog := hv.log hpos
    unfold u
    fun_prop
  have hu' {t : ℝ} (ht : 0 < v t) : (u t)^2=v t := by
    unfold u
    rw [pow_two,← Real.exp_add,add_halves,Real.exp_log ht]
  refine ⟨u,hu,Real.exp_pos _,by rwa [hu' hpos],?_⟩
  filter_upwards [hv.continuousAt.eventually_const_lt hpos] with t ht
  rw [hv',mul_pow,hu' ht]

end
end FourCycles.SquareCoordinate
