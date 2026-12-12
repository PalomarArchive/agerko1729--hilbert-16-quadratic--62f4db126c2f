module

public import FourCycles.EnergyJets

@[expose] public section

/-! # The multiplier gap along an implicit zero of a displacement -/
namespace FourCycles.Flight.Implicit
open Set Filter Response
open scoped Topology ContDiff
noncomputable section

variable {f : Family} {s : ℝ → ℝ} {x : ℝ}

def follow (f : Family) (s : ℝ → ℝ) (x : ℝ) := f (x,s x)

theorem smooth (hf : ContDiffAt ℝ ω f (x,s x)) (hs : ContDiffAt ℝ ω s x) :
    ContDiffAt ℝ ω (follow f s) x := hf.comp x (contDiffAt_id.prodMk hs)

theorem rate (hf : ContDiffAt ℝ ω f (x,s x)) (hs : ContDiffAt ℝ ω s x) :
    HasDerivAt (follow f s) (follow (D f) s x+deriv s x*follow (DX f) s x) x :=
  event_deriv (hf.differentiableAt (by simp)) (hs.differentiableAt (by simp))

theorem first (hf : ContDiffAt ℝ ω f (x,s x)) (hs : ContDiffAt ℝ ω s x)
    (he : follow f s =ᶠ[𝓝 x] 0) :
    follow (D f) s x + deriv s x*follow (DX f) s x = 0 := by
  rw [← (rate hf hs).deriv,he.deriv_eq]; simp

theorem second (hf : ContDiffAt ℝ ω f (x,s x)) (hs : ContDiffAt ℝ ω s x)
    (h₀ : deriv s x = 0) :
    deriv (deriv (follow f s)) x =
      follow (D (D f)) s x+deriv (deriv s) x * follow (DX f) s x := by
  have hc := (continuousAt_id.prodMk hs.continuousAt).tendsto
  have he : deriv (follow f s) =ᶠ[𝓝 x] follow (D f) s + deriv s * follow (DX f) s := by
    filter_upwards [hc.eventually (hf.eventually (by simp)),hs.eventually (by simp)] with t ht hu
    exact (rate ht hu).deriv
  have hsd : DifferentiableAt ℝ (deriv s) x :=
    (hs.derivWithin (m := 1) le_top).differentiableAt (by simp)
  have hd := (rate (smooth_D hf) hs).add (hsd.hasDerivAt.mul (rate (smooth_DX hf) hs))
  rw [he.deriv_eq,hd.deriv,h₀]
  ring

theorem frozen {c : ℝ} (hf : ContDiffAt ℝ ω f (x,c)) :
    iteratedDeriv 2 (fun t => f (t,c)) x = D (D f) (x,c) ∧
    iteratedDeriv 3 (fun t => f (t,c)) x = D (D (D f)) (x,c) := by
  have h (x : ℝ) (hf : ContDiffAt ℝ ω f (x,c)) :
      iteratedDeriv 2 (fun t => f (t,c)) x = D (D f) (x,c) := by
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
    have hd := second (s := fun _ => c) hf contDiffAt_const (by simp)
    simpa only [follow,deriv_const',deriv_const,zero_mul,add_zero] using! hd
  refine ⟨h x hf,?_⟩
  have he : iteratedDeriv 2 (fun t => f (t,c)) =ᶠ[𝓝 x] (fun t => D (D f) (t,c)) := by
    filter_upwards [((continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (hf.eventually (by simp)))] with y hy
    exact h y hy
  rw [iteratedDeriv_succ (n := 2),he.deriv_eq]
  exact (derivative_D (smooth_D (smooth_D hf))).deriv

theorem contact (hf : ContDiffAt ℝ ω f (x,s x)) (hs : ContDiffAt ℝ ω s x)
    (he : follow f s =ᶠ[𝓝 x] 0) (hv : 0 < follow (DX f) s x)
    (h₀ : follow (D f) s x=0) (h₁ : deriv (follow (D f) s) x=0) :
    let k := fun t => f (t,s x)
    k x=0 ∧ deriv k x=0 ∧ iteratedDeriv 2 k x=0 ∧
      deriv (deriv (follow (D f) s)) x=iteratedDeriv 3 k x := by
  have ht := first hf hs he
  rw [h₀,zero_add] at ht
  have hs₁ := (mul_eq_zero.mp ht).resolve_right hv.ne'
  have h₂ : follow (D (D f)) s x=0 := by
    rw [(rate (smooth_D hf) hs).deriv,hs₁,zero_mul,add_zero] at h₁
    exact h₁
  have hu := second hf hs hs₁
  have hz : deriv (deriv (follow f s)) x=0 := by rw [he.deriv.deriv_eq];simp
  rw [hz,h₂,zero_add] at hu
  have hs₂ := (mul_eq_zero.mp hu.symm).resolve_right hv.ne'
  refine ⟨he.eq_of_nhds,(derivative_D hf).deriv.trans h₀,(frozen hf).1.trans h₂,?_⟩
  rw [second (smooth_D hf) hs hs₁,hs₂,zero_mul,add_zero,(frozen hf).2]
  rfl

end
end FourCycles.Flight.Implicit
