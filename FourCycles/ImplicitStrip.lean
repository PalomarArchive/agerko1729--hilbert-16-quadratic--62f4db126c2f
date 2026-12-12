module

public import FourCycles.ImplicitGap
public import FourCycles.StripPersistence

@[expose] public section

/-!
# Moving an implicit comparison along a strip

The displacement depends on deformation, trial and intercept.
The fitted intercept cancels it. The gap always differentiates
in the trial *before* substituting the fitted intercept.
-/
namespace FourCycles.Flight.Implicit
open Set Filter Response
open scoped Topology ContDiff
noncomputable section

abbrev Joint := Plane × ℝ → ℝ
def cut (f : Joint) (t : ℝ) (q : Plane) := f ((t,q.1),q.2)
def horizontal (f : Joint) (p : Plane × ℝ) := fderiv ℝ f p ((0,1),0)
def gap (f : Joint) (s : Family) (t x : ℝ) := horizontal f ((t,x),s (t,x))

structure Trial (f : Joint) (s : Family) (p : Plane) : Prop where
  reg : ContDiffAt ℝ ω f (p,s p)
  fit : ContDiffAt ℝ ω s p
  matchEq : ∀ᶠ q in 𝓝 p, f (q,s q)=0
  positive : 0 < deriv (fun u => f (p,u)) (s p)

variable {f : Joint} {s : Family} {t x c : ℝ}

theorem direction (h : ContDiffAt ℝ ω f ((t,x),c)) :
    HasDerivAt (fun u => f ((t,u),c)) (horizontal f ((t,x),c)) x :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    (((hasDerivAt_const x t).prodMk (hasDerivAt_id' x)).prodMk (hasDerivAt_const x c))

theorem section_smooth (h : ContDiffAt ℝ ω f ((t,x),c)) :
    ContDiffAt ℝ ω (cut f t) (x,c) :=
  h.comp (x,c) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

theorem smooth_horizontal {q : Plane × ℝ} (h : ContDiffAt ℝ ω f q) :
    ContDiffAt ℝ ω (horizontal f) q := (h.fderiv_right le_top).clm_apply contDiffAt_const

namespace Trial
variable (v : Trial f s (t,x))
include v

theorem row : ContDiffAt ℝ ω (fun a => s (t,a)) x := v.fit.comp x (contDiffAt_const.prodMk contDiffAt_id)
theorem smoothGap : ContDiffAt ℝ ω (Function.uncurry (gap f s)) (t,x) :=
  (smooth_horizontal v.reg).comp (t,x) (contDiffAt_id.prodMk v.fit)

theorem equal : gap f s t =ᶠ[𝓝 x] follow (D (cut f t)) (fun a => s (t,a)) := by
  have h : ContinuousAt (fun y => ((t,y),s (t,y))) x :=
    (continuousAt_const.prodMk continuousAt_id).prodMk v.row.continuousAt
  filter_upwards [h.tendsto.eventually (v.reg.eventually (by simp))] with y hy
  exact (direction hy).unique (derivative_D (section_smooth hy))

theorem zero : follow (cut f t) (fun a => s (t,a)) =ᶠ[𝓝 x] 0 :=
  (continuousAt_const.prodMk continuousAt_id).tendsto.eventually v.matchEq

theorem up : 0 < follow (DX (cut f t)) (fun a => s (t,a)) x :=
  v.positive.trans_eq (derivative_DX (section_smooth v.reg)).deriv

theorem ratio : gap f s t x + deriv (fun a => s (t,a)) x *
    follow (DX (cut f t)) (fun a => s (t,a)) x = 0 := by
  rw [v.equal.eq_of_nhds]
  exact first (section_smooth v.reg) v.row v.zero

theorem jet (h₀ : gap f s t x=0) (h₁ : deriv (gap f s t) x=0) :
    let k := fun y => f ((t,y),s (t,x))
    k x=0 ∧ deriv k x=0 ∧ iteratedDeriv 2 k x=0 ∧ deriv (deriv (gap f s t)) x=iteratedDeriv 3 k x := by
  rw [v.equal.eq_of_nhds] at h₀
  rw [v.equal.deriv_eq] at h₁
  rw [v.equal.deriv.deriv_eq]
  exact contact (section_smooth v.reg) v.row v.zero v.up h₀ h₁

end Trial

theorem partials {u : Strip.Profile} (h : ContDiffAt ℝ ω (Function.uncurry u) (t,x)) :
    ContinuousAt (fun q : Plane => deriv (u q.1) q.2) (t,x) ∧
    ContinuousAt (fun q : Plane => deriv (deriv (u q.1)) q.2) (t,x) := by
  have one {u : Strip.Profile} {p : Plane} (h : ContDiffAt ℝ ω (Function.uncurry u) p) :
      ContDiffAt ℝ ω (fun q : Plane => deriv (u q.1) q.2) p := by
    apply (smooth_DX h).congr_of_eventuallyEq
    filter_upwards [h.eventually (by simp)] with q hq
    exact (derivative_DX hq).deriv
  exact ⟨(one h).continuousAt,(one (u := fun t => deriv (u t)) (one h)).continuousAt⟩

theorem regular {l r : ℝ} (hv : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, Trial f s (t,x))
    (h : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc l r, let k := fun y => f ((t,y),s (t,x))
      deriv k x=0 → iteratedDeriv 2 k x=0 → 0 < iteratedDeriv 3 k x) :
    Strip.Regular (gap f s) 0 1 l r := by
  refine ⟨fun t ht x hx => (hv t ht x hx).smoothGap.continuousAt,
    fun t ht x hx _ => (partials (hv t ht x hx).smoothGap).1,?_⟩
  intro t ht x hx h₀ h₁
  obtain ⟨_,h₂,h₃,h₄⟩ := (hv t ht x hx).jet h₀ h₁
  exact ⟨(partials (hv t ht x hx).smoothGap).2,(h t ht x hx h₂ h₃).trans_eq h₄.symm⟩

end
end FourCycles.Flight.Implicit
