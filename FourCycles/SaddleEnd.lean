module

public import FourCycles.ZoomTube

@[expose] public section

/-!
# Joint regularity at a moving saddle section

Both the speed ratio and the duration are invariant under
common rescaling of the two energies. These observables
therefore extend analytically through the stationary saddle.
-/
namespace FourCycles.Slide.SaddleEnd
open Set Filter
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {J A B k l x m r s : ℝ}

private theorem branch_d {f : ℝ → ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    deriv (branch f r s) x = (r/s^2)*deriv f (r*x) := by
  have h : HasDerivAt (fun t : ℝ => r*t) r x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
  by_cases hf : DifferentiableAt ℝ f (r*x)
  · have he : HasDerivAt (branch f r s) (deriv f (r*x)*r/s^2) x :=
      (hf.hasDerivAt.comp x h).div_const _
    rw [he.deriv]; ring
  have hg : ¬DifferentiableAt ℝ (branch f r s) x := by
    intro hd
    have he : f=fun y => branch f r s (y/r)*s^2 := by
      funext y
      rw [branch,mul_div_cancel₀ _ hr,div_mul_cancel₀ _ (pow_ne_zero _ hs)]
    have hu : DifferentiableAt ℝ (branch f r s) (r*x/r) := by rwa [mul_div_cancel_left₀ _ hr]
    apply hf
    rw [he]
    exact (hu.comp (f := fun y => y/r) (r*x) (differentiableAt_id.div_const r)).mul_const _
  rw [deriv_zero_of_not_differentiableAt hf,deriv_zero_of_not_differentiableAt hg,mul_zero]

private theorem branch_speed (f : ℝ → ℝ) (r s x : ℝ) :
    speed (branch f r s x) = |s⁻¹| *speed (f (r*x)) := by
  unfold branch speed
  rw [show 2*(f (r*x)/s^2)=(s⁻¹)^2*(2*f (r*x)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem readings (hm : 0 < m) (x : ℝ) :
    (bundle c J A B m).path.t x=(path c J A B m).t x ∧
    (bundle c J A B m).path.z x=(path c J A B m).z x := by
  by_cases he : m=J
  · simp [path,bundle,he]
  rw [path,bundle,ite_eq_right he,ite_eq_right he]
  let g := graph (original c m)
  let r := J-m
  let s := factor c J m
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have hs : s ≠ 0 := factor_ne hm he
  constructor
  · change -Real.log (deriv (branch g.N r s) x/deriv (branch g.E r s) x)=_
    rw [branch_d hr hs,branch_d hr hs,mul_div_mul_left _ _ (div_ne_zero hr (pow_ne_zero _ hs))]
    rfl
  change Response.z (speed (branch g.E r s x)) (speed (branch g.N r s x))=_
  rw [branch_speed,branch_speed,Response.z,←mul_sub,←mul_add,
    mul_div_mul_left _ _ (abs_ne_zero.mpr (inv_ne_zero hs))]
  rfl

theorem coordinates (hJ : 0 < J) (hz : c.R J=0) (hA : 0 < A) (hB : 0 < B)
    (ha : A= -c.damping J) (hb : B=J*deriv c.R J) (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℝ (fun q : Plane => (path c J A B q.1).t q.2) (J,x) ∧
      AnalyticAt ℝ (fun q : Plane => (path c J A B q.1).z q.2) (J,x) := by
  have h : Limit c J A B := ⟨hJ,hz,hA,hB,ha,hb⟩
  obtain ⟨hu,hv⟩ := h.energies hx
  let v := LinearSaddle.active hA hB hx
  have he : bundle c J A B J=graph (LinearSaddle.side A B) := ite_eq_left rfl
  have h₀ := v.datum.arc.n_pos
  have h₁ := h₀.trans v.datum.arc.p_gt
  have hE : 0 < (bundle c J A B J).E x := by rw [he,v.datum.arc.launch]; positivity
  have hN : 0 < (bundle c J A B J).N x := by rw [he,←v.index.M_eq,v.datum.arc.terminal]; positivity
  have hr : (bundle c J A B J).Regular x := by rw [he]; exact v.regular
  obtain ⟨ht,hz⟩ := Graph.coordinates (g := bundle c J A B) hr hE hN hu hv
  have hp : ∀ᶠ q : Plane in 𝓝 (J,x), 0 < q.1 :=
    (continuousAt_fst : ContinuousAt Prod.fst (J,x)).eventually_const_lt hJ
  exact ⟨ht.congr (hp.mono fun _ h => (readings h _).1),
    hz.congr (hp.mono fun _ h => (readings h _).2)⟩

end
end FourCycles.Slide.SaddleEnd
