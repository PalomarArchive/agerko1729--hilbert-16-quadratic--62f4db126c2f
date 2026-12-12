module

public import FourCycles.OrderedFour
public import FourCycles.Section

@[expose] public section

/-! # A regular physical section family in the horizontal sink chart -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology ContDiff
noncomputable section

theorem hyperbolic_cycle {F : Field} {Γ : Orbit} (h : F.hyperbolic Γ) : Γ ∈ F.cycles := by
  have hp : F.PeriodicOrbit Γ := by obtain ⟨P,r,hr,_⟩ := h; exact hr.periodic
  obtain ⟨s,hs⟩ := Retention.section_hyperbolic h
  have hn := s.near_cycle isOpen_univ (subset_univ _) (s.positive hp)
  obtain ⟨C,hC,_,_,hsec⟩ := (mem_of_mem_nhds hn) s.disp_origin hs
  have hm : s.B.pt ∈ C := by
    have he : s.B.point 0 ∈ C ∩ s.B.sectionSet s.d := hsec.symm ▸ mem_singleton _
    simpa [s.B.point_zero] using he.1
  exact hC.1.eq_of_mem hp hm s.pt_mem ▸ hC

theorem regular_section {p : Params} {a : Plane} {L R : ℝ}
    (h : p.field.attractingFocus a) (ha : 0 < a.2) (hr : ∀ x ∈ Icc L R, HasRay p.field a x) :
    Nonempty (RegularSection p (delta p.field a) L R) := by
  classical
  let D := delta p.field a
  have he : D + id = rayReturn p.field a := funext fun x => sub_add_cancel _ _
  have hΓ (x : ℝ) : ∃ Γ : Orbit, Restoration.ZeroAt D L R x →
      Γ ∩ markRay a = {launch a x} ∧ ReturnAt p.field Γ (D+id) x := by
    by_cases hz : Restoration.ZeroAt D L R x
    · obtain ⟨Γ,hi,hh⟩ := (hr x (Ioo_subset_Icc_self hz.1)).orbit h.1.1 (sub_eq_zero.mp hz.2)
      exact ⟨Γ,fun _ => ⟨hi,he.symm ▸ hh⟩⟩
    · exact ⟨∅,fun hx => (hz hx).elim⟩
  choose Γ hh using hΓ
  have mem (r : ℝ) (hz : Restoration.ZeroAt D L R r) : launch a r ∈ Γ r :=
    (show launch a r ∈ Γ r ∩ markRay a from (hh r hz).1.symm ▸ mem_singleton _).1
  have inside (r : ℝ) (hz : Restoration.ZeroAt D L R r) :=
    periodic_inside (hh r hz).2.periodic h.1 (horiz p) (mem r hz)
  refine ⟨a,ha,h,Γ,fun r hz => upper_orbit (hh r hz).2.periodic (inside r hz) h.1.1 ha,
    inside,fun r hz => (hh r hz).2,?_,?_⟩
  · intro r hz hn
    apply hyperbolic_cycle
    refine ⟨_,r,(hh r hz).2,?_⟩
    rw [he]
    rwa [delta_eq (hr _ (Ioo_subset_Icc_self hz.1)) h.1.1,sub_ne_zero] at hn
  · intro x hx y hy eq
    have hi := (hh x hx).1
    rw [eq,(hh y hy).1] at hi
    exact launch_injective _ (singleton_injective hi.symm)

theorem analytic_vary (p : Params) :
    ContDiff ℝ ω (fun u : Plane => Flow.coefficients (p.vary u).field) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Params.field,Params.vary,Flow.coefficients] <;> fun_prop

theorem sink_near {F : Field} {a : Plane} (ha : F.attractingFocus a) (hp : 0 < a.2) :
    ∀ᶠ w : Flow.Data in 𝓝 (Flow.coefficients F,a), (Flow.field w.1).eval w.2 = 0 →
      (Flow.field w.1).attractingFocus w.2 ∧ 0 < w.2.2 := by
  have ht : Continuous (fun w : Flow.Data => (Flow.field w.1).trace w.2) := by
    unfold Flow.field Field.trace Poly.dx Poly.dy
    fun_prop
  have hd : Continuous (fun w : Flow.Data => 4*(Flow.field w.1).det w.2) := by
    unfold Flow.field Field.det Poly.dx Poly.dy
    fun_prop
  filter_upwards [ht.continuousAt.eventually_lt continuousAt_const ha.2,
    (ht.continuousAt.pow 2).eventually_lt hd.continuousAt ha.1.2,
    continuousAt_const.eventually_lt continuousAt_snd.snd hp] with w ht hd hy he
  exact ⟨⟨⟨he,hd⟩,ht⟩,hy⟩

/-- Analytic continuation in the two deformation parameters of Lemma 5.12. -/
theorem analytic_mark {p : Params} (hp : Bounds p) {b : Plane}
    (hy : 0 < b.2) (hs : b ∈ p.field.good) :
    ∃ a : Plane → Plane, a 0 = b ∧ AnalyticAt ℝ a 0 ∧
      ∀ᶠ u in 𝓝 0, (p.vary u).field.eval (a u) = 0 := by
  obtain ⟨_,he,hR⟩ := equilibrium_form p hp hy.le hs.1
  have hq : 1+2*p.q ≠ 0 := by linarith [hp.1.1]
  let f (w : Plane × ℝ) := (p.vary w.1).R w.2
  have hx : ContDiffAt ℝ ω (fun w : Plane × ℝ => (p.vary w.1).xNull w.2) (0,b.2) := by
    unfold Params.xNull Params.vary
    fun_prop (disch := exact mul_ne_zero hq hy.ne')
  have hc : ContDiffAt ℝ ω f (0,b.2) := by
    unfold f Params.R
    simp only [Params.vary] at hx ⊢
    fun_prop
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hz : fderiv ℝ f (0,b.2) (0,1) ≠ 0 := by
    have hh := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt b.2
      ((hasDerivAt_const b.2 (0:Plane)).prodMk (hasDerivAt_id b.2))
    have heq : fderiv ℝ f (0,b.2) (0,1) = slope p b.2 := by
      have ht : HasDerivAt p.R (fderiv ℝ f (0,b.2) (0,1)) b.2 := by
        simpa [Function.comp_def,f] using hh
      exact ht.unique (slope_deriv p hy.ne')
    rw [heq]
    have hd := good_det hs
    rw [he,det_eq p hy.ne'] at hd
    exact right_ne_zero_of_mul hd.ne'
  have hi : (fderiv ℝ f (0,b.2) ∘L .inr ℝ Plane ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hz),?_⟩
    ext
    simp
  let Y := hc.implicitFunction hn hi
  have h₀ : Y 0 = b.2 := hc.implicitFunction_apply_self hn hi
  have haY : AnalyticAt ℝ Y 0 := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  let a (u : Plane) := ((p.vary u).xNull (Y u),Y u)
  have ha₀ : a 0 = b := by simp only [a,Params.vary_zero,h₀]; exact he.symm
  have ha : AnalyticAt ℝ a 0 := by
    rw [← h₀] at hx
    exact (hx.analyticAt.comp (f := fun u => (u,Y u)) (x := 0)
      (analyticAt_id.prod haY)).prod haY
  refine ⟨a,ha₀,ha,?_⟩
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,
    haY.continuousAt.eventually_ne (h₀.trans_ne hy.ne')] with u hh hy'
  have heq : (p.vary u).R (Y u) = 0 := by
    change (p.vary u).R (Y u) = (p.vary 0).R b.2 at hh
    simpa [hR] using hh
  change (p.vary u).field.eval ((p.vary u).xNull (Y u),Y u) = 0
  rw [Params.field_nullcline _ hy',heq]
  rfl

theorem analytic_sink {p : Params} (hp : Bounds p) {b : Plane}
    (hy : 0 < b.2) (hs : p.field.attractingFocus b) :
    ∃ a : Plane → Plane, a 0 = b ∧ AnalyticAt ℝ a 0 ∧
      ∀ᶠ u in 𝓝 0, (p.vary u).field.attractingFocus (a u) ∧ 0 < (a u).2 := by
  obtain ⟨a,ha₀,ha,he⟩ := analytic_mark hp hy hs.1
  have ht : Tendsto (fun u => (Flow.coefficients (p.vary u).field,a u)) (𝓝 0)
      (𝓝 (Flow.coefficients p.field,b)) := by
    simpa [ha₀] using ((analytic_vary p).continuous.continuousAt.prodMk ha.continuousAt).tendsto
  refine ⟨a,ha₀,ha,?_⟩
  filter_upwards [ht.eventually (sink_near hs hy),he] with u hu he
  exact hu he


end
end FourCycles.Confinement
