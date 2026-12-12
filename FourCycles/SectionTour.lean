module

public import FourCycles.ReturnFamily
public import FourCycles.Hamiltonian

@[expose] public section

/-!
# Affine sections through isolated orbits

The active-divergence hypothesis of the weighted determinant calculation
follows from isolation. We construct the smooth parameter-dependent
trajectory and hitting time from the local analytic flow.
-/

namespace FourCycles.Retention

open Filter Set
open scoped Topology

noncomputable section
namespace Section
variable {F : Field} {Γ : Orbit} (h : Section F Γ)

theorem hamiltonian_identity (hz : ∀ z, F.trace z = 0) :
    ∀ᶠ x in 𝓝 (0:ℝ), h.disp (Flow.coefficients F,x) = 0 := by
  let H := F.Hamiltonian ∘ h.B.point
  have hD (x : ℝ) : HasDerivAt H (wedge h.B.dir (F.eval (h.B.point x))) x :=
    hamiltonian_path hz (h.B.pointD x)
  have hd : Continuous (fun x => wedge h.B.dir (F.eval (h.B.point x))) := by
    dsimp only [Chart.point,wedge,Field.eval,Poly.eval]
    fun_prop
  have he : wedge h.B.dir (F.eval (h.B.point 0)) < 0 := by
    rw [h.B.point_zero,← h.vel]
    have hp := h.B.normal.trans_gt h.B.norm_pos
    unfold wedge at *
    linarith only [hp]
  obtain ⟨l,u,hm,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hd.continuousAt.eventually_lt_const he)
  have hh : StrictAntiOn H (Ioo l u) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo l u)
      (fun x _ => (hD x).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [(hD x).deriv]
    exact hv (interior_subset hx)
  have ht : Tendsto (fun x => (Flow.coefficients F,x)) (𝓝 (0:ℝ)) (𝓝 (origin F)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hl : ∀ᶠ p in 𝓝 (origin F), h.ret p ∈ Ioo l u :=
    h.analytic_ret.continuousAt.eventually_mem (by rw [h.ret_origin]; exact isOpen_Ioo.mem_nhds hm)
  filter_upwards [ht.eventually h.near_first,ht.eventually hl,isOpen_Ioo.mem_nhds hm]
    with x hf hmem hx
  obtain ⟨T,hT,z,ha,hb,hz',_⟩ := hf.2.2
  have hi := hamiltonian_const hz hT.le hz'
  rw [ha,hb] at hi
  exact sub_eq_zero.mpr (hh.injOn hmem hx hi.symm)

theorem active (hc : Γ ∈ F.cycles) : ∃ t ∈ Icc 0 h.T, F.trace (h.z t) ≠ 0 := by
  by_contra! he
  have hv : ∀ z ∈ Γ, F.trace z = 0 := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := h.image.symm.subset hz
    exact he _ ht
  have hz := h.hamiltonian_identity (divergence_all hc.1 hv)
  obtain ⟨_,hn,he⟩ := ((h.isolated hc).and (hz.filter_mono nhdsWithin_le_nhds)).exists
  exact hn he

end Section

theorem trace_zero_no_cycles {F : Field} (hz : ∀ z, F.trace z = 0) : F.cycles = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro Γ hc
  obtain ⟨h⟩ := section_exists hc.1
  obtain ⟨t,_,ht⟩ := h.active hc
  exact ht (hz _)

@[simp] theorem perturb_zero (F : Field) (a : Affine) : perturb F a 0 = F := by
  simp [perturb,Affine.perturb]

theorem perturb_smooth (F : Field) (a : Affine) :
    ContDiff ℝ ⊤ (fun t => Flow.coefficients (perturb F a t)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Flow.coefficients,perturb,Affine.perturb] <;> fun_prop

namespace Section
variable {F : Field} {Γ : Orbit} (h : Section F Γ)

def input (X : ℝ → Field) (p : ℝ × ℝ) : Input := (Flow.coefficients (X p.2),p.1)

def family (X : ℝ → Field) (p : ℝ × ℝ) := h.disp (input X p)

theorem smooth_input {X : ℝ → Field} (hc : ContDiff ℝ ⊤ (fun t => Flow.coefficients (X t))) :
    ContDiff ℝ ⊤ (input X) := (hc.comp contDiff_snd).prodMk contDiff_fst

theorem analytic_family {X : ℝ → Field} (hx : X 0 = F)
    (hc : ContDiff ℝ ⊤ (fun t => Flow.coefficients (X t))) :
    AnalyticAt ℝ (h.family X) (0,0) := by
  have hd := h.analytic_disp
  have he : input X (0,0) = origin F := by simp [input,hx,origin]
  rw [←he] at hd
  exact hd.comp (smooth_input hc).contDiffAt.analyticAt

private lemma input_zero (a : Affine) : input (perturb F a) (0,0) = origin F := by
  simp [input,origin]

private def sectArc (a : Affine) (q : ℝ × Plane) :=
  h.arc (input (perturb F a) q.2) q.1

private theorem arc_agrees (a : Affine) {t : ℝ} (ht : t ∈ Icc 0 h.T) :
    h.sectArc a (t,0,0) = h.z t := by
  simp only [sectArc,input_zero,h.arc_origin ht]

/-- Construct the trajectory family in the variational formula from the
quadratic field itself. -/
theorem smooth_tour (hc : Γ ∈ F.cycles) {K : Set Plane} (hK : Γ ⊆ K) (a : Affine) :
    ∃ q : SmoothTour F a K (h.family (perturb F a)) 0, 0 < q.normal := by
  let f := input (perturb F a)
  have he : f (0,0) = origin F := input_zero a
  have hf : ContDiff ℝ ⊤ f := smooth_input (perturb_smooth F a)
  have hlim : Tendsto f (𝓝 (0,0)) (𝓝 (origin F)) := he ▸ hf.continuous.continuousAt.tendsto
  have ht := h.analytic_time
  rw [←he] at ht
  have hu : ∀ t ∈ Icc 0 h.T, t ∈ Ioo (-h.flow.δ) (h.T+h.flow.δ) := by
    intro t ht; exact ⟨by linarith [ht.1,h.flow.pos],by linarith [ht.2,h.flow.pos]⟩
  let q : SmoothTour F a K (h.family (perturb F a)) 0 := {
    T := h.T
    period_pos := h.pos
    z := h.sectArc a
    sectionMap := h.B.point
    time := h.time ∘ f
    base := by simp [he,h.time_origin]
    dsec := (h.B.pointD 0).differentiableAt
    dtime := (ht.comp hf.contDiffAt.analyticAt).differentiableAt
    ddisp := (h.analytic_family (perturb_zero F a) (perturb_smooth F a)).differentiableAt
    start := (hlim.eventually h.near_regular).mono fun p hr => hr.1
    returns := by
      filter_upwards [hlim.eventually h.near_first] with p hp
      change h.arc (f p) (h.time (f p)) = h.B.point (p.1 + (h.ret (f p) - p.1))
      rw [add_sub_cancel]
      exact hp.2.1.symm
    bounds := by
      intro t ht
      rw [h.arc_agrees a ht]
      exact hK (h.image.subset ⟨t,ht,rfl⟩)
    smooth := by
      intro t ht
      have hs := (h.near_regular.self_of_nhds.2 _ (hu t ht)).1
      rw [←he] at hs
      have hv : ContDiff ℝ ⊤ (fun q : ℝ × Plane => (f q.2,q.1)) :=
        (hf.comp contDiff_snd).prodMk contDiff_fst
      have hs' := (hs.contDiffAt (n := 2)).comp (t, (0:ℝ), (0:ℝ)) (hv.of_le le_top).contDiffAt
      exact hs'
    ode := by
      intro t ht
      have hl : Tendsto (fun q : ℝ × Plane => f q.2) (𝓝 (t,0,0)) (𝓝 (origin F)) :=
        hlim.comp continuousAt_snd.tendsto
      have hr : ∀ᶠ q : ℝ × Plane in 𝓝 (t,0,0), q.1 ∈ Ioo (-h.flow.δ) (h.T+h.flow.δ) :=
        continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (hu _ ht))
      filter_upwards [hl.eventually h.near_regular,hr] with p hp hv
      exact (hp.2 _ hv).2
    active := by
      obtain ⟨t,ht,hn⟩ := h.active hc
      exact ⟨t,ht,by rwa [h.arc_agrees a ht]⟩
  }
  refine ⟨q,?_⟩
  change 0 < wedge (F.eval (h.sectArc a (0,0,0))) (deriv h.B.point 0)
  rw [h.arc_agrees a ⟨le_rfl,h.pos.le⟩,h.start,←h.vel,(h.B.pointD 0).deriv,h.B.normal]
  exact h.B.norm_pos

theorem cycle_positive (hc : Γ ∈ F.cycles) :
    0 < deriv (h.P (Flow.coefficients F)) 0 := by
  let a := Affine.const 0
  obtain ⟨q,hq⟩ := h.smooth_tour hc (Subset.refl Γ) a
  have he : slice (h.family (perturb F a)) 0 = h.P (Flow.coefficients F) - id := by
    ext t
    simp only [slice,family,input,disp,perturb_zero,Pi.sub_apply,id_eq,P]
  have hz : h.family (perturb F a) (0,0) = 0 := by
    rw [family,input_zero,h.disp_origin]
  have hd : DifferentiableAt ℝ (h.P (Flow.coefficients F)) 0 :=
    ((show AnalyticAt ℝ h.ret (Flow.coefficients F,0) from h.analytic_ret).comp
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hm := q.multiplier hz hq.ne'
  rw [he,deriv_sub hd differentiableAt_id,deriv_id,add_sub_cancel] at hm
  exact pos_of_mul_pos_right (hm.symm ▸ zero_lt_one) (Real.exp_pos _).le

end Section

end
end FourCycles.Retention
