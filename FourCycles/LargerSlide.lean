module

public import FourCycles.LargerFace
public import FourCycles.ZoomChart

@[expose] public section

/-! # Sliding the exterior section toward the upper saddle -/

namespace FourCycles.DoubleParams.TopSaddle
open Set Filter Slide Response Cubic.Ordinary
open scoped Topology ContDiff
noncomputable section

def panelPath (p : DoubleParams) (J : ℝ) := SaddleEnd.path p.chart J (A p J) (B p J)

variable {p : DoubleParams} {J m x t : ℝ}

theorem before (h : m < J) : panelPath p J m=rescale (graph (side p m)).path (J-m) := by
  rw [panelPath,SaddleEnd.path,ite_eq_right h.ne]

theorem finish (p : DoubleParams) (J : ℝ) :
    panelPath p J J=(graph (LinearSaddle.side (A p J) (B p J))).path := by
  rw [panelPath,SaddleEnd.path,ite_eq_left rfl]

theorem shape (p : DoubleParams) (m : ℝ) : Shape (side p) m :=
  ⟨analyticAt_const,analyticAt_const,analyticAt_id,fun _ _ => analyticAt_const,
    Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

variable (h : TopSaddle p J)
include h

theorem unit (hm : m ∈ Ico p.K J) (ht : 0 < t) : Unit (target (graph (side p m)).path (J-m)) t := by
  have hs : Panel (fun q => (graph (side p q)).path) {m} (J-m) := by
    refine ⟨?_,?_,?_⟩
    · rintro u rfl; exact h.face hm
    · rintro u rfl x hx
      exact germ_of_analytic ((shape _ _).coordinates (h.active hm hx)).1
    rintro u rfl x hx
    exact germ_of_analytic ((shape _ _).coordinates (h.active hm hx)).2
  exact hs.unit (mem_singleton _) ht

theorem interval (hm : m ∈ Icc p.K J) : Face (panelPath p J m) 1 := by
  rcases hm.2.lt_or_eq with hv|rfl
  · rw [before hv]
    exact (h.face ⟨hm.1,hv⟩).rescaled (sub_pos.mpr hv)
  rw [finish]
  exact LinearSaddle.face h.damp h.restoring

theorem regular_slide (hm : m ∈ Ico p.K J) (hx : x ∈ Ioo 0 1) :
    AnalyticAt ℝ (fun q : Plane => (panelPath p J q.1).t q.2) (m,x) ∧
    AnalyticAt ℝ (fun q : Plane => (panelPath p J q.1).z q.2) (m,x) := by
  obtain ⟨ht,hz⟩ := (shape p m).coordinates (h.active hm (mul_unit (sub_pos.mpr hm.2) hx))
  have hg : ContDiffAt ℝ ω (fun q : Plane => (q.1,(J-q.1)*q.2)) (m,x) :=
    contDiffAt_fst.prodMk ((contDiffAt_const.sub contDiffAt_fst).mul contDiffAt_snd)
  have hv : ∀ᶠ q : Plane in 𝓝 (m,x), q.1 < J := continuousAt_fst.eventually_lt continuousAt_const hm.2
  refine ⟨(ht.contDiffAt.comp (m,x) hg).analyticAt.congr ?_,(hz.contDiffAt.comp (m,x) hg).analyticAt.congr ?_⟩
  all_goals filter_upwards [hv] with q hq; rw [before hq];rfl

theorem progress (q : Panel (panelPath p J) (Icc p.K J) 1) : Slide.progress (panelPath p J) 1 p.K J := by
  intro m hm t ht
  let x := select (panelPath p J m) 1 t
  have hx : x ∈ Ioo 0 1 := (q.ok m (Ico_subset_Icc_self hm)).in_range ht
  have hk := sub_pos.mpr hm.2
  let a := (J-m)*x
  have ha : a ∈ Ioo 0 (J-m) := mul_unit hk hx
  let b := fun u => (a-(u-m))/(J-u)
  have hb : DifferentiableAt ℝ b m := by unfold b;fun_prop (disch := positivity)
  have he : b m=x := by unfold b a;rw [sub_self,sub_zero,mul_div_cancel_left₀ _ hk.ne']
  obtain ⟨hD,hZ⟩ := h.regular_slide hm hx
  apply q.opening hm ht (x := x) rfl hD hZ hb he
  obtain ⟨f,hf⟩ := h.folded hm ha rfl
  obtain ⟨h₁,h₂⟩ := h.start_signs hm
  have hu := ((h.active hm ha).moving_rate f hf h₁ h₂).2.2
  have proj (F : Slide.Path → ℝ → ℝ)
      (hF : ∀ p x k, F (rescale p k) x=F p (k*x)) :
      deriv (fun u => F (panelPath p J u) (b u)) m =
        deriv (fun v => F (graph (move (side p m) v)).path (a-v)) 0 := by
    let g := fun v => F (graph (move (side p m) v)).path (a-v)
    have he : (fun u => F (panelPath p J u) (b u)) =ᶠ[𝓝 m] (fun u => g (u-m)) := by
      filter_upwards [eventually_lt_nhds hm.2] with u hu
      unfold g
      rw [before hu,hF,shift,show m+(u-m)=u by ring]
      change F _ ((J-u)*((a-(u-m))/(J-u)))=_
      rw [mul_div_cancel₀ _ (sub_pos.mpr hu).ne']
    rw [he.deriv_eq,deriv_comp_sub_const,sub_self]
  rw [proj Slide.Path.t (fun _ _ _ => rfl),proj Slide.Path.z (fun _ _ _ => rfl),before hm.2]
  exact hu

end
end FourCycles.DoubleParams.TopSaddle
