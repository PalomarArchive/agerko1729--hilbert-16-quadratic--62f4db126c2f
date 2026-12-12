module

public import FourCycles.ZeroTrace

@[expose] public section

/-! # Analytic displacement through signed radius zero -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {F : Field} {a : Plane}

theorem signed_unique (L : Loop F) (hT : F.T (1,0) = 0)
    (he : F.eval a = 0) (hm : Surrounds (range L.z) a)
    {x y : ℝ} (hxy : 0 < x*y)
    (hx : launch a x ∈ range L.z) (hy : launch a y ∈ range L.z) : x = y := by
  let B := Perko.Chart.frame
  obtain ⟨s⟩ := B.nonempty_span L hT
  have h (r : ℝ) : B.y (F.eval (launch a r)) = F.rotation a B.v * r := by
    have hd := B.normal_eq F (p := launch a r) (q := a) (by simp [B])
    have hn : F.T B.v = 0 := hT
    rw [hn] at hd
    simpa [he,B] using hd
  have hn := right_ne_zero_of_mul (good_rotation (enclosed_good hm he) B.nonzero).ne'
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have hu' : B.y (L.z u) = B.y (L.z v) := by simp [B,hu,hv]
  have hp : 0 < B.y (F.eval (L.z u)) * B.y (F.eval (L.z v)) := by
    rw [hu,hv,h,h,mul_mul_mul_comm,← pow_two]
    exact mul_pos (sq_pos_of_ne_zero hn) hxy
  exact launch_injective a (hu.symm.trans ((s.same_side hu' hp).trans hv))

def origin (F : Field) (a : Plane) : Flow.Data × ℝ := ((Flow.coefficients F,a),0)
def startData (w : Flow.Data × ℝ) : Flow.Data := (zoomCoeff w,(1,0))
theorem start_smooth : ContDiff ℝ ω startData := zoom_smooth.prodMk contDiff_const

abbrev Signed (F : Field) (a : Plane) := Flow.SectionFlow (Flow.coefficients (zoom F a 0))
  (spin F a (1,0)) (turnTime F a) Rotation.ray

namespace Signed
variable (H : Signed F a)

def timeOf (w : Flow.Data × ℝ) := H.time (startData w)
def path (w : Flow.Data × ℝ) (t : ℝ) := H.flow (startData w,t)
def endOf (w : Flow.Data × ℝ) := path H w (timeOf H w)
def gap (w : Flow.Data × ℝ) := (endOf H w).1 - 1

theorem init : startData (origin F a) = (Flow.coefficients (zoom F a 0),spin F a (1,0) 0) := by
  simp [startData,origin,zoomCoeff]

theorem time_base : timeOf H (origin F a) = turnTime F a := by rw [timeOf,init,H.time_eq]

theorem base {t : ℝ} (ht : t ∈ Icc 0 (turnTime F a)) :
    path H (origin F a) t = spin F a (1,0) t := by rw [path,init,H.agrees t ht]

theorem end_base (hz : ZeroTrace F a) : endOf H (origin F a) = (1,0) := by
  rw [endOf,time_base,base H (right_mem_Icc.mpr hz.Tpos.le),hz.stop]

theorem time_analytic : AnalyticAt ℝ (timeOf H) (origin F a) := by
  have hh := H.analytic_time
  rw [← init] at hh
  exact hh.comp start_smooth.contDiffAt.analyticAt

theorem end_analytic : AnalyticAt ℝ (endOf H) (origin F a) := by
  have hh := H.analytic_end
  rw [← init] at hh
  exact hh.comp start_smooth.contDiffAt.analyticAt

theorem gap_analytic : AnalyticAt ℝ (gap H) (origin F a) :=
  (analyticAt_fst.comp (end_analytic H)).sub analyticAt_const

theorem path_analytic (t : ℝ) (ht : t ∈ Ioo (-H.δ) (turnTime F a+H.δ)) :
    AnalyticAt ℝ (fun p : (Flow.Data × ℝ) × ℝ => path H p.1 p.2) (origin F a,t) := by
  have hh := ((mem_of_mem_nhds H.regular).2 t ht).1
  rw [← init] at hh
  let f (w : (Flow.Data × ℝ) × ℝ) := (startData w.1,w.2)
  have hf : ContDiff ℝ ω f := (start_smooth.comp contDiff_fst).prodMk contDiff_snd
  change AnalyticAt ℝ H.flow (f (origin F a,t)) at hh
  exact hh.comp hf.contDiffAt.analyticAt

theorem nearby (h : ZeroTrace F a) : ∀ᶠ w in 𝓝 (origin F a),
    0 < timeOf H w ∧ timeOf H w < turnTime F a + H.δ/2 ∧
    endOf H w ∈ Rotation.ray ∧ path H w 0 = (1,0) ∧
    (zoom (Flow.field w.1.1) w.1.2 w.2).ArcODE (path H w) 0 (timeOf H w) := by
  have he := H.first.and H.regular
  rw [← init] at he
  have ht := (time_analytic H).continuousAt
  have hp : 0 < timeOf H (origin F a) := by rw [time_base]; exact h.Tpos
  have hl : timeOf H (origin F a) < turnTime F a + H.δ/2 := by rw [time_base]; linarith [H.pos]
  filter_upwards [start_smooth.continuous.continuousAt.eventually he,
    continuousAt_const.eventually_lt ht hp,ht.eventually_lt continuousAt_const hl] with w hw hw₁ hw₂
  exact ⟨hw₁,hw₂,(hw.1 ⟨zero_lt_one,rfl⟩).1,hw.2.1,
    fun t ht => (hw.2.2 t ⟨by linarith [H.pos,ht.1],by linarith [H.pos,ht.2]⟩).2⟩

theorem uniform_small (h : ZeroTrace F a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (origin F a), ∀ t ∈ Icc 0 (timeOf H w), ‖w.2 • path H w t‖ < ε := by
  have hh : ∀ᶠ w in 𝓝 (origin F a), ∀ t ∈ Icc 0 (turnTime F a+H.δ/2),
      ‖w.2 • path H w t‖ < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc := (path_analytic H t ⟨by linarith [H.pos,ht.1],by linarith [H.pos,ht.2]⟩).continuousAt
    exact (continuousAt_fst.snd.smul hc).norm.eventually_lt continuousAt_const
      (by simpa [origin] using hε)
  filter_upwards [hh,nearby H h] with w hw hw' t ht
  exact hw t ⟨ht.1,ht.2.trans hw'.2.1.le⟩

theorem orbit (h : ZeroTrace F a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (origin F a), ∀ Γ, (Flow.field w.1.1).PeriodicOrbit Γ →
      (Flow.field w.1.1).T (1,0) = 0 → (Flow.field w.1.1).eval w.1.2 = 0 →
      Surrounds Γ w.1.2 → launch w.1.2 w.2 ∈ Γ →
      gap H w = 0 ∧ Γ ⊆ Metric.ball w.1.2 ε := by
  filter_upwards [nearby H h,uniform_small H h hε] with w hw hbound Γ hΓ hor heq hs hmem
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,rfl⟩ := hΓ
  let L : Loop (Flow.field w.1.1) := ⟨z,hz,hm,T,hT,hper⟩
  obtain ⟨hu,_,⟨hx,hy⟩,hstart,hode⟩ := hw
  let f (t : ℝ) := w.1.2 + w.2 • path H w t
  have hin : f 0 = launch w.1.2 w.2 := by simp [f,hstart,launch]
  have hout : f (timeOf H w) = launch w.1.2 (w.2 * (endOf H w).1) := by
    change w.1.2 + w.2 • endOf H w = _
    ext <;> simp [hy]
  have hf : (Flow.field w.1.1).ArcODE f 0 (timeOf H w) :=
    fun t ht => zoom_ode heq (hode t ht)
  have hr : w.2 ≠ 0 := by
    intro hn
    rw [hn,show launch w.1.2 0 = w.1.2 by ext <;> simp] at hmem
    exact hs.1 hmem
  have hm' : launch w.1.2 (w.2 * (endOf H w).1) ∈ range z := by
    rw [← hout]
    exact (L.arc_iff hf (right_mem_Icc.mpr hu.le)).mpr (hin.symm ▸ hmem)
  have hp : 0 < w.2 * (w.2 * (endOf H w).1) := by
    rw [← mul_assoc,← pow_two]
    exact mul_pos (sq_pos_of_ne_zero hr) hx
  have hh := signed_unique L hor heq hs hp hmem hm'
  have hy' : (endOf H w).1 = 1 := mul_left_cancel₀ hr (by simpa using hh.symm)
  refine ⟨sub_eq_zero.mpr hy',?_⟩
  obtain ⟨v,hv⟩ := hmem
  have hn : ∀ t ∈ Icc 0 (timeOf H w), z (t+v) = f t :=
    Field.segment_unique (fun t _ => hz.shift v t) hf (by simpa [hin])
  have he' : z (timeOf H w+v) = z v := by
    rw [hn _ (right_mem_Icc.mpr hu.le),hout,← hh,hv]
  have hp' : Function.Periodic z (timeOf H w) := by
    have hd := L.period_of_hit he'
    rwa [add_sub_cancel_right] at hd
  rw [← hp'.image_Icc hu v]
  rintro _ ⟨t,ht,rfl⟩
  have ht' : t-v ∈ Icc 0 (timeOf H w) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have he'' := hn (t-v) ht'
  rw [sub_add_cancel] at he''
  rw [he'']
  simpa [f,dist_eq_norm] using hbound (t-v) ht'

end Signed


end
end FourCycles.Confinement
