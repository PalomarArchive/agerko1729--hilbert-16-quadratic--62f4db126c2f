module

public import FourCycles.ChartIsolation

@[expose] public section

/-!
# Varying the coefficients and the point on a straight return section

Zeros near the base point are genuine periodic orbits, staying inside
any prescribed open neighborhood of the original orbit. A simple zero
with positive multiplier gives a hyperbolic limit cycle.
-/

namespace FourCycles.Retention

open Set Filter
open scoped Topology

noncomputable section

namespace Section

variable {F : Field} {Γ : Orbit} (h : Section F Γ)

abbrev Input := Flow.Coeff × ℝ
def origin (F : Field) : Input := (Flow.coefficients F,0)

def label (p : Input) : Flow.Data := (p.1,h.B.point p.2)
def arc (p : Input) (t : ℝ) : Plane := h.flow.flow (h.label p,t)
def time (p : Input) := h.flow.time (h.label p)
def ret (p : Input) := h.B.coord (h.arc p (h.time p))
def disp (p : Input) := h.ret p - p.2
def P (c : Flow.Coeff) (x : ℝ) := h.ret (c,x)

theorem label_origin : h.label (origin F) = (Flow.coefficients F,h.z 0) := by
  simp [label,origin,h.start]

theorem smooth_label : ContDiff ℝ ⊤ h.label :=
  contDiff_fst.prodMk (h.B.smooth_point.comp contDiff_snd)

theorem label_lim : Tendsto h.label (𝓝 (origin F)) (𝓝 (Flow.coefficients F,h.z 0)) := by
  rw [←h.label_origin]
  exact h.smooth_label.continuous.continuousAt

theorem arc_origin {t : ℝ} (ht : t ∈ Icc 0 h.T) : h.arc (origin F) t = h.z t := by
  rw [arc,h.label_origin,h.flow.agrees t ht]

theorem time_origin : h.time (origin F) = h.T := by rw [time,h.label_origin,h.flow.time_eq]

theorem ret_origin : h.ret (origin F) = 0 := by
  rw [ret,h.time_origin,h.arc_origin ⟨h.pos.le,le_rfl⟩,h.stop,h.B.coord_pt]

theorem disp_origin : h.disp (origin F) = 0 := by rw [disp,h.ret_origin]; exact sub_self 0

theorem analytic_time : AnalyticAt ℝ h.time (origin F) := by
  have hh := h.flow.analytic_time
  rw [←h.label_origin] at hh
  exact hh.comp h.smooth_label.contDiffAt.analyticAt

theorem analytic_ret : AnalyticAt ℝ h.ret (origin F) := by
  have hh := h.flow.analytic_end
  rw [←h.label_origin] at hh
  exact h.B.smooth_coord.contDiffAt.analyticAt.comp
    (hh.comp h.smooth_label.contDiffAt.analyticAt)

theorem analytic_disp : AnalyticAt ℝ h.disp (origin F) :=
  h.analytic_ret.sub analyticAt_snd

def Regular (p : Input) : Prop :=
  h.arc p 0 = h.B.point p.2 ∧
    ∀ t ∈ Ioo (-h.flow.δ) (h.T+h.flow.δ), AnalyticAt ℝ (Function.uncurry h.arc) (p,t) ∧
      HasDerivAt (h.arc p) ((Flow.field p.1).eval (h.arc p t)) t

theorem near_regular : ∀ᶠ p in 𝓝 (origin F), h.Regular p := by
  filter_upwards [h.label_lim.eventually h.flow.regular] with p hp
  refine ⟨hp.1,?_⟩
  intro t ht
  obtain ⟨ha,hd⟩ := hp.2 t ht
  refine ⟨?_,hd⟩
  have hc : ContDiffAt ℝ ⊤ (fun w : Input × ℝ => (h.label w.1,w.2)) (p,t) :=
    ((h.smooth_label.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  exact (ha.contDiffAt.comp (p,t) hc).analyticAt

theorem near_first : ∀ᶠ p in 𝓝 (origin F),
    p.2 ∈ Ioo (-h.d) h.d ∧ h.B.point (h.ret p) = h.arc p (h.time p) ∧
    (Flow.field p.1).FirstHit (h.B.sectionSet h.d) (h.B.point p.2) (h.B.point (h.ret p)) := by
  have hm : (origin F).2 ∈ Ioo (-h.d) h.d := ⟨neg_neg_of_pos h.width,h.width⟩
  filter_upwards [h.label_lim.eventually h.flow.first,continuousAt_snd.eventually_mem
    (isOpen_Ioo.mem_nhds hm)] with p hp hh
  obtain ⟨⟨y,_,he⟩,hfirst⟩ := hp ⟨p.2,hh,rfl⟩
  change h.B.point y = h.arc p (h.time p) at he
  have hx : h.B.point (h.ret p) = h.arc p (h.time p) := by rw [ret,←he,h.B.coord_point]
  exact ⟨hh,hx,hx.symm ▸ hfirst⟩

private lemma tube {U : Set Plane} (ho : IsOpen U) (hg : Γ ⊆ U) :
    ∀ᶠ p in 𝓝 (origin F), ∀ t ∈ Icc 0 (h.time p), h.arc p t ∈ U := by
  have hs : ∀ᶠ p in 𝓝 (origin F), ∀ t ∈ Icc (0:ℝ) 1, h.arc p (t * h.time p) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have ha : t * h.T ∈ Icc 0 h.T :=
      ⟨mul_nonneg ht.1 h.pos.le,mul_le_of_le_one_left h.pos.le ht.2⟩
    have hb := (h.near_regular.self_of_nhds.2 (t*h.T)
      ⟨by linarith [ha.1,h.flow.pos],by linarith [ha.2,h.flow.pos]⟩).1.continuousAt
    have hm : h.arc (origin F) (t*h.T) ∈ U := by
      rw [h.arc_origin ha]
      apply hg
      apply h.image.subset
      exact ⟨_,ha,rfl⟩
    have hc : ContinuousAt (fun q : Input × ℝ => (q.1,q.2 * h.time q.1)) (origin F,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (h.analytic_time.continuousAt.comp_of_eq (show ContinuousAt Prod.fst (origin F,t) from continuousAt_fst) rfl))
    have he := hb.eventually_mem (ho.mem_nhds hm)
    rw [← h.time_origin] at he
    exact hc.eventually he
  have hp := h.analytic_time.continuousAt.eventually_const_lt (show 0 < h.time (origin F) by
    rw [h.time_origin]; exact h.pos)
  filter_upwards [hs,hp] with p hs hp t ht
  simpa [hp.ne'] using hs (t / h.time p) ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩

private lemma closed_image {G : Field} {C : Orbit} {z : ℝ → Plane} {T : ℝ}
    (hC : G.PeriodicOrbit C) (hT : 0 < T) (ha : z 0 ∈ C) (hz : z T = z 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt z (G.eval (z t)) t) : C ⊆ z '' Icc 0 T := by
  obtain ⟨w,hw,_,he,hr⟩ := Field.extend_closed hT hz hd
  obtain ⟨u,hu,_,_,rfl⟩ := hC
  obtain ⟨s,hs⟩ := ha
  have eq := hw.unique (hu.shift s) (a := 0) (by simp [he ⟨le_rfl,hT.le⟩,hs])
  rintro _ ⟨t,rfl⟩
  have hm : u t ∈ range w := ⟨t-s,by simp [eq]⟩
  rw [hr] at hm
  exact image_mono Ico_subset_Icc_self hm

theorem near_orbit {U : Set Plane} (ho : IsOpen U) (hg : Γ ⊆ U) :
    ∀ᶠ p in 𝓝 (origin F), h.disp p = 0 →
      ∃ C, (Flow.field p.1).PeriodicOrbit C ∧ C ⊆ U ∧
        C ∩ h.B.sectionSet h.d = {h.B.point p.2} := by
  have ht : ∀ᶠ p in 𝓝 (origin F), h.time p ∈ Ioo 0 (h.T+h.flow.δ) :=
    h.analytic_time.continuousAt.eventually_mem (by
      rw [h.time_origin]; exact Ioo_mem_nhds h.pos (lt_add_of_pos_right _ h.flow.pos))
  filter_upwards [h.near_regular,h.near_first,ht,h.tube ho hg] with p hr hf ht hu hz
  have he : h.ret p = p.2 := sub_eq_zero.mp hz
  rw [he] at hf
  obtain ⟨C,hC,hm⟩ := hf.2.2.periodic ⟨p.2,hf.1,rfl⟩
  refine ⟨C,hC,?_,hm⟩
  have ha : h.arc p 0 ∈ C := by
    rw [hr.1]
    exact (show h.B.point p.2 ∈ C ∩ h.B.sectionSet h.d by simp [hm]).1
  have hb := closed_image hC ht.1 ha (hf.2.1.symm.trans hr.1.symm) (fun t hh =>
    (hr.2 t ⟨by linarith [hh.1,h.flow.pos],hh.2.trans_lt ht.2⟩).2)
  exact hb.trans (image_subset_iff.mpr hu)

theorem pt_mem : h.B.pt ∈ Γ := by
  apply h.image.subset
  exact ⟨0,⟨le_rfl,h.pos.le⟩,h.start⟩

theorem isolated (hc : Γ ∈ F.cycles) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), h.disp (Flow.coefficients F,x) ≠ 0 := by
  obtain ⟨_,U,ho,hg,hu⟩ := hc
  have ht : Tendsto (fun x => (Flow.coefficients F,x)) (𝓝[≠] (0:ℝ)) (𝓝 (origin F)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (h.near_orbit ho hg),self_mem_nhdsWithin] with x hx hn he
  obtain ⟨C,hC,hsub,hm⟩ := hx he
  have ec := hu C hC hsub
  subst C
  have hs : h.B.point 0 ∈ Γ ∩ h.B.sectionSet h.d :=
    ⟨h.B.point_zero.symm ▸ h.pt_mem,0,⟨neg_neg_of_pos h.width,h.width⟩,rfl⟩
  rw [hm,mem_singleton_iff] at hs
  exact hn (h.B.injective hs.symm)

theorem deriv_P {c : Flow.Coeff} {x : ℝ} (hd : DifferentiableAt ℝ h.ret (c,x)) :
    deriv (h.P c) x = fderiv ℝ h.ret (c,x) (0,1) :=
  (hd.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x c).prodMk (hasDerivAt_id x))).deriv

theorem near_cycle {U : Set Plane} (ho : IsOpen U) (hg : Γ ⊆ U)
    (hpos : 0 < deriv (h.P (Flow.coefficients F)) 0) :
    ∀ᶠ p in 𝓝 (origin F), h.disp p = 0 →
      deriv (fun x => h.disp (p.1,x)) p.2 ≠ 0 →
      ∃ C, C ∈ (Flow.field p.1).cycles ∧ (Flow.field p.1).hyperbolic C ∧ C ⊆ U ∧
        C ∩ h.B.sectionSet h.d = {h.B.point p.2} := by
  have hw : Continuous (fun p : Input => wedge ((Flow.field p.1).eval (h.B.point p.2)) h.B.dir) := by
    dsimp only [Flow.field,Field.eval,Poly.eval,Chart.point,wedge]
    fun_prop
  have hp : 0 < wedge ((Flow.field (origin F).1).eval (h.B.point (origin F).2)) h.B.dir := by
    simpa only [origin,Flow.field_coefficients,Chart.point_zero,←h.vel,h.B.normal] using h.B.norm_pos
  rw [h.deriv_P h.analytic_ret.differentiableAt] at hpos
  have he : ContinuousAt (fun p => fderiv ℝ h.ret p (0,1)) (origin F) :=
    ((h.analytic_ret.contDiffAt (n := 1)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  filter_upwards [h.near_orbit ho hg,h.near_first.eventually_nhds,
    h.analytic_ret.eventually_analyticAt,hw.continuousAt.eventually_const_lt hp,
    he.eventually_const_lt hpos] with p hp hfirst ha hnorm hpos hz hne
  obtain ⟨c,r⟩ := p
  obtain ⟨C,hC,hsub,hinter⟩ := hp hz
  have hfix : h.P c r = r := sub_eq_zero.mp hz
  have hr : r ∈ Ioo (-h.d) h.d := hfirst.self_of_nhds.1
  have hc : AnalyticAt ℝ (h.P c) r := ha.comp (analyticAt_const.prod analyticAt_id)
  have hu : ∀ᶠ x in 𝓝 r, (Flow.field c).FirstHit (h.B.sectionSet h.d)
      (h.B.point x) (h.B.point (h.P c x)) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hfirst).mono fun x hx => hx.2.2
  have hn : deriv (h.P c) r ≠ 1 := by
    change deriv (h.P c - id) r ≠ 0 at hne
    rwa [deriv_sub hc.differentiableAt differentiableAt_id,deriv_id,sub_ne_zero] at hne
  have hpos' : 0 < deriv (h.P c) r := by rwa [h.deriv_P ha.differentiableAt]
  have hco := simple_isolated hC hr hinter hnorm.ne' hfix hc.contDiffAt hpos' hn hu
  refine ⟨C,hco,⟨h.P c,r,⟨hC,hfix,hc.contDiffAt,?_⟩,hn⟩,hsub,hinter⟩
  refine ⟨h.B.point,-h.d,h.d,hr,?_,(h.B.smooth_point.of_le le_top).contDiffOn,h.B.injective.injOn,?_,?_⟩
  · exact (show h.B.point r ∈ C ∩ h.B.sectionSet h.d by simp [hinter]).1
  · rw [(h.B.pointD r).deriv]
    unfold wedge at *
    linarith only [hnorm]
  exact (hc.continuousAt.eventually_mem (by rw [hfix]; exact isOpen_Ioo.mem_nhds hr)).and hu

end Section

end
end FourCycles.Retention
