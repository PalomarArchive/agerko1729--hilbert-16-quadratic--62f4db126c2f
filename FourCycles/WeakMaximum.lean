module

public import FourCycles.WeakShift
public import FourCycles.ThreeOpen
public import FourCycles.SmallSimple
public import FourCycles.SinkSelection
public import FourCycles.WeakVariation

@[expose] public section

/-! # Excluding zero trace at a maximizing coefficient

Decrease j alone. Each ordinary simple root persists, every neutral
minimum opens on the same side, and a small simple cycle appears
inside the common interval. This competitor keeps e unchanged,
so hyperbolic persistence contradicts maximality.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

variable {p : Params}

def lineGap (p : Params) (a : Plane → Plane) (v : Plane) :=
  sectionFamily p a (v.2,(0,v.1))

theorem line_analytic {a : Plane → Plane} {r : ℝ} (h : AnalyticAt ℝ (sectionFamily p a) (r,0)) :
    AnalyticAt ℝ (lineGap p a) (0,r) := by
  let g (w : Plane) : ℝ × Plane := (w.2,(0,w.1))
  change AnalyticAt ℝ (sectionFamily p a) (g (0,r)) at h
  exact h.comp (analyticAt_snd.prod (analyticAt_const.prod analyticAt_fst))

theorem line_neg {a : Plane → Plane} {r : ℝ} (h : AnalyticAt ℝ (sectionFamily p a) (r,0))
    (he : sectionFamily p a (r,0) = 0) (hD : 0 < Restoration.Db (sectionFamily p a) r) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), atPar (lineGap p a) u r < 0 := by
  let f (t : ℝ) := atPar (lineGap p a) t r
  have hh : HasDerivAt f (Restoration.Db (sectionFamily p a) r) 0 :=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 r).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' 0))) rfl
  have hf := eventually_nhdsWithin_sign_eq_of_deriv_pos (hh.deriv.symm ▸ hD) (show f 0 = 0 from he)
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
  change f t < 0
  rw [← sign_eq_neg_one_iff,ht,sub_zero,sign_eq_neg_one_iff]
  exact ht'

def WeakMinimum (p : Params) : Prop :=
  ∀ r, HasRay p.field (Focus.mark p) r → delta p.field (Focus.mark p) r = 0 →
    deriv (delta p.field (Focus.mark p)) r = 0 →
    0 < iteratedDeriv 2 (delta p.field (Focus.mark p)) r

def PositiveVariation (p : Params) : Prop :=
  ∀ a : Plane → Plane, AnalyticAt ℝ a 0 → p.field.eval (a 0) = 0 → 0 < (a 0).2 →
  ∀ r, HasRay p.field (a 0) r → delta p.field (a 0) r = 0 → deriv (delta p.field (a 0)) r = 0 →
    0 < Restoration.Db (sectionFamily p a) r

theorem restored_four {p : Params} {a : Plane} {L R : ℝ}
    (hs : p.field.attractingFocus a) (hp : 0 < a.2) (hL : 0 < L)
    (hr : ∀ x ∈ Icc L R, HasRay p.field a x)
    (hl : (∀ x ∈ Ioo 0 L, HasRay p.field a x) →
      ∃ x ∈ Ioo 0 L, SimpleRoot (delta p.field a) x)
    (h : SimpleThree (delta p.field a) L R) : p.four := by
  obtain ⟨y,z,w,hy,hyz,hzw,hw,sy,sz,sw⟩ := h
  have hyR := (hyz.trans hzw).trans hw
  obtain ⟨Γ,hΓ,hp'⟩ := (hr y ⟨hy.le,hyR.le⟩).orbit hs.1.1 (sub_eq_zero.mp sy.1)
  have hm : launch a y ∈ Γ ∩ markRay a := hΓ.symm ▸ mem_singleton _
  have hd := disk_return hp'.periodic (periodic_inside hp'.periodic hs.1 (horiz p) hm.1)
    hs.1.1 (horiz p) (hL.trans hy) hm.1
  obtain ⟨x,hx,sx⟩ := hl (fun r hr => hd r ⟨hr.1,(hr.2.trans hy).le⟩)
  have hreg (r : ℝ) (hr' : r ∈ Icc (x/2) R) : HasRay p.field a r := by
    rcases le_total r L with h|h
    · exact hd r ⟨(half_pos hx.1).trans_le hr'.1,h.trans hy.le⟩
    · exact hr r ⟨h,hr'.2⟩
  obtain ⟨S⟩ := regular_section hs hp hreg
  apply S.four
  refine ⟨x,y,z,w,hx.2.trans hy,hyz,hzw,?_⟩
  intro r hr
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,sx⟩
  · exact ⟨⟨by linarith [hx.1,hx.2],hyR⟩,sy⟩
  · exact ⟨⟨by linarith [hx.1,hx.2],hzw.trans hw⟩,sz⟩
  · exact ⟨⟨by linarith [hx.1,hx.2],hw⟩,sw⟩

theorem Outer.restored (A : Outer p) (hz : p.α = 0)
    (hmin : WeakMinimum p) (hvar : PositiveVariation p) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), (lower p t).admissible ∧ (lower p t).four := by
  obtain ⟨he,hw⟩ := A.weak_data hz
  obtain ⟨B,h₃⟩ := A.weak_three hz
  obtain ⟨a,h₀,ha,hmark⟩ := analytic_mark A.bounds.bounds A.pos.1 A.good
  let D := lineGap p a
  have eq (t : ℝ) : atPar D t = delta (lower p t).field (a (0,t)) := by
    ext r; unfold atPar D lineGap sectionFamily; rw [lower_eq]
  have eq₀ : atPar D 0 = A.gap := by rw [eq,lower_0,show ((0:ℝ),0) = (0:Plane) from rfl,h₀]; rfl
  have hα (r : ℝ) (hr : r ∈ Ioo B.L B.R) : AnalyticAt ℝ (sectionFamily p a) (r,0) := by
    apply section_smooth ha
    · rw [h₀]; exact B.ray r (Ioo_subset_Icc_self hr)
    · rw [h₀]; exact A.good.1
  have hlarge : ∀ᶠ t in 𝓝[<] (0:ℝ), SimpleThree (atPar D t) B.L B.R := by
    rw [← eq₀] at h₃
    apply h₃.opens (fun r hr => line_analytic (hα r hr))
    · intro r hr
      have hh := B.ray r (Ioo_subset_Icc_self hr.1.1)
      rw [eq₀] at hr ⊢
      unfold Outer.gap at hr ⊢
      rw [he] at hh hr ⊢
      exact hmin r hh hr.1.2 hr.2
    · intro r hr
      apply line_neg (hα r hr.1.1) hr.1.2
      have hh := B.ray r (Ioo_subset_Icc_self hr.1.1)
      rw [eq₀] at hr
      unfold Outer.gap at hr
      apply hvar a ha (by rw [h₀];exact A.good.1) (by rw [h₀];exact A.pos.1) r
      · rwa [h₀]
      · rw [h₀]; exact hr.1.2
      · rw [h₀]; exact hr.2
  have ht : Tendsto (lowerData p a) (𝓝[<] (0:ℝ)) (𝓝 (Flow.coefficients p.field,A.b)) := by
    rw [← h₀]
    exact (lower_lim ha.continuousAt).mono_left nhdsWithin_le_nhds
  obtain ⟨P,s,hs,hP⟩ := hw.cubic (A.weak_ratio hz).ne'
  have hc : 0 < P.c := hP.symm ▸ mul_pos hs (sub_pos.mpr (A.weak_ratio hz))
  have hsmall := P.small_simple hw.zt hc B.lo.1
  rw [← he] at hsmall
  filter_upwards [A.lower_adm hz,A.lower_sink hz h₀ ha hmark,ht.eventually hsmall,
    ht.eventually B.nearby,hlarge] with u hadm hsi hsmall hret hlarge
  rw [eq] at hlarge
  exact ⟨hadm,restored_four hsi.1 hsi.2 B.lo.1 (fun x hx => (hret x hx).1) (hsmall hsi.1) hlarge⟩

theorem no_weak_maximum (h : Extremal p) (hz : p.α = 0)
    (hmin : WeakMinimum p) (hvar : PositiveVariation p) : False := by
  obtain ⟨A⟩ := outer_of_closure h.approx
  obtain ⟨b,hb,hfour⟩ := (A.restored hz hmin hvar).exists
  obtain ⟨e,he,hadd,hmore⟩ := Retention.normal_persistence.increase_e (lower p b) hb hfour
  have hn := h.maximal ((lower p b).shiftE e).affine ⟨hadd,hmore⟩
  exact he.not_ge hn

theorem variation_positive (hp : LimitBounds p) : PositiveVariation p := by
  intro a ha he hy r hr h0 h1
  exact Variation.ray_horizontal (by linarith [hp.A]) hp.angular.1 ha he hy hr h0 h1

/-- The regular curvature test needed at the maximum. -/
def WeakTest : Prop :=
  ∀ p : Params, LimitBounds p → Focus.Weak p → ∀ w : Saddle.Shape p,
    Saddle.CubicWeak w → WeakMinimum p

theorem selection_of_weak (hw : WeakTest) : Selection := by
  intro p hp hf
  obtain ⟨q,hq,hC,_,h⟩ := exists_extremal p hp hf
  have hs : 0 < q.α := by
    rcases h.bounds.α.eq_or_lt with hz|hz
    · obtain ⟨A⟩ := outer_of_closure h.approx
      obtain ⟨w,hshape⟩ := A.weak_shape hz.symm
      exact (no_weak_maximum h hz.symm (hw q h.bounds (A.weak_data hz.symm).2 w hshape)
        (variation_positive h.bounds)).elim
    · exact hz
  obtain ⟨hadm,had⟩ := h.sink_adverse hs
  exact ⟨q,hq,hC,hadm,had⟩


end
end FourCycles.Confinement
