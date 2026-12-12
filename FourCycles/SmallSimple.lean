module

public import FourCycles.OpenMinimum
public import FourCycles.OrderedFour

@[expose] public section

/-! # A simple small cycle on the sink side of a cubic weak focus -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {F : Field} {a : Plane}

theorem simple_between {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : ∀ x ∈ Icc a b, AnalyticAt ℝ f x)
    (hc : ∀ x ∈ Icc a b, iteratedDeriv 2 f x ≠ 0)
    (hs : f a * f b < 0) : ∃ x ∈ Ioo a b, SimpleRoot f x := by
  have hd : ContinuousOn (iteratedDeriv 2 f) (Icc a b) := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact fun x hx => (ha x hx).deriv.deriv.continuousAt.continuousWithinAt
  have h₁ := left_mem_Icc.mpr hab.le
  rcases lt_or_gt_of_ne (hc a h₁) with hn|hp
  · have hh (x : ℝ) (hx : x ∈ Icc a b) : 0 < iteratedDeriv 2 (-f) x := by
      rw [iteratedDeriv_neg,neg_pos]
      by_contra! h
      obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value h₁ hx hd ⟨hn.le,h⟩
      exact hc t ht he
    obtain ⟨x,hx,h₀,h'⟩ := convex_root hab (fun x hx => (ha x hx).neg) hh (by simpa using hs)
    exact ⟨x,hx,by simpa using h₀,by simpa using h'⟩
  · apply convex_root hab ha _ hs
    intro x hx
    by_contra! h
    obtain ⟨t,ht,he⟩ := isPreconnected_Icc.intermediate_value hx h₁ hd ⟨h,hp.le⟩
    exact hc t ht he

theorem LyapOrder.small_simple (P : LyapOrder F a 2) (h : ZeroTrace F a) (hP : 0 < P.c)
    {L : ℝ} (hL : 0 < L) :
    ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a), (Flow.field d.1).attractingFocus d.2 →
      (∀ x ∈ Ioo 0 L, HasRay (Flow.field d.1) d.2 x) →
      ∃ x ∈ Ioo 0 L, SimpleRoot (delta (Flow.field d.1) d.2) x := by
  obtain ⟨H⟩ := h.sectionFlow
  let f := Signed.gap H
  let v := (Flow.coefficients F,a)
  have hf := Signed.gap_analytic H
  have hd : radialJet f 2 (v,0) ≠ 0 := ith_nonzero (LyapOrder.analytic H) (P.order h H)
  obtain ⟨ε,hε,he⟩ := prod_radius (hf.eventually_analyticAt.and
    (((radialJet_analytic 2 hf).continuousAt.eventually_ne hd).and (Signed.physical H)))
  obtain ⟨g,hg,hg',hfac⟩ := P.leading h H
  have hp : 0 < g 0 := by rw [hg']; exact div_pos (mul_pos h.Tpos hP) P.pos
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < f (v,r) := by
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,
      ((continuousAt_const.eventually_lt hg hp).filter_mono nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with r hr hr' hr''
    change f (v,r) = _ at hr
    rw [hr]
    exact mul_pos (sq_pos_of_pos hr'') hr'
  obtain ⟨r,hr,h₀⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (min ε L) from
    Ioo_mem_nhdsGT (lt_min hε hL)).and hpos).exists
  have hx {x : ℝ} (hx : x ∈ Ioc 0 r) : |x| < ε := by
    rw [abs_of_pos hx.1]
    exact hx.2.trans_lt (lt_min_iff.mp hr.2).1
  have hu : r ∈ Ioc 0 r := ⟨hr.1,le_rfl⟩
  have hpos' : ∀ᶠ d in 𝓝 v, 0 < f (d,r) := continuousAt_const.eventually_lt
    (((mem_of_mem_nhds he) r (hx hu)).1.continuousAt.comp_of_eq
      (continuousAt_id.prodMk continuousAt_const) rfl) h₀
  filter_upwards [he,hpos'] with d hd hp hs hc
  let F := Flow.field d.1
  let y (x : ℝ) := f (d,x)
  have hrL := (lt_min_iff.mp hr.2).2
  have heq (x : ℝ) (ht : x ∈ Ioc 0 r) : delta F d.2 x = x*y x :=
    (hd x (hx ht)).2.2 ht.1 hs.1.1
  obtain ⟨l,hl,hl'⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 r from Ioo_mem_nhdsGT hr.1).and
    ((sink_sign hs).filter_mono nhdsWithin_le_nhds)).exists
  have h₁ := hl' (hc l ⟨hl.1,hl.2.trans hrL⟩)
  rw [heq l ⟨hl.1,hl.2.le⟩] at h₁
  have hsub : Icc l r ⊆ Ioc 0 r := fun _ h => ⟨hl.1.trans_le h.1,h.2⟩
  have han (z : ℝ) (hz : z ∈ Icc l r) : AnalyticAt ℝ y z :=
    ((hd z (hx (hsub hz))).1).comp (analyticAt_const.prod analyticAt_id)
  obtain ⟨x,hm,hx₀,hx'⟩ := simple_between hl.2 han (fun z hz => (hd z (hx (hsub hz))).2.1)
    (mul_neg_of_neg_of_pos (neg_of_mul_neg_right h₁ hl.1.le) hp)
  have he : delta F d.2 =ᶠ[𝓝 x] fun r => r*y r := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with z hz
    exact heq z (hsub (Ioo_subset_Icc_self hz))
  have hder := ((hasDerivAt_id' x).fun_mul (han x (Ioo_subset_Icc_self hm)).differentiableAt.hasDerivAt)
  refine ⟨x,⟨hl.1.trans hm.1,hm.2.trans hrL⟩,?_,?_⟩
  · rw [heq x (hsub (Ioo_subset_Icc_self hm)),hx₀,mul_zero]
  · rw [he.deriv_eq,hder.deriv,hx₀,mul_zero,zero_add]
    exact mul_ne_zero (hl.1.trans hm.1).ne' hx'


end
end FourCycles.Confinement
