module

public import FourCycles.UniformOrder

@[expose] public section

/-! # Simple zeros under a downward displacement of every neutral minimum -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology ContDiff
noncomputable section

def SimpleRoot (f : ℝ → ℝ) (x : ℝ) := f x = 0 ∧ deriv f x ≠ 0

theorem min_above {f : ℝ → ℝ} {l r x y : ℝ}
    (ha : ∀ t ∈ Icc l r, AnalyticAt ℝ f t)
    (hc : ∀ t ∈ Icc l r, 0 < iteratedDeriv 2 f t)
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hne : y ≠ x) (hd : deriv f x = 0) :
    f x < f y := by
  have hm : StrictMonoOn (deriv f) (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (ha t ht).deriv.continuousAt.continuousWithinAt)
    intro t ht
    have hh := hc t (interior_subset ht)
    rwa [iteratedDeriv_succ,iteratedDeriv_one] at hh
  have slope {a b : ℝ} (hab : a < b) (h₁ : l ≤ a) (h₂ : b ≤ r) :
      ∃ u ∈ Ioo a b, deriv f u = (f b-f a)/(b-a) :=
    exists_deriv_eq_slope f hab
      (fun s hs => (ha s ⟨h₁.trans hs.1,hs.2.trans h₂⟩).continuousAt.continuousWithinAt)
      (fun s hs => (ha s ⟨h₁.trans hs.1.le,hs.2.le.trans h₂⟩).differentiableAt.differentiableWithinAt)
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨u,hu,he⟩ := slope h hy.1 hx.2
    have hh := hm ⟨hy.1.trans hu.1.le,hu.2.le.trans hx.2⟩ hx hu.2
    rw [hd,he,div_lt_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · obtain ⟨u,hu,he⟩ := slope h hx.1 hy.2
    have hh := hm hx ⟨hx.1.trans hu.1.le,hu.2.le.trans hy.2⟩ hu.1
    rw [hd,he,lt_div_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem convex_root {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : ∀ x ∈ Icc a b, AnalyticAt ℝ f x)
    (hc : ∀ x ∈ Icc a b, 0 < iteratedDeriv 2 f x)
    (hs : f a * f b < 0) : ∃ x ∈ Ioo a b, SimpleRoot f x := by
  have hg : ContinuousOn f (Icc a b) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have h₁ := left_mem_Icc.mpr hab.le
  have h₂ := right_mem_Icc.mpr hab.le
  obtain ⟨x,hx,he⟩ : ∃ x ∈ Icc a b, f x = 0 := by
    rcases mul_neg_iff.mp hs with ⟨hl,hu⟩|⟨hl,hu⟩
    · exact isPreconnected_Icc.intermediate_value h₂ h₁ hg ⟨hu.le,hl.le⟩
    · exact isPreconnected_Icc.intermediate_value h₁ h₂ hg ⟨hl.le,hu.le⟩
  have hl : a < x := hx.1.lt_of_ne (fun e => left_ne_zero_of_mul hs.ne (e.symm ▸ he))
  have hu : x < b := hx.2.lt_of_ne (fun e => right_ne_zero_of_mul hs.ne (e ▸ he))
  refine ⟨x,⟨hl,hu⟩,he,fun hd => ?_⟩
  have hla := min_above ha hc hx h₁ hl.ne hd
  have hua := min_above ha hc hx h₂ hu.ne' hd
  rw [he] at hla hua
  exact hs.not_ge (mul_pos hla hua).le

def atPar (f : ℝ × ℝ → ℝ) (u : ℝ) (r : ℝ) := f (u,r)

theorem slice_analytic {f : ℝ × ℝ → ℝ} {u r : ℝ} (h : AnalyticAt ℝ f (u,r)) :
    AnalyticAt ℝ (atPar f u) r := h.comp (analyticAt_const.prod analyticAt_id)

theorem simple_near {f : ℝ × ℝ → ℝ} {l r x : ℝ} (hx : x ∈ Ioo l r)
    (ha : AnalyticAt ℝ f (0,x)) (hz : SimpleRoot (atPar f 0) x) :
    ∀ᶠ u in 𝓝 (0:ℝ), ∃ t ∈ Ioo l r, SimpleRoot (atPar f u) t := by
  have hc := ha.contDiffAt (n := ω)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have he := (hc.differentiableAt hn).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x (0:ℝ)).prodMk (hasDerivAt_id x))
  have hd : fderiv ℝ f (0,x) (0,1) ≠ 0 := he.deriv.symm.trans_ne hz.2
  have hi : (fderiv ℝ f (0,x) ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd),?_⟩
    ext
    simp
  let τ := hc.implicitFunction hn hi
  have hτ : Tendsto τ (𝓝 0) (𝓝 x) := by
    have hh := (hc.contDiffAt_implicitFunction hn hi).continuousAt.tendsto
    rwa [hc.implicitFunction_apply_self hn hi] at hh
  have hnz : radialJet f 1 (0,x) ≠ 0 := by simpa [radialJet,iteratedDeriv_one,atPar] using! hz.2
  filter_upwards [hc.eventually_apply_implicitFunction hn hi,hτ.eventually (isOpen_Ioo.mem_nhds hx),
    (tendsto_id.prodMk_nhds hτ).eventually ((radialJet_analytic 1 ha).continuousAt.eventually_ne hnz)]
    with u hu ht hne
  refine ⟨τ u,ht,hu.trans hz.1,?_⟩
  simpa [radialJet,iteratedDeriv_one,atPar] using! hne

theorem min_near {f : ℝ × ℝ → ℝ} {l r x : ℝ} (hx : x ∈ Ioo l r)
    (ha : AnalyticAt ℝ f (0,x)) (hz : atPar f 0 x = 0)
    (hd : deriv (atPar f 0) x = 0) (hp : 0 < iteratedDeriv 2 (atPar f 0) x)
    (hneg : ∀ᶠ u in 𝓝[<] (0:ℝ), atPar f u x < 0) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), (∃ t ∈ Ioo l x, SimpleRoot (atPar f u) t) ∧
      (∃ t ∈ Ioo x r, SimpleRoot (atPar f u) t) := by
  have he : ∀ᶠ w in 𝓝 ((0:ℝ),x), AnalyticAt ℝ f w ∧ 0 < radialJet f 2 w :=
    ha.eventually_analyticAt.and (continuousAt_const.eventually_lt
      (radialJet_analytic 2 ha).continuousAt hp)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨d,hd',hsmall⟩ := Metric.mem_nhds_iff.mp (inter_mem hV (isOpen_Ioo.mem_nhds hx))
  let a := x-d/2
  let b := x+d/2
  have hl : a < x := by unfold a; linarith
  have hr : x < b := by unfold b; linarith
  have hsub : Icc a b ⊆ V ∩ Ioo l r := by
    intro t ht
    apply hsmall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold a b at ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h₁ := left_mem_Icc.mpr (hl.trans hr).le
  have h₂ := right_mem_Icc.mpr (hl.trans hr).le
  have hx' : x ∈ Icc a b := ⟨hl.le,hr.le⟩
  have H {u : ℝ} (hu : u ∈ U) (y : ℝ) (hy : y ∈ Icc a b) :
      AnalyticAt ℝ f (u,y) ∧ 0 < iteratedDeriv 2 (atPar f u) y :=
    h (show (u,y) ∈ U ×ˢ V from ⟨hu,(hsub hy).1⟩)
  have HH {y : ℝ} (hy : y ∈ Icc a b) (hn : y ≠ x) :
      ∀ᶠ u in 𝓝 (0:ℝ), 0 < atPar f u y := by
    have hbase := H (mem_of_mem_nhds hU)
    have hpos := min_above (fun t ht => slice_analytic (hbase t ht).1)
      (fun t ht => (hbase t ht).2) hx' hy hn hd
    rw [hz] at hpos
    exact continuousAt_const.eventually_lt
      ((hbase y hy).1.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl) hpos
  filter_upwards [hneg,(HH h₁ hl.ne).filter_mono nhdsWithin_le_nhds,
    (HH h₂ hr.ne').filter_mono nhdsWithin_le_nhds,nhdsWithin_le_nhds hU] with u hu ha hb hc
  have root {v w : ℝ} (hv : a ≤ v) (hw : w ≤ b) (hvw : v < w)
      (hs : atPar f u v * atPar f u w < 0) :
      ∃ t ∈ Ioo v w, SimpleRoot (atPar f u) t :=
    convex_root hvw (fun t ht => slice_analytic (H hc t (Icc_subset_Icc hv hw ht)).1)
      (fun t ht => (H hc t (Icc_subset_Icc hv hw ht)).2) hs
  obtain ⟨v,hv,hv'⟩ := root le_rfl hr.le hl (mul_neg_of_pos_of_neg ha hu)
  obtain ⟨w,hw,hw'⟩ := root hl.le le_rfl hr (mul_neg_of_neg_of_pos hu hb)
  exact ⟨⟨v,⟨(hsub h₁).2.1.trans hv.1,hv.2⟩,hv'⟩,
    ⟨w,⟨hw.1,hw.2.trans (hsub h₂).2.2⟩,hw'⟩⟩


end
end FourCycles.Confinement
