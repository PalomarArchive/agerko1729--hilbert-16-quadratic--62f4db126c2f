module

public import FourCycles.DoubleWidth

@[expose] public section

/-!
# Width comparison with a restricted slope test (§6)

When the interior height has caught up, a maximum of the height
gap gives an earlier equal-width point. The forces there are
ordered by the local second derivative test. Compare forces
subsequently at common height, then use continued increase on
the interior segment.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Width.Segment

open Excursion DoubleParams

variable {a : ℝ} (e i : Segment a)

theorem height_mono : StrictMonoOn e.α (Icc 0 a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) e.αc
  rw [interior_Icc]
  exact fun t ht => (e.αd t ht).deriv.symm ▸ one_div_pos.mpr (e.Wp t ht)

theorem height_inside {t : ℝ} (ht : t ∈ Ioo 0 a) : e.α t ∈ Ioo (e.α 0) (e.α a) := by
  have ha := (ht.1.trans ht.2).le
  exact ⟨e.height_mono ⟨le_rfl,ha⟩ (Ioo_subset_Icc_self ht) ht.1,
    e.height_mono (Ioo_subset_Icc_self ht) ⟨ha,le_rfl⟩ ht.2⟩

private theorem start {x : ℝ} (hx : x ∈ Ioo 0 a) (he : e.α 0 = i.α 0)
    (hs : ∀ᶠ t in 𝓝[>] 0, e.W t < i.W t) (hend : e.α x < i.α x) :
    ∃ r ∈ Ioo 0 x, i.α r < e.α r ∧ e.Q r ≤ i.Q r := by
  let f := e.α - i.α
  have hc : ContinuousOn f (Icc 0 x) := (e.αc.sub i.αc).mono (Icc_subset_Icc_right hx.2.le)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt f (1/e.W t - 1/i.W t) t :=
    (e.αd t ht).sub (i.αd t ht)
  have hf : f 0 = 0 := sub_eq_zero.mpr he
  have hf' : f x < 0 := sub_neg.mpr hend
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and hs)
  have hux : u < x := (hu' ⟨hu,le_rfl⟩).1.2
  have hp : f 0 < f u := rises hu (hc.mono (Icc_subset_Icc_right hux.le)) (by
    intro t ht
    have h : t ∈ Ioo 0 a := ⟨ht.1,ht.2.trans (hux.trans hx.2)⟩
    rw [(hd t h).deriv, sub_pos]
    exact one_div_lt_one_div_of_lt (e.Wp t h) (hu' ⟨ht.1,ht.2.le⟩).2)
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨u,hu.le,hux.le⟩ hc
  have hrp : 0 < f r := hf ▸ hp.trans_le (hm ⟨hu.le,hux.le⟩)
  have hr' : r ∈ Ioo 0 x :=
    ⟨hr.1.lt_of_ne (by rintro rfl; linarith),hr.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hra : r ∈ Ioo 0 a := ⟨hr'.1,hr'.2.trans hx.2⟩
  refine ⟨r,hr',sub_pos.mp hrp,?_⟩
  have hz := (hm.isLocalMax (Icc_mem_nhds hr'.1 hr'.2)).hasDerivAt_eq_zero (hd r hra)
  have hw : e.W r = i.W r := by simpa only [sub_eq_zero,one_div,inv_inj] using hz
  have hZ : e.Z r = i.Z r := by rw [e.Ze r hra,i.Ze r hra,hw]
  by_contra! hQ
  have hw' : 0 < deriv (i.W - e.W) r := by
    rw [((i.Wd r hra).sub (e.Wd r hra)).deriv,hZ,sub_pos]
    exact div_lt_div_of_pos_right (neg_lt_neg hQ) (i.Zp r hra)
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos hw' (sub_eq_zero.mpr hw.symm)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] r, t < x ∧ e.W t < i.W t := by
    filter_upwards [Ioo_mem_nhdsGT hr'.2,hv.filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [sign_pos (sub_pos.mpr ht.1),sign_eq_one_iff] at ht'
    exact ⟨ht.2,sub_pos.mp ht'⟩
  obtain ⟨t,ht,hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  have htx := (hs' ⟨ht,le_rfl⟩).1
  have hle : f t ≤ f r := hm ⟨(hr'.1.trans ht).le,htx.le⟩
  apply hle.not_gt
  refine rises ht (hc.mono (Icc_subset_Icc hr.1 htx.le)) ?_
  intro s hs
  have h : s ∈ Ioo 0 a := ⟨hr'.1.trans hs.1,hs.2.trans (htx.trans hx.2)⟩
  rw [(hd s h).deriv,sub_pos]
  exact one_div_lt_one_div_of_lt (e.Wp s h) (hs' ⟨hs.1,hs.2.le⟩).2

/-- The restricted test, assuming the interior force continues to
increase after any comparison where it was at least the exterior. -/
theorem restricted (ha : 0 < a) (hQ : ∀ t ∈ Ioo 0 a, 0 < e.Q t)
    (h₀ : e.α 0 = i.α 0) (hi : ∀ᶠ t in 𝓝[>] 0, e.W t < i.W t)
    (he : e.W a ≤ i.W a)
    (test : ∀ s ∈ Ioo 0 a, ∀ t ∈ Ioo 0 a, i.α s ≤ e.α t → e.Q t ≤ i.Q s →
      0 < i.slope s ∧ e.slope t < i.slope s ∧ StrictMonoOn i.Q (Ico s a)) :
    ∀ t ∈ Ioo 0 a, e.W t < i.W t := by
  refine e.lt_of_slope i hQ (fun x hx => ?_) he ?_
  · exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and hi).exists
  intro x hx _ hq
  rcases le_or_gt (i.α x) (e.α x) with h | h
  · have hh := test x hx x hx h hq.ge
    exact ⟨hh.1,hh.2.1⟩
  obtain ⟨r,hr,har,hqr⟩ := start e i hx h₀ hi h
  have hr' : r ∈ Ioo 0 a := ⟨hr.1,hr.2.trans hx.2⟩
  have hm := (test r hr' r hr' har.le hqr).2.2
  obtain ⟨v⟩ := Pullback.of_mono ha.le i.αc i.height_mono rfl rfl
  let u := v.x ∘ e.α
  have hinc {s t : ℝ} (hs : s ∈ Ioo 0 a) (ht : t ∈ Ioo 0 a)
      (he : i.α s < i.α t) : s < t :=
    lt_of_not_ge (fun h => he.not_ge
      (i.height_mono.monotoneOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) h))
  have hit {t : ℝ} (ht : t ∈ Icc r x) : t ∈ Ioo 0 a :=
    ⟨hr.1.trans_le ht.1,ht.2.trans_lt hx.2⟩
  have hα {t : ℝ} (ht : t ∈ Icc r x) : e.α t ∈ Ioo (i.α 0) (i.α a) := by
    have ht' := hit ht
    exact ⟨h₀ ▸ (e.height_inside ht').1,
      (e.height_mono.monotoneOn (Ioo_subset_Icc_self ht') (Ioo_subset_Icc_self hx) ht.2).trans_lt
        (h.trans (i.height_inside hx).2)⟩
  have hu {t : ℝ} (ht : t ∈ Icc r x) : u t ∈ Ioo 0 a := v.interior (hα ht)
  have heq {t : ℝ} (ht : t ∈ Icc r x) : i.α (u t) = e.α t :=
    v.right _ (Ioo_subset_Icc_self (hα ht))
  have hu' {t : ℝ} (ht : t ∈ Icc r x) : r < u t := by
    apply hinc hr' (hu ht)
    rw [heq ht]
    exact har.trans_le (e.height_mono.monotoneOn (Ioo_subset_Icc_self hr')
      (Ioo_subset_Icc_self (hit ht)) ht.1)
  have hd (t : ℝ) (ht : t ∈ Icc r x) :
      HasDerivAt (i.Q ∘ u - e.Q) ((i.slope (u t) - e.slope t) / e.W t) t := by
    have hwu := (i.Wp _ (hu ht)).ne'
    have hwt := (e.Wp _ (hit ht)).ne'
    have hv := v.deriv (hα ht) (i.αd _ (hu ht)) (one_div_ne_zero hwu)
    have hdu : HasDerivAt u (i.W (u t) / e.W t) t := by
      refine (hv.comp t (e.αd t (hit ht))).congr_deriv ?_
      simp only [u,Function.comp_apply,div_eq_mul_inv,one_mul,inv_inv]
    refine (((i.Qd _ (hu ht)).comp t hdu).sub (e.Qd t (hit ht))).congr_deriv ?_
    field_simp
  have hleft : r ∈ Icc r x := ⟨le_rfl,hr.2.le⟩
  have hright : x ∈ Icc r x := ⟨hr.2.le,le_rfl⟩
  have hstart := hm ⟨le_rfl,hr'.2⟩ ⟨(hu' hleft).le,(hu hleft).2⟩ (hu' hleft)
  have hforce := upcross hr.2 (fun t ht => (hd t ht).differentiableAt) (by
    intro t ht he
    rw [(hd t ht).deriv]
    exact div_pos (sub_pos.mpr (test _ (hu ht) _ (hit ht) (heq ht).le
      (sub_eq_zero.mp he).ge).2.1) (e.Wp _ (hit ht))) (sub_nonneg.mpr (hqr.trans hstart.le))
  have hux := hinc (hu hright) hx ((heq hright).trans_lt h)
  exact (hq.not_gt ((sub_pos.mp hforce).trans
    (hm ⟨(hu' hright).le,(hu hright).2⟩ ⟨hr.2.le,hx.2⟩ hux))).elim

end FourCycles.Width.Segment

namespace FourCycles.DoubleParams.Graph

variable {p : DoubleParams} {m x : ℝ} {g : Graph p m}

/-- Positions on the middle leg run downwards from K. -/
theorem High.restricted_of_initial (h : g.High x) (hp : p.regular) (hm : m ≤ p.K)
    (hinit : ∀ (e : g.Leg (-1) p.K p.K g.h) (i : g.Leg (-1) p.K x p.K),
      ∀ᶠ t in 𝓝[>] 0, g.W (e.u t) < g.W (i.u t))
    (test : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.F u ≤ p.F z → p.D u ≤ p.D z →
      p.slope z < p.slope u ∧ ∀ t ∈ Ioc x u, 0 < p.slope t) : g.τ g.h < g.τ x := by
  obtain ⟨⟨e⟩,⟨i⟩⟩ := h.legs
  let a := -(-1 : ℝ) * g.I p.K
  have ha : 0 < a := by
    simpa only [a,neg_neg,one_mul] using g.I_high hp.1 ⟨h.bot.trans_lt h.start,h.stop⟩
  have hs : (-1 : ℝ)^2 = 1 := by norm_num
  let v := e.segment hp hs
  let w := i.segment hp hs
  have h₁ := e.initial ⟨le_rfl,h.stop.le⟩
  have h₂ := i.initial ⟨h.start.le,le_rfl⟩
  have h₃ := e.terminal ⟨h.stop.le,le_rfl⟩ g.Ih
  have h₄ := i.terminal ⟨le_rfl,h.start.le⟩ h.balance
  have hQ (t : ℝ) (ht : t ∈ Ioo 0 a) : 0 < v.Q t := by
    have hz := e.inv.interior ht
    change 0 < (-1 : ℝ) * p.D (e.u t)
    rw [neg_one_mul, neg_pos]
    exact mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans (hp.1.trans hz.1)))
      (div_neg_of_neg_of_pos (g.above _ ⟨hm.trans_lt hz.1,hz.2.le⟩) (p.A_high hp.1 hz.1))
  have hi : ∀ᶠ t in 𝓝[>] 0, v.W t < w.W t := hinit e i
  have hm' : StrictAntiOn i.u (Icc 0 a) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) i.inv.cont
    rw [interior_Icc]
    intro t ht
    change deriv i.u t < 0
    rw [(i.ud hs ht).deriv]
    have hu := i.inv.interior ht
    exact div_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_neg_of_pos (p.Fd_neg (g.lp.trans (i.interior ht).1)
        (p.A_middle ⟨h.floor.trans_lt hu.1,hu.2⟩)) (g.Wp (i.interior ht)))
  have H : ∀ t ∈ Ioo 0 a, v.W t < w.W t := by
    refine v.restricted w ha hQ ?_ hi ?_ ?_
    · simp only [v,w,Leg.segment,h₁,h₂]
    · change g.W (e.u _) ≤ g.W (i.u _)
      rw [h₃,h₄,g.Wh]
      exact g.W_nonneg ⟨h.bot,(h.start.trans h.stop).le⟩
    intro s hs' t ht hα hq
    change (-1 : ℝ) * (p.F p.K - p.F (i.u s)) ≤ -1 * (p.F p.K - p.F (e.u t)) at hα
    change (-1 : ℝ) * p.D (e.u t) ≤ -1 * p.D (i.u s) at hq
    obtain ⟨hd,hs''⟩ := test (e.u t) (e.inv.interior ht) (i.u s) (i.inv.interior hs')
      (by linarith only [hα]) (by linarith only [hq])
    refine ⟨hs'' _ ⟨(i.inv.interior hs').1,le_rfl⟩,hd,?_⟩
    have hit : Ico s a ⊆ Ioo 0 a := fun z hz => ⟨hs'.1.trans_le hz.1,hz.2⟩
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun z hz => (w.Qd z (hit hz)).continuousAt.continuousWithinAt)
    intro z hz
    have hz' := interior_subset hz
    have hu := hit hz'
    rw [(w.Qd z hu).deriv]
    exact div_pos (hs'' _ ⟨(i.inv.interior hu).1,hm'.antitoneOn (Ioo_subset_Icc_self hs')
      (Ioo_subset_Icc_self hu) hz'.1⟩) (w.Wp z hu)
  have hd := v.duration_lt w ha H
  simp only [v,w,Width.Segment.duration, Leg.segment, h₁, h₂, h₃, h₄] at hd
  linarith only [hd]

theorem High.restricted (h : g.High x) (hp : p.regular) (hm : m < p.K)
    (test : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.F u ≤ p.F z → p.D u ≤ p.D z →
      p.slope z < p.slope u ∧ ∀ t ∈ Ioc x u, 0 < p.slope t) : g.τ g.h < g.τ x := by
  apply h.restricted_of_initial hp hm.le _ test
  intro e i
  let a := -(-1 : ℝ) * g.I p.K
  have ha : 0 < a := by
    simpa only [a,neg_neg,one_mul] using g.I_high hp.1 ⟨h.bot.trans_lt h.start,h.stop⟩
  have h₂ := i.initial ⟨h.start.le,le_rfl⟩
  have hc : ContinuousWithinAt i.u (Icc 0 a) 0 := i.inv.cont _ ⟨le_rfl,ha.le⟩
  have hh : Icc 0 a ∈ 𝓝[>] 0 := Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have hl := hc.tendsto.mono_left (nhdsWithin_le_of_mem hh)
  rw [h₂] at hl
  filter_upwards [Ioo_mem_nhdsGT ha,hl.eventually (eventually_gt_nhds hm)] with t ht ht'
  have he := (i.inv.interior ht).2.trans (e.inv.interior ht).1
  exact g.W_decr ⟨ht'.le,(i.interior ht).2.le⟩ ⟨(ht'.trans he).le,(e.interior ht).2.le⟩ he

end FourCycles.DoubleParams.Graph
