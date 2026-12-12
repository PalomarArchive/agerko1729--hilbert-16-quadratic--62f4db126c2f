module

public import FourCycles.DoubleCurvature

@[expose] public section

/-!
# A mark on a damping zero (§§7–9)

A vanished active residue removes the pole. A local bound on
the width differential inequality replaces the initial comparison
from strict restoring signs across the root.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Width.Segment

variable {a : ℝ} (e i : Segment a)

private def coefficient (Q : ℝ → ℝ) (t : ℝ) :=
  Q t / (i.Z t * e.Z t) * (i.W t + e.W t) *
    (1/4 + (a-t)^2/(i.W t * e.W t)^2)

private theorem width_deriv {Q : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 a) (he : e.Q t = Q t) :
    HasDerivAt (i.W-e.W) ((Q t-i.Q t)/i.Z t + e.coefficient i Q t * (i.W t-e.W t)) t := by
  have h₁ := (i.Wp t ht).ne'
  have h₂ := (e.Wp t ht).ne'
  have h₃ := (i.Zp t ht).ne'
  have h₄ := (e.Zp t ht).ne'
  have hz : (i.W t+e.W t)*(1/4 + (a-t)^2/(i.W t * e.W t)^2)*(i.W t-e.W t) =
      i.Z t-e.Z t := by
    rw [i.Ze t ht,e.Ze t ht]
    field_simp
    ring
  refine ((i.Wd t ht).sub (e.Wd t ht)).congr_deriv ?_
  rw [he,coefficient,mul_assoc (Q t / _) _ _,mul_assoc (Q t / _) _ _,hz]
  field_simp
  ring

/-- At a regular common section, strict initial force order
gives the opposite strict order for widths. -/
theorem starts (ha : 0 < a) {Q : ℝ → ℝ} (hc : ContinuousWithinAt Q (Icc 0 a) 0)
    (hw : e.W 0 = i.W 0) (hp : 0 < e.W 0) (hz : 0 < e.Z 0) (hz' : 0 < i.Z 0)
    (hec : ContinuousWithinAt e.Z (Icc 0 a) 0) (hic : ContinuousWithinAt i.Z (Icc 0 a) 0)
    (hQ : ∀ᶠ t in 𝓝[>] 0, e.Q t = Q t ∧ i.Q t < Q t) :
    ∀ᶠ t in 𝓝[>] 0, e.W t < i.W t := by
  have hm : Icc 0 a ∈ 𝓝[>] 0 := Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have hcw := e.Wc 0 ⟨le_rfl,ha.le⟩
  have hcw' := i.Wc 0 ⟨le_rfl,ha.le⟩
  have hp' := hw ▸ hp
  let B := e.coefficient i Q
  have hB : ContinuousWithinAt B (Icc 0 a) 0 := by
    unfold B coefficient
    exact ((hc.div (hic.mul hec) (mul_ne_zero hz'.ne' hz.ne')).mul (hcw'.add hcw)).mul
      (continuousWithinAt_const.add (((continuousWithinAt_const.sub continuousWithinAt_id).pow 2).div
        ((hcw'.mul hcw).pow 2) (pow_ne_zero _ (mul_ne_zero hp'.ne' hp.ne'))))
  let M := B 0 + 1
  have hbound := (hB.tendsto.mono_left (nhdsWithin_le_of_mem hm)).eventually
    (eventually_lt_nhds (show B 0 < M by unfold M; linarith))
  obtain ⟨b,hb,hab⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 a from Ioo_mem_nhdsGT ha).and (hQ.and hbound))
  have hb' := (hab ⟨hb,le_rfl⟩).1.2
  let E := fun t => Real.exp (-M*t)
  let F := E * (i.W-e.W)
  have hE (t : ℝ) : HasDerivAt E (E t*(-M)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-M)).exp
  have hF : ContinuousOn F (Icc 0 b) :=
    (show ContinuousOn E (Icc 0 b) from fun t _ => (hE t).continuousAt.continuousWithinAt).mul
      ((i.Wc.sub e.Wc).mono (Icc_subset_Icc_right hb'.le))
  have h₀ : 0 ≤ F 0 := by simp [F,hw]
  have hh (t : ℝ) (ht : t ∈ Ioo 0 b) (hf : F t ≤ 0) : 0 < deriv F t := by
    obtain ⟨ht',⟨he,hi⟩,h⟩ := hab ⟨ht.1,ht.2.le⟩
    have he' : 0 < E t := Real.exp_pos _
    have hwi : i.W t-e.W t ≤ 0 := nonpos_of_mul_nonpos_right hf he'
    have hd : HasDerivAt F
        (E t*((Q t-i.Q t)/i.Z t+(B t-M)*(i.W t-e.W t))) t := by
      refine ((hE t).mul (e.width_deriv i ht' he)).congr_deriv ?_
      simp only [B,Pi.sub_apply]
      ring
    rw [hd.deriv]
    exact mul_pos he' (add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hi) (i.Zp t ht'))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) hwi))
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  exact sub_pos.mp (pos_of_mul_pos_right (Excursion.positive_after hF h₀ hh t ht) (Real.exp_pos _).le)

end FourCycles.Width.Segment

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

theorem Graph.R_mark {p : DoubleParams} {m : ℝ} (g : Graph p m) : p.R m = 0 := by
  have hm := (g.lp.trans g.mark.1).ne'
  have hc : ContinuousAt p.R m := by
    unfold R Perko.Chart.R Poly.eval
    fun_prop
  rcases lt_trichotomy (p.R m) 0 with h | h | h
  · have he := hc.tendsto.eventually (eventually_lt_nhds h)
    have hh : ∀ᶠ t in 𝓝[<] m, t ∈ Ioo g.l m := Ioo_mem_nhdsLT g.mark.1
    obtain ⟨t,ht,hv⟩ := (hh.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact (hv.not_gt (g.below t ⟨ht.1.le,ht.2⟩)).elim
  · exact h
  · have he := hc.tendsto.eventually (eventually_gt_nhds h)
    have hh : ∀ᶠ t in 𝓝[>] m, t ∈ Ioo m g.h := Ioo_mem_nhdsGT g.mark.2
    obtain ⟨t,ht,hv⟩ := (hh.and (he.filter_mono nhdsWithin_le_nhds)).exists
    exact (hv.not_gt (g.above t ⟨ht.1,ht.2.le⟩)).elim

theorem Graph.low_weak_exclusion {p : DoubleParams} (g : Graph p 1)
    (hp : p.regular) (hq : p.q < 0) (hl : p.L ≤ 0) : False := by
  have hu : p.U = 0 := by rw [U,g.R_mark,zero_div]
  obtain ⟨c,h⟩ : ∃ c, g.Low c := by
    rcases g.split hp.1 with h | h | ⟨c,h,_⟩
    · exact ⟨_,h⟩
    · exact (h.floor.not_gt g.mark.1).elim
    · exact ⟨_,h⟩
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low hp.1 he.2
  have hde : 0 < p.D e := mul_pos (p.S_pos hep) (div_pos (g.below _ ⟨he.1.le,he.2⟩) hea)
  have hhe := p.low_H_pos hp hq ⟨hep,he.2⟩ hde
  have hH (z : ℝ) : p.H z = p.L/p.k + p.V/(p.K-z) := by rw [p.H_low,hu,zero_div,add_zero]
  have hv : 0 < p.V := by
    have hb := div_nonpos_of_nonpos_of_nonneg hl (show 0 ≤ p.k from sub_nonneg.mpr (hq.trans zero_lt_one).le)
    rw [hH] at hhe
    exact (div_pos_iff_of_pos_right (sub_pos.mpr (he.2.trans hp.1))).mp (by linarith)
  have h₁ := p.S_incr (hq.trans zero_lt_one) hep (he.2.trans hi.1)
  have h₂ : p.H e ≤ p.H i := by
    rw [hH,hH]
    exact add_le_add_right (div_le_div_of_nonneg_left hv.le (sub_pos.mpr (hi.2.trans_le h.cap))
      (sub_le_sub_left (he.2.trans hi.1).le p.K)) _
  have hh := (mul_lt_mul_of_pos_right h₁ hhe).trans_le (mul_le_mul_of_nonneg_left h₂ (p.S_pos hip).le)
  rw [p.H_eq hp hep hea.ne',p.H_eq hp hip hia.ne,hf] at hh
  exact hd.not_gt (by linarith only [hh])

def smooth (y : ℝ) := (p.γ-p.L)*p.F y + p.ψ y

theorem smooth_eq (hp : p.regular) (hv : p.V = 0) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    -p.D y = p.smooth y := by rw [p.D_ψ hp hy hn,hv,zero_mul,zero_div,add_zero,smooth]

theorem smooth_deriv (hp : p.regular) {y : ℝ} (hy : 1 < y) :
    HasDerivAt p.smooth (p.vd y * ((p.γ-p.L)*p.f₁ y + p.ψ₁ y)) y := by
  refine (((p.F_deriv_v hp (zero_lt_one.trans hy)).const_mul (p.γ-p.L)).add
    (p.ψ_deriv hp hy)).congr_deriv ?_
  ring

theorem high_weak_test (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hv : p.V = 0) (hH : 0 < p.γ - p.L)
    {i e : ℝ} (hi : i ∈ Ioo 1 p.K) (he : p.K < e)
    (hf : p.F i ≤ p.F e) (hd : p.D i ≤ p.D e) :
    p.slope e < p.slope i ∧ ∀ t ∈ Ioc 1 i, 0 < p.slope t := by
  have he' := hp.1.trans he
  have hψ : p.ψ e ≤ p.ψ i := by
    have h₁ := p.smooth_eq hp hv hi.1 hi.2.ne
    have h₂ := p.smooth_eq hp hv he' he.ne'
    unfold smooth at h₁ h₂
    linarith only [hd,h₁,h₂,mul_le_mul_of_nonneg_left hf hH.le]
  obtain ⟨ha,hb,hc⟩ := p.means_le hp hq hQ hu hl hi.1 (hi.2.trans he) hf hψ
  have hfi (t : ℝ) (ht : t ∈ Ioo 1 p.K) : 0 < p.f₁ t :=
    div_pos (neg_pos.mpr (p.A_middle ht)) (zero_lt_one.trans ht.1)
  have hfe : 0 < -p.f₁ e := (hfi i hi).trans ha
  have hdiv : p.ψ₁ e / p.f₁ e < p.ψ₁ i / p.f₁ i := by
    rw [← neg_div_neg_eq (p.ψ₁ e)]
    exact (div_lt_div_of_pos_right hb hfe).trans_le
      (div_le_div_of_nonneg_left hc.le (hfi i hi) ha.le)
  have hh (t : ℝ) (ht : 1 < t) (hn : t ≠ p.K) :
      p.slope t = p.γ - p.L + p.ψ₁ t / p.f₁ t := by
    rw [p.slope_ψ hp ht hn,hv,mul_zero,zero_mul,zero_div,sub_zero]
  constructor
  · rw [hh e he' he.ne',hh i hi.1 hi.2.ne]
    linarith only [hdiv]
  intro t ht
  have ht' : t ∈ Ioo 1 p.K := ⟨ht.1,ht.2.trans_lt hi.2⟩
  have hpos := hc.trans_le ((p.ψ₁_decr hq hQ hp.1 hu hl).antitoneOn ht.1 hi.1 ht.2)
  rw [hh t ht.1 ht'.2.ne]
  exact add_pos hH (div_pos hpos (hfi t ht'))

theorem smooth_sign (hp : p.regular) (hs : p.ψ₁ p.K < 0) :
    ∀ᶠ t in 𝓝 p.K, (t < p.K → p.smooth t < p.smooth p.K) ∧
      (p.K < t → p.smooth p.K < p.smooth t) := by
  let f := fun y => p.smooth y - p.smooth p.K
  have h : 0 < deriv f p.K := by
    have hd := ((p.smooth_deriv hp hp.1).sub_const (p.smooth p.K)).deriv
    change deriv f p.K = _ at hd
    rw [hd, show p.f₁ p.K = 0 by simp [f₁,A],mul_zero,zero_add]
    exact mul_pos_of_neg_of_neg (p.vd_neg (zero_lt_one.trans hp.1)) hs
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos h (sub_self _)] with t ht
  constructor
  · intro h'
    rw [sign_neg (sub_neg.mpr h'),sign_eq_neg_one_iff] at ht
    exact sub_neg.mp ht
  · intro h'
    rw [sign_pos (sub_pos.mpr h'),sign_eq_one_iff] at ht
    exact sub_pos.mp ht

theorem Graph.High.weak_start {p : DoubleParams} {g : Graph p p.K} {x : ℝ} (h : g.High x)
    (hp : p.regular) (hv : p.V = 0) (hh : p.ψ₁ p.K < 0)
    (e : g.Leg (-1) p.K p.K g.h) (i : g.Leg (-1) p.K x p.K) :
    ∀ᶠ t in 𝓝[>] 0, g.W (e.u t) < g.W (i.u t) := by
  let a := -(-1 : ℝ) * g.I p.K
  have ha : 0 < a := by
    simpa only [a,neg_neg,one_mul] using g.I_high hp.1 ⟨h.bot.trans_lt h.start,h.stop⟩
  have hs : (-1 : ℝ)^2 = 1 := by norm_num
  let v := e.segment hp hs
  let w := i.segment hp hs
  have h₁ := e.initial ⟨le_rfl,h.stop.le⟩
  have h₂ := i.initial ⟨h.start.le,le_rfl⟩
  have he : ContinuousWithinAt e.u (Icc 0 a) 0 := e.inv.cont _ ⟨le_rfl,ha.le⟩
  have hi : ContinuousWithinAt i.u (Icc 0 a) 0 := i.inv.cont _ ⟨le_rfl,ha.le⟩
  have hmem : Icc 0 a ∈ 𝓝[>] 0 := Filter.mem_of_superset (Ioo_mem_nhdsGT ha) Ioo_subset_Icc_self
  have he' := he.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  have hi' := hi.tendsto.mono_left (nhdsWithin_le_of_mem hmem)
  rw [h₁] at he'
  rw [h₂] at hi'
  have hc : ContinuousWithinAt (p.smooth ∘ e.u) (Icc 0 a) 0 :=
    (p.smooth_deriv hp (h₁.symm ▸ hp.1)).continuousAt.comp_continuousWithinAt he
  have hzc : ContinuousOn g.Z (Icc g.l g.h) := (g.u.vc.mul g.d.vc).neg
  have hW := g.Wp g.mark
  have hZ := g.Zp g.mark
  apply v.starts w ha hc
    (by simp only [v,w,Leg.segment,Function.comp_apply,h₁,h₂])
    (by simpa only [v,Leg.segment,Function.comp_apply,h₁] using hW)
    (by simpa only [v,Leg.segment,Function.comp_apply,h₁] using hZ)
    (by simpa only [w,Leg.segment,Function.comp_apply,h₂] using hZ)
    ((hzc.comp e.inv.cont e.closed) _ ⟨le_rfl,ha.le⟩)
    ((hzc.comp i.inv.cont i.closed) _ ⟨le_rfl,ha.le⟩)
  filter_upwards [Ioo_mem_nhdsGT ha,he'.eventually (p.smooth_sign hp hh),
    hi'.eventually (p.smooth_sign hp hh)] with t ht ht' ht''
  have hu := e.inv.interior ht
  have hz := i.inv.interior ht
  change -1*p.D (e.u t) = p.smooth (e.u t) ∧ -1*p.D (i.u t) < p.smooth (e.u t)
  rw [neg_one_mul,neg_one_mul,p.smooth_eq hp hv (hp.1.trans hu.1) hu.1.ne',
    p.smooth_eq hp hv (h.floor.trans_lt hz.1) hz.2.ne]
  exact ⟨rfl,(ht''.1 hz.2).trans (ht'.2 hu.1)⟩

theorem Graph.High.weak_attracts {p : DoubleParams} {g : Graph p p.K} {x : ℝ} (h : g.High x)
    (hp : p.regular) (hq : -1 < p.q) (hQ : p.q < 1)
    (hu : 0 < p.U) (hl : p.L ≤ 0) (hH : 0 < p.γ-p.L) : g.τ g.h < g.τ x := by
  have hv : p.V = 0 := by rw [V,g.R_mark,neg_zero,zero_div]
  have hh : p.ψ₁ p.K < 0 := by
    by_contra! hh
    obtain ⟨i,hi,e,he,hf,hd⟩ := h.force hp
    have hi' := h.floor.trans_lt hi.1
    have he' := hp.1.trans he.1
    have h₁ := p.Ψ_gap hp hq hQ hu hl 0 (by simpa [Ψ₁] using hh) ⟨hi',hi.2⟩ he.1 hf
    have h₂ := p.smooth_eq hp hv hi' hi.2.ne
    have h₃ := p.smooth_eq hp hv he' he.1.ne'
    unfold smooth at h₂ h₃
    rw [hf] at h₂
    simp only [Ψ,zero_mul,add_zero] at h₁
    linarith only [hd,h₁,h₂,h₃]
  apply h.restricted_of_initial hp le_rfl (h.weak_start hp hv hh)
  intro z hz u huc hf hd
  obtain ⟨h₁,h₂⟩ := p.high_weak_test hp hq hQ hu hl hv hH ⟨h.floor.trans_lt huc.1,huc.2⟩ hz.1 hf hd
  exact ⟨h₁,fun t ht => h₂ t ⟨h.floor.trans_lt ht.1,ht.2⟩⟩

theorem Graph.small_weak_attracts {p : DoubleParams} (g : Graph p p.K) (hp : p.regular)
    (hq : -1 < p.q) (hQ : p.q < 0) (hu : 0 < p.U) (hl : p.L ≤ 0)
    (hH : 0 < p.γ-p.L) : g.exponent < 0 := by
  exact g.exponent_neg hp.1 (fun _ h => h.secondary hp hQ hl hp.1)
    (fun _ h => h.weak_attracts hp hq (hQ.trans zero_lt_one) hu hl hH)

end FourCycles.DoubleParams
