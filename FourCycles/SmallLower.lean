module

public import FourCycles.SmallUpper
public import FourCycles.MarkedSwitch

@[expose] public section

/-! # The mixed-residue lower pair for a small negative index (§6) -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

variable {p : DoubleParams} {x y : ℝ}

def Nd (p : DoubleParams) (x : ℝ) :=
  (1+p.q)*(1+p.K)/((1+2*p.q)^2*x^2) + (-2*p.q*p.K)/((1+2*p.q)^2*x^3)
    + p.U/(x-1)^2-(-p.V)/(p.K-x)^2

theorem Nd_eq (hp : p.regular) (hx : x ∈ Ioo 1 p.K) :
    -p.slope x*p.reach x = p.k*p.N x+x*p.Nd x := by
  have hx' := zero_lt_one.trans hx.1
  have hn := hp.2.2.2.2
  rw [p.N_eq hp hx'.ne' hx.1.ne' hx.2.ne]
  unfold slope reach Nd γ B b L A
  field_simp [(sub_neg.mpr hx.2).ne,(sub_pos.mpr hx.2).ne',(sub_pos.mpr hx.1).ne']
  unfold k
  ring

theorem N_has_deriv (hp : p.regular) (hx : x ∈ Ioo 1 p.K) : HasDerivAt p.N (p.Nd x) x := by
  have hh := zero_lt_one.trans hx.1
  have hs := p.S_pos hh
  have he : p.N =ᶠ[𝓝 x] fun t => p.D t/p.S t := by
    filter_upwards [Ioi_mem_nhds hh] with t ht
    rw [D,mul_div_cancel_left₀ _ (p.S_pos ht).ne']
  have hd := ((p.D_deriv hp hh hx.1.ne' hx.2.ne).div (p.S_deriv hh) hs.ne').congr_of_eventuallyEq he
  apply hd.congr_deriv
  have hm := Nd_eq hp hx
  change -p.slope x*(p.A x/x^2) = _ at hm
  unfold Fd D
  field_simp at hm ⊢
  linarith only [hm]

namespace SmallRegion
variable (z : p.SmallRegion)
include z

theorem Nd_falls (hu : 0 < p.U) (hv : p.V < 0) : StrictAntiOn p.Nd (Ioo 1 p.K) := by
  intro x hx y hy hxy
  have h₁ := hx.1
  have h₂ := hy.2
  have h₃ := z.hp.2.2.2.2
  have hk := z.hp.1
  have hq : 0 < 1+p.q := by linarith only [z.hq]
  have hQ : 0 < -2*p.q := by linarith only [z.hQ]
  have hv' := neg_pos.mpr hv
  unfold Nd
  gcongr

theorem near_pole (hx : x ≤ 2) : 0 < 1+p.q*(x-1) := by
  linarith only [z.hq,mul_le_mul_of_nonpos_left hx z.hQ.le]

theorem low_inner (hu : 0 < p.U) (hv : p.V < 0) (hd : 0 < p.PL.d)
    (hx : 1 < x) (hxy : x < y) (hy : y < p.K) (hN : 0 ≤ p.N x)
    (hs : p.slope x ≤ p.γ) : p.slope y < p.slope x := by
  have hq := z.hQ.trans zero_lt_one
  have hk : 0 < p.k := sub_pos.mpr hq
  have h₀ := zero_lt_one.trans hx
  have hx' : x ∈ Ioo 1 p.K := ⟨hx,hxy.trans hy⟩
  have hR {t : ℝ} (ht : t ∈ Ioo 1 p.K) : p.reach t < 0 :=
    div_neg_of_neg_of_pos (p.A_middle ht) (sq_pos_of_pos (zero_lt_one.trans ht.1))
  have hγ : p.slope x < 0 := hs.trans_lt (p.small_gamma z.hp z.hq z.hQ)
  have hn : p.Nd x < 0 := by
    have he := Nd_eq z.hp hx'
    have hm := mul_pos_of_neg_of_neg hγ (hR hx')
    exact neg_of_mul_neg_right (by linarith only [he,hm,mul_nonneg hk.le hN] : x*p.Nd x < 0) h₀.le
  have hr := z.Nd_falls hu hv
  have hmono : StrictAntiOn p.N (Ico x p.K) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (fun t ht => (N_has_deriv z.hp ⟨hx.trans_le ht.1,ht.2⟩).continuousAt.continuousWithinAt)
    rw [interior_Ico]
    intro t ht
    have hi : t ∈ Ioo 1 p.K := ⟨hx.trans ht.1,ht.2⟩
    rw [(N_has_deriv z.hp hi).deriv]
    exact (hr hx' hi ht.1).trans hn
  have near {t : ℝ} (ht : x<t) (ht' : t<p.K) (hc : t ≤ 2) : p.slope t < p.slope x :=
    (p.low_partial z.hp hq hu hv hd).2 _ _ (z.near_pole (ht.le.trans hc)) (z.near_pole hc)
      h₀ ht ht' (.inr hx) (.inr hs)
  have far {t : ℝ} (ht : x ≤ t) (ht' : t < y) (hc : 2 ≤ t) (hs : p.slope t < 0) :
      p.slope y < p.slope t := by
    have hi : t ∈ Ioo 1 p.K := ⟨hx.trans_le ht,ht'.trans hy⟩
    have hi' : y ∈ Ioo 1 p.K := ⟨hx.trans hxy,hy⟩
    have hp := h₀.trans_le ht
    have hpy := h₀.trans hxy
    have he : p.reach t ≤ p.reach y := by
      unfold reach
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hpy)).mpr
      have hj : 0 ≤ t*y-t-y := by
        linarith only [mul_nonneg (sub_nonneg.mpr hc) hpy.le,ht']
      linarith only [mul_pos (sub_pos.mpr ht')
        (add_pos_of_pos_of_nonneg (mul_pos hp hpy) (mul_nonneg (zero_lt_one.trans z.hp.1).le hj))]
    have h₁ := mul_lt_mul_of_pos_left (hmono ⟨ht,hi.2⟩ ⟨hxy.le,hy⟩ ht') hk
    have h₂ := mul_lt_mul_of_pos_left (hr hi hi' ht') hpy
    have h₃ := mul_le_mul_of_nonpos_right ht'.le ((hr.antitoneOn hx' hi ht).trans hn.le)
    apply (mul_lt_mul_iff_left₀ (neg_pos.mpr (hR hi'))).mp
    linarith only [Nd_eq z.hp hi,Nd_eq z.hp hi',h₁,h₂,h₃,mul_le_mul_of_nonpos_left he hs.le]
  rcases le_or_gt y 2 with h | h
  · exact near hxy hy h
  rcases le_or_gt 2 x with h' | h'
  · exact far le_rfl hxy h' hγ
  have hj := near h' (h.trans hy) le_rfl
  exact (far h'.le h le_rfl (hj.trans hγ)).trans hj

end SmallRegion

variable {hp : p.regular} {m : Plane} {r : ℝ}

theorem LowRayData.signs (d : p.LowRayData hp m r) (hm : p.field.eval m=0) (hy : 0 < m.2) :
    (∀ t ∈ Ico d.v.rows.l m.2, 0 < p.R t) ∧
    (∀ t ∈ Icc d.v.rows.l d.v.rows.h, p.R t < 0 ↔ m.2 < t) := by
  have hh := Perko.Chart.visit_high (p := p.chart) d.w hy
  have hmark := Perko.Chart.visit_mark (p := p.chart) d.w hm
  obtain ⟨f⟩ := Perko.Chart.frame.nonempty_span d.w.L p.chart.hor_T
  obtain ⟨g,hl,hu,_⟩ := p.graph_of_span hp d.w.L f hh hmark hm
  have he (t : ℝ) : ((p.chart.backChange.tour d.w.L).z t).2 = (d.w.L.z (-t)).2 := by
    change (p.chart.backChange.map (d.w.L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hh (t : ℝ) (ht : t ∈ Icc d.v.rows.l d.v.rows.h) : t ∈ Icc g.l g.h := by
    have h := d.v.rows.uy t ht
    rw [he] at h
    rw [hl,hu]
    have hl' := f.lo (-(d.v.rows.u t))
    have hu' := f.hi (-(d.v.rows.u t))
    simp only [Perko.Chart.height,h] at hl' hu'
    exact ⟨hl',hu'⟩
  have hlow := (hh _ (left_mem_Icc.mpr d.v.rows.lh.le)).1
  refine ⟨fun t ht => g.below t ⟨hlow.trans ht.1,ht.2⟩,?_⟩
  intro t ht
  refine ⟨fun h => ?_,fun h => g.above t ⟨h,(hh t ht).2⟩⟩
  by_contra! hn
  rcases hn.lt_or_eq with h' | rfl
  · exact h.not_ge (g.below _ ⟨(hh _ ht).1,h'⟩).le
  exact h.ne g.R_mark

theorem SmallRegion.lower_source (z : p.SmallRegion) (d : p.LowRayData hp m r)
    (hm : p.field.eval m=0) (hmark : 1 < m.2) (hu : 0 < p.U) (hv : p.V < 0) (hd : 0 < p.PL.d)
    (hn : deriv (rayReturn p.field m) r = 1) : 0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  let q := d.o
  have hs : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [d.duration hn]
  have hi (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
      q.y t ∈ Ioo 1 p.K ∧ q.curve.input t = p.slope (q.y t) := by
    have hv := q.v.X_interior (hs ht)
    rw [q.height] at hv
    have hy : q.y t ∈ Ioo 1 p.K := by
      change 1 < 1 + 1*q.v.X t ∧ 1 + 1*q.v.X t < p.K
      constructor <;> linarith only [hv.1,hv.2,d.cap]
    exact ⟨hy,q.input hp (hs ht) (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne⟩
  have he (t : ℝ) (ht : t ∈ Ioo 0 d.time) :
      d.i.y t ∈ Ioo 0 1 ∧ d.i.curve.input t = p.slope (d.i.y t) := by
    have hv := d.i.v.X_interior ht
    rw [d.i.height] at hv
    have hy : d.i.y t ∈ Ioo 0 1 := by
      change 0 < 1 + -1*d.i.v.X t ∧ 1 + -1*d.i.v.X t < 1
      constructor <;> linarith only [hv.1,hv.2,d.v.rows.low]
    exact ⟨hy,d.i.input hp ht hy.1 hy.2.ne (hy.2.trans hp.1).ne⟩

  obtain ⟨hbelow,habove⟩ := d.signs hm (zero_lt_one.trans hmark)
  have hsig (t : ℝ) (ht : t ∈ Ioo 0 d.time) : 0 < q.curve.σ t ↔ m.2 < q.y t := by
    have hr : q.y t ∈ Icc d.v.rows.l d.v.rows.h := by
      have hh := (q.v.X_interior (hs ht)).2
      rw [q.height] at hh
      exact ⟨d.v.middle.1.le.trans (hi t ht).1.1.le,by change 1+1*q.v.X t ≤ _; linarith only [hh]⟩
    have hd := sigma_force q (hs ht) (zero_lt_one.trans (hi t ht).1.1)
    change 0 < q.curve.σ t ↔ 1*p.R (q.y t) < 0 at hd
    rw [one_mul,habove _ hr] at hd
    exact hd
  have hdec : StrictAntiOn q.y (Ioo 0 d.time) := by
    intro s hs' t ht hst
    change 1 + 1*q.v.X t < 1+1*q.v.X s
    linarith only [row_decreasing q.v (hs hs') (hs ht) hst]
  have hinc : StrictMonoOn d.i.y (Ioo 0 d.time) := by
    intro s hs' t ht hst
    change 1 + -1*d.i.v.X s < 1+-1*d.i.v.X t
    linarith only [row_decreasing d.i.v hs' ht hst]
  obtain ⟨hlow,hdecr⟩ := p.low_partial hp (z.hQ.trans zero_lt_one) hu hv hd
  have hz : d.i.curve.z d.time = q.curve.z d.time := by
    change d.i.v.z (Return.EnergyArc.loss d.s.i d.v.E) = q.v.z d.time
    have hm := d.s.identity.eq_of_nhds
    simp only [Function.comp_apply,d.w.ret.fixed,d.s.initial] at hm
    exact d.i.v.data.1.trans ((congrArg (fun y => Response.z (Real.sqrt (2*d.v.E))
      (Real.sqrt (2*y))) hm).trans (q.v.data.1.symm.trans
        (congrArg q.v.z (d.duration hn).symm)))

  apply d.curvature_pos hn
  apply marked_compare (i := q.curve) (e := d.i.curve) (d.duration hn) d.i.v.duration_pos _ _ _ _ hz.symm
  · intro t ht
    rw [(he t ht).2]
    exact ((hlow _ (he t ht).1).trans (p.gamma_lt hp)).le
  · intro t ht
    have h := (d.i.v.X_interior ht).2
    rw [d.i.height] at h
    have hh := hbelow (d.i.y t) ⟨by change _ ≤ 1 + -1*d.i.v.X t; linarith only [h],(he t ht).1.2.trans hmark⟩
    apply (sigma_force d.i ht (he t ht).1.1).mpr
    change -1*p.R (d.i.y t)<0
    linarith only [hh]
  · intro s t h₁ h₂ h₃ hσ
    have hs' : s ∈ Ioo 0 d.time := ⟨h₁,h₂.trans h₃⟩
    have ht : t ∈ Ioo 0 d.time := ⟨h₁.trans h₂,h₃⟩
    by_contra! h
    exact hσ.not_gt ((hsig s hs').mpr (((hsig t ht).mp h).trans (hdec hs' ht h₂)))
  intro s t h₁ h₂ h₃ hσ hle
  have hs' : s ∈ Ioo 0 d.time := ⟨h₁,h₂.trans h₃⟩
  have ht : t ∈ Ioo 0 d.time := ⟨h₁.trans h₂,h₃⟩
  rw [(he s hs').2,(hi s hs').2] at hle
  rw [(he t ht).2,(hi t ht).2]
  have h₄ := hlow _ (he t ht).1
  rcases le_or_gt p.γ (p.slope (q.y t)) with hc | hc
  · exact h₄.trans_le hc
  have hq := (hi t ht).1
  have hr := (sigma_force q (hs ht) (zero_lt_one.trans hq.1)).mp hσ
  change 1*p.R (q.y t) < 0 at hr
  rw [one_mul] at hr
  have hN : 0 ≤ p.N (q.y t) := (div_pos_of_neg_of_neg hr (p.A_middle hq)).le
  have h₅ := z.low_inner hu hv hd hq.1 (hdec hs' ht h₂) (hi s hs').1.2 hN hc.le
  have h₆ := hdecr _ _ (z.near_pole ((he s hs').1.2.le.trans one_le_two))
    (z.near_pole ((he t ht).1.2.le.trans one_le_two)) (he s hs').1.1 (hinc hs' ht h₂)
    ((he t ht).1.2.trans hp.1) (.inl (he t ht).1.2) (.inl h₄.le)
  exact (h₆.trans_le hle).trans h₅

end FourCycles.DoubleParams
