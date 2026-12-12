module

public import FourCycles.SourceRadial
public import FourCycles.DefiniteSource

@[expose] public section

/-!
# The small section in the upper oblique direction (§11.2)

Positivity of the new ordinate at the old damping section forces
the mean of the two damping preimages above that section. Their
product around the section is positive, so both lie above it.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Definite.Direction
open Oblique
variable {p : Params} (d : Direction p)

theorem section_pos (hp : p.saddleRange) (hf : p.field.upperFour) : 0 < d.Y p.A := by
  obtain ⟨m,hm,_,hnum⟩ := hf
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hnum
  obtain ⟨z,hz,hmo,⟨T,ht,hp'⟩,rfl⟩ := hΓ.1.1
  let L : Loop p.field := ⟨z,hz,hmo,T,ht,hp'⟩
  obtain ⟨a⟩ := Saddle.nonempty_twoArcs_of_range hp.1 hp.2.2.2 L hm hΓ.2.2
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc a.ab.le L.continuous.snd.continuousOn
    ⟨a.straddle.1.le,a.straddle.2.le⟩
  change (L.z t).2 = p.A at he
  have ht' : t ∈ Ioo a.a a.b := ⟨ht.1.lt_of_ne (fun h => a.straddle.1.ne (h.symm ▸ he)),
    ht.2.lt_of_ne (fun h => a.straddle.2.ne' (h ▸ he))⟩
  have hv := a.rising t ht'
  rw [Params.field_eval] at hv
  have hu : -p.t < (L.z t).1 := by
    apply (mul_lt_mul_iff_left₀ hp.1).mp
    simp only [he,div_eq_mul_inv] at hv
    unfold Params.t
    linarith only [hv]
  have hy := ordinate_pos p d.r d.root d.det.ne' hΓ.1.1 (enclosed_good (L := L) hΓ.2.2 hΓ.2.1)
    hm hΓ.2.2 (z := L.z t) (.inl (mem_range_self _))
  simp only [chart,d.σ_eq,one_mul,he] at hy
  simp only [Y,ordinate,chart,d.σ_eq,zeroTraceLine,one_mul]
  linarith only [hy,hu]

theorem high_roots {s t : ℝ} (hst : s < t) (hb : 0 < d.v.B) (hy : 0 < d.Y p.A)
    (hd : d.v.d = -d.v.B*(s+t)) (hg : d.P*d.v.g = -d.v.B*s*t)
    (ha : p.α < 0) (hr : p.A*d.r < p.t) : p.A < d.X s := by
  have hQ : c p d.r*d.v.q = d.r := mul_div_cancel₀ _ d.det.ne'
  have hsum : 2*p.A < d.X s+d.X t := by
    by_contra! hn
    have hle : 0 < p.A + p.t*(d.v.q-p.q)*(p.A-1) + p.t*d.v.B*(p.A+1) := by
      rw [d.shift hd] at hy
      have h := pos_of_mul_pos_right hy d.Hpos.le
      linarith only [h,mul_le_mul_of_nonneg_left hn (mul_pos d.tpos hb).le]
    have he : c p d.r*(p.A + p.t*(d.v.q-p.q)*(p.A-1)+p.t*d.v.B*(p.A+1)) =
        p.A*d.r-p.t := by
      rw [d.B_eq]
      linear_combination p.A*hQ-p.t*d.detQ+p.A*c p d.r*(d.v.q-1)*p.t_mul d.den.ne'
    linarith only [mul_pos d.det hle,he,hr]
  have hhigh : p.A < d.X t := by linarith only [hsum,d.X_mono hst]
  have hv : 0 < d.divpoly p.A := by
    unfold divpoly
    linarith only [mul_neg_of_neg_of_pos ha (show 0 < p.A+1 by linarith [d.A])]
  rw [d.divpoly_roots hd hg] at hv
  exact sub_neg.mp (neg_of_mul_neg_right (neg_of_mul_pos_left hv (sub_neg.mpr hhigh).le) (d.Nsign.mpr hb).le)

theorem small_section (H : Below) (hp : p.saddleRange) (ha : p.α < 0) (hr : p.A*d.r < p.t)
    (hq : 1 < d.v.q) (ht : 0 < d.v.B) (hd : d.regular) : ¬p.field.upperFour := by
  intro hf
  have hy := d.section_pos hp hf
  rcases d.classify hd hf with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · have hst := (neg_neg_of_pos w.hs).trans w.hr
    have ho := d.high_roots hst ht hy (by linarith only [w.sum])
      (by change (1+2*d.v.q)*_ = _;linarith only [w.prod]) ha hr
    have hh := d.Y_diff (d.X (-w.s)) p.A
    rw [d.YX] at hh
    linarith only [hh,w.hs,hy,mul_pos d.Hpos (sub_pos.mpr ho)]
  have hlow := d.high_roots w.hrs ht hy w.sum w.prod ha hr
  have hhigh := hlow.trans (d.X_mono w.hrs)
  let v := w.params
  have hv := d.double_reg w hq.ne'
  have hqt := (sub_pos.mp d.k).trans hq
  have hL : 0 < v.L := by
    rw [d.double_L w]
    exact div_pos (mul_pos (sub_pos.mpr hqt) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_pos ht))
  obtain ⟨k,hk,hi,ho⟩ := d.double_values w
  obtain ⟨hl,hh⟩ := d.double_zero w
  have hU : v.U < 0 := neg_of_mul_neg_right
    (hi.symm ▸ (d.negative hl w.hr.ne' (by linarith [d.A])).mpr hlow) hk.le
  have hV : 0 < v.V := pos_of_mul_pos_right
    (ho.symm ▸ neg_pos.mpr ((d.negative hh (w.hr.trans w.hrs).ne' (by linarith [d.A])).mpr hhigh)) hk.le
  obtain ⟨m,hy,_,hnum⟩ := hf
  let a := w.change.map (d.change.map m)
  have hh := Perko.Chart.strong_mark hnum
  have hm : 0 < a.2 := by rw [w.ordinate]; exact div_pos (d.upper ((disk_marks p.field).subset_good hh) hy) w.hr
  have hc : 4 ≤ (v.field.hyperbolicNest a).encard :=
    (d.many _ hnum).trans (w.change.hyperbolic_le _ (w.matrix.linear.contDiff.add contDiff_const))
  have htrace : v.field.trace a < 0 := by
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg ((source_iff hp hy hnum).1.mpr ha)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) w.hr)
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hc
  have he := v.trace_at_zero hv a hΓ.2.1
  unfold DoubleParams.A at he
  have hs : 0 < (a.2-1)*(a.2-v.K) := by linarith only [he,mul_neg_of_neg_of_pos htrace hm]
  rcases mul_pos_iff.mp hs with hh | hh
  · obtain ⟨g,_⟩ := v.graph_of_nest hv hm hΓ
    have hK := sub_pos.mp hh.2
    obtain ⟨_,hw⟩ := g.high_active hv.1 hK
    exact hV.not_gt (g.V_neg hv.1 (hw.bot.trans_lt hw.start).le hK)
  exact H v hv hq hL hU hV a hm (sub_neg.mp hh.1) hc

theorem small_source (H : Below) (hp : p.saddleRange) (ha : p.α < 0) (hr : p.A*d.r < p.t)
    (hq : 1 < d.v.q) (ht : 0 < d.v.B) : ¬p.field.upperFour := by
  intro hf
  obtain ⟨t,hu,hreg,hfour⟩ :=
    (eventually_mem_nhdsWithin.and (d.eventual_regular.and ((shift_four hf).filter_mono nhdsWithin_le_nhds))).exists
  have hα : (Definite.shift p t).α < 0 := by
    have hv : (Definite.shift p t).R p.A = p.R p.A+t := by
      simp only [Params.R, Params.xNull, Definite.shift]
      ring
    change -(Definite.shift p t).R p.A/(1+p.A) < 0
    rw [hv]
    have hh : 0 < 1+p.A := by linarith [d.A]
    have hv' := (div_lt_iff₀ hh).mp ha
    change 0 < t at hu
    exact div_neg_of_neg_of_pos (by linarith only [hu,hv']) hh
  exact (d.shifted t).small_section H hp hα hr hq ht hreg hfour

end FourCycles.Definite.Direction

namespace FourCycles.Oblique
variable {p : Params}

theorem plus_large (hp : p.indefinite) :
    0 < plus p ∧ 1 < p.k*plus p ∧ p.k*(plus p)^2-plus p = p.C := by
  have hk := Saddle.k_pos p hp
  have hC := hp.2.1
  have hd : 1 < disc p := by
    unfold disc
    linarith only [mul_pos hk hC]
  have he := Real.sq_sqrt (zero_lt_one.trans hd).le
  have hv : 1 < Real.sqrt (disc p) := by nlinarith only [he,hd,Real.sqrt_nonneg (disc p)]
  have hu : 2*p.k*plus p=1+Real.sqrt (disc p) := mul_div_cancel₀ _ (by positivity)
  refine ⟨by unfold plus;positivity,by linarith only [hu,hv],?_⟩
  unfold plus
  field_simp
  change Real.sqrt (disc p)^2 = 1+4*p.k*p.C at he
  linarith only [he]

theorem plus_high (hp : p.indefinite) (hc : 0 < c p (plus p)) :
    1 < Q p (plus p) ∧ 0 < mixed p (plus p) := by
  obtain ⟨hr,ht,_⟩ := plus_large hp
  have hq := hp.2.2.2
  have hv : 1 < p.q*Q p (plus p) := by
    rw [Q,←mul_div_assoc,one_lt_div hc]
    unfold Params.k at ht
    unfold c
    linarith only [ht]
  have hQ : 0 < Q p (plus p) := div_pos hr hc
  rw [mixed,σ,ite_eq_right hc.not_gt,one_mul]
  constructor <;> linarith only [hv,hq,mul_lt_mul_of_pos_right hq hQ]

theorem critical_of_section (hp : p.indefinite) (hc : 0 < c p (plus p))
    (hA : p.t ≤ p.A*plus p) : Saddle.Source.boundC p ≤ p.C ∧ 1/2-p.q ≤ p.p := by
  have hk := Saddle.k_pos p hp
  have hq := hp.2.2.1
  have hP : 0 < 1+2*p.q := by linarith
  have ht : 0 < p.t := inv_pos.mpr hP
  obtain ⟨hr,hu,he⟩ := plus_large hp
  constructor
  · have hx : p.t/p.A ≤ plus p := (div_le_iff₀ hp.1).mpr (by linarith only [hA])
    have hv := mul_nonneg (sub_nonneg.mpr hx) (add_nonneg (sub_nonneg.mpr hu.le)
      (mul_pos hk (div_pos ht hp.1)).le)
    unfold Saddle.Source.boundC
    linarith only [he,hv]
  rcases le_or_gt (1/2) p.q with h | h
  · exact (sub_nonpos.mpr h).trans (div_pos hp.1 (by linarith [hp.1])).le
  have hv := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-2*p.q by linarith)
  have hcoef := mul_pos hp.1 hc
  unfold c at hcoef
  have hh : (1-2*p.q)*p.t < p.A := by linarith only [hv,hcoef]
  rw [Params.p,le_div_iff₀ (show 0 < 1+p.A by linarith [hp.1])]
  linarith only [mul_lt_mul_of_pos_right hh hP,congrArg (fun t => (1-2*p.q)*t) (p.t_mul hP.ne')]

theorem high_source_positive (H : Definite.Below) (hp : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hc : 0 < c p (plus p)) : ¬p.field.upperFour := by
  rcases le_or_gt p.t (p.A*plus p) with h | h
  · obtain ⟨h₁,h₂⟩ := critical_of_section hp hc h
    exact Params.source_no_four_critical hp ha hq h₁ h₂
  obtain ⟨h₁,h₂⟩ := plus_high hp hc
  let d : Definite.Direction p := ⟨plus p,hp.1,hp.2.2.1,Saddle.k_pos p hp,(plus_large hp).2.2,
    hc,zero_lt_one.trans h₁,h₂.ne'⟩
  exact d.small_source H (p.saddleRange_of_cases (.inl hp)) ha h h₁ h₂

theorem high_source_remaining (H : Definite.Below) (hp : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hf : p.field.upperFour) :
    p.q < 1/2 ∧ p.q/(1-2*p.q)^2 ≤ p.C ∧ p.A < p.k/(1+p.q) := by
  have hA := lt_of_not_ge fun h => Params.source_no_four_nonpositive hp ha hq h hf
  have hc := le_of_not_gt fun h => high_source_positive H hp ha hq h hf
  obtain ⟨hr,hu,he⟩ := plus_large hp
  unfold c at hc
  have hneg := neg_of_mul_neg_left (show (2*p.q-1)*plus p < 0 by linarith only [hc]) hr.le
  have hpos : 0 < 1-2*p.q := by linarith
  refine ⟨by linarith,(div_le_iff₀ (sq_pos_of_pos hpos)).mpr ?_,hA⟩
  have hv := mul_nonneg (show 0 ≤ (1-2*p.q)*plus p-1 by linarith only [hc])
    (show 0 ≤ (1-2*p.q)*p.k*plus p+p.q by
      have := Saddle.k_pos p hp
      positivity)
  unfold Params.k at hv he
  linarith only [hv,congrArg (fun z => (1-2*p.q)^2*z) he]

end FourCycles.Oblique
