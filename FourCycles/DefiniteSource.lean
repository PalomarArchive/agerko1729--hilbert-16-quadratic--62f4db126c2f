module

public import FourCycles.DefiniteLarge

@[expose] public section

/-!
# A source in the smaller saddle chart

For nonnegative inactive residue the equal-height test forces the
sum of residues to be positive. In the node chart this puts both
damping preimages above the old negative root. A single positive
root and a mark above both positive roots are impossible.
-/

open Set
namespace FourCycles.Definite
noncomputable section
open Saddle
variable {p : Params}

theorem matched (hp : p.saddleRange) (hf : p.field.upperFour) : Saddle.matched p := by
  obtain ⟨m,hy,_,hn⟩ := hf
  exact (regular_nest hp hy).matched (Perko.Chart.strong_mark hn)

private theorem terms (hp : p.saddleRange) (hq : 0 < p.q) (hf : p.field.upperFour) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧
      p.θ*(S p n-S p l) = p.β*(J p n-J p l)+p.α*(pole p n-pole p l) := by
  obtain ⟨l,n,hl,hi,ho,he,hw⟩ := (matched hp hf).1
  have hn := hp.1.trans ho
  rw [height_eq p (by linarith)] at he
  have hF : F p l = F p n := by linarith only [he]
  have h₁ := force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hl hi.ne
  have h₂ := force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hn ho.ne'
  rw [h₁,h₂,hF] at hw
  exact ⟨l,n,hl,hi,ho,by linarith only [hw]⟩

theorem Small.sum_pos (h : Small p) (hf : p.field.upperFour) (hb : 0 ≤ p.β) : 0 < p.α+p.β := by
  obtain ⟨l,n,hl,hi,ho,he⟩ := terms h.range h.q hf
  have hn := h.A.trans ho
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (hi.trans ho) h.k)
  have hc : pole p l < 0 := div_neg_of_pos_of_neg (S_pos p hl) (sub_neg.mpr hi)
  have hd : 0 < pole p n := div_pos (S_pos p hn) (sub_pos.mpr ho)
  have hv : J p n < pole p n :=
    div_lt_div_of_pos_left (S_pos p hn) (sub_pos.mpr ho) (by linarith [h.A])
  have hw : 0 < J p l := div_pos (S_pos p hl) (by linarith)
  apply pos_of_mul_pos_left _ (sub_pos.mpr (hc.trans hd)).le
  linarith only [he,mul_pos h.θ hs,mul_le_mul_of_nonneg_left (sub_le_sub hv.le (hc.trans hw).le) hb]

theorem node_source (hp : p.saddleRange) (hq : 1 < p.q) (ht : p.θ < 0)
    (ha : p.α < 0) (hb : 0 ≤ p.β) : ¬p.field.upperFour := by
  intro hf
  obtain ⟨l,n,hl,hi,ho,he⟩ := terms hp (zero_lt_one.trans hq) hf
  have hn := hp.1.trans ho
  have hk : p.k < 0 := sub_neg.mpr hq
  have hs : S p n < S p l := Real.rpow_lt_rpow_of_neg hl (hi.trans ho) hk
  have hj : J p n < J p l :=
    (div_lt_div_of_pos_right hs (show 0 < 1+n by linarith)).trans
      (div_lt_div_of_pos_left (S_pos p hl) (show 0 < 1+l by linarith) (by linarith))
  have hc : pole p l < 0 := div_neg_of_pos_of_neg (S_pos p hl) (sub_neg.mpr hi)
  have hd : 0 < pole p n := div_pos (S_pos p hn) (sub_pos.mpr ho)
  linarith only [he,mul_pos_of_neg_of_neg ht (sub_neg.mpr hs),
    mul_nonpos_of_nonneg_of_nonpos hb (sub_neg.mpr hj).le,mul_neg_of_neg_of_pos ha (sub_pos.mpr (hc.trans hd))]

/-- The remaining node configuration with the mark below both roots. -/
def Below : Prop :=
  ∀ p : DoubleParams, p.regular → 1 < p.q → 0 < p.L → p.U < 0 → 0 < p.V →
    ∀ a : Plane, 0 < a.2 → a.2 < 1 → ¬ 4 ≤ (p.field.hyperbolicNest a).encard

namespace Direction
variable (d : Direction p)

theorem low_positive {s t : ℝ} (hs : s < t) (hN : 0 < d.N) (hb : 0 < p.β) (hsum : 0 < p.α+p.β)
    (hf : ∀ x, d.divpoly x = d.N*(x-d.X s)*(x-d.X t)) : -1 < d.X s := by
  refine lt_of_le_of_ne (d.initial_order hs hN hb.le hsum hf) ?_
  intro he
  have hg := hf (-1)
  rw [← he,sub_self,mul_zero,zero_mul,divpoly] at hg
  linarith only [hg,mul_pos hb (show 0 < 1+p.A by linarith [d.A])]

theorem high_sign (hq : 1 < d.v.q) (w : d.v.Roots) : w.params.θ < 0 := by
  have hu : p.q < 1 := sub_pos.mp d.k
  have he := d.opposite_θ w hq.ne'
  apply neg_of_mul_pos_right _ (sub_neg.mpr hq).le
  rw [he]
  exact div_pos (mul_pos (sub_pos.mpr (hu.trans hq)) d.wpos)
    (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_ne_zero d.tilt))

end Direction

theorem Small.source (h : Small p) (hbelow : Below) (hd : h.node.regular) (hf : p.field.upperFour)
    (hb : 0 ≤ p.β) (ha : p.α < 0) : False := by
  let d := h.node
  have hq : 1 < d.v.q := h.direction_high.1
  have ht : 0 < d.v.B := h.direction_high.2
  have hn := d.Nsign.mpr ht
  have hsum := h.sum_pos hf hb
  have hu : 0 < p.β := by linarith
  rcases d.classify hd hf with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · have hst := (neg_neg_of_pos w.hs).trans w.hr
    have hlo := d.low_positive hst hn hu hsum (d.opposite_poly w)
    have hα := ((d.stability w h.range hq.ne' hf).2 ht).2.mp ha
    obtain ⟨k,hk,hi,ho⟩ := d.opposite_values w
    have hs := d.opposite_zero w
    have ht' := (d.positive hs.2 w.hr.ne').mp (by linarith only [hi,mul_neg_of_pos_of_neg hk hα])
    have hr := (d.positive hs.1 (neg_ne_zero.mpr w.hs.ne')).mpr ⟨hlo,(d.X_mono hst).trans ht'.2⟩
    have hβ := pos_of_mul_pos_right (ho.symm ▸ hr) hk.le
    exact node_source (d.opposite_reg w hq.ne') hq (d.high_sign hq w) hα hβ.le (w.upperFour (d.four hf))
  let v := w.params
  have hp := d.double_reg w hq.ne'
  have hL : 0 < v.L := by
    rw [d.double_L w]
    exact div_pos (mul_pos (sub_pos.mpr (h.qlt.trans hq)) d.wpos)
      (mul_pos (sq_pos_of_pos d.Ppos) (sq_pos_of_pos ht))
  obtain ⟨m,hy,_,hnum⟩ := hf
  let a := w.change.map (d.change.map m)
  have hh := Perko.Chart.strong_mark hnum
  have hm : 0 < a.2 := by rw [w.ordinate]; exact div_pos (d.upper ((disk_marks p.field).subset_good hh) hy) w.hr
  have hc : 4 ≤ (v.field.hyperbolicNest a).encard :=
    (d.many _ hnum).trans (w.change.hyperbolic_le _ (w.matrix.linear.contDiff.add contDiff_const))
  have htrace : v.field.trace a < 0 := by
    rw [w.trace,d.trace]
    exact div_neg_of_pos_of_neg ((source_iff h.range hy hnum).1.mpr ha)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) w.hr)
  obtain ⟨Γ,hΓ⟩ := Perko.Chart.strong_mark hc
  have he := v.trace_at_zero hp a hΓ.2.1
  unfold DoubleParams.A at he
  have hs : 0 < (a.2-1)*(a.2-v.K) := by linarith only [he,mul_neg_of_neg_of_pos htrace hm]
  have hlo := d.low_positive w.hrs hn hu hsum (d.divpoly_roots w.sum w.prod)
  have hz := d.double_zero w
  have hxy := d.X_mono w.hrs
  obtain ⟨k,hk,hi,ho⟩ := d.double_values w
  obtain ⟨g,_⟩ := v.graph_of_nest hp hm hΓ
  rcases mul_pos_iff.mp hs with H | H
  · have hK := sub_pos.mp H.2
    obtain ⟨_,hw⟩ := g.high_active hp.1 hK
    have hv := g.V_neg hp.1 (hw.bot.trans_lt hw.start).le hK
    have hpos := (d.positive hz.2 (w.hr.trans w.hrs).ne').mp (by
      linarith only [ho,mul_neg_of_pos_of_neg hk hv])
    have hx := (d.positive hz.1 w.hr.ne').mpr ⟨hlo,hxy.trans hpos.2⟩
    have hy' := pos_of_mul_pos_right (hi.symm ▸ hx) hk.le
    exact (g.high_secondary_obstruction hp hq hK).1.not_gt hy'
  have hK := sub_neg.mp H.1
  obtain ⟨_,hw⟩ := g.low_active hp.1 hK
  have hv := g.U_neg hp.1 hK (hw.stop.trans_le hw.top).le
  have hr := (d.negative hz.1 w.hr.ne' hlo).mp (hi ▸ mul_neg_of_pos_of_neg hk hv)
  have he' := (d.negative hz.2 (w.hr.trans w.hrs).ne' (hlo.trans hxy)).mpr (hr.trans hxy)
  have hv' := pos_of_mul_pos_right (ho.symm ▸ neg_pos.mpr he') hk.le
  exact hbelow v hp hq hL hv hv' a hm hK hc

end
end FourCycles.Definite
