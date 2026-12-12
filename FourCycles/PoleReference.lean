module

public import FourCycles.PoleCentered
public import FourCycles.PoleMirror
public import FourCycles.ObliqueMix

@[expose] public section

/-!
# Folded exterior slopes about the limiting reference

Under reflection the reciprocal-coordinate coefficients all
change sign. The centered curvature test treats both signs
and includes the terminal turn.
-/

namespace FourCycles.DoubleParams.PoleCoordinate

open Set Filter PoleBasis
open scoped Topology

noncomputable section

variable {p : DoubleParams} {s : Response.Side p.chart} {B r E T μ : ℝ} {M τ : ℝ → ℝ}

theorem origin_value (hp : p.regular) : p.poleMix.value 0=p.L :=
  mix_zero _ _ _ _ _ (one_div_pos.mpr (sub_pos.mpr hp.1))

namespace Band
variable (b : Band s B) (d : s.Data M τ E T) (ht : T < B) (hr : r=τ E)

theorem outward (hs : 0<s.e) {t : ℝ} (h : t∈Ioc 0 ((b.wave d ht hr).U 0)) :
    b.Z t < p.gapScale := by
  rw [b.wave_top] at h
  have hm := (b.row ⟨h.1,h.2.trans_lt (b.top d ht).2⟩).2
  exact one_div_lt_one_div_of_lt (sub_pos.mpr b.reg.1)
    (sub_lt_sub_right (sub_pos.mp (pos_of_mul_pos_left hm hs.le)) 1)

theorem reflected (hs : 0<s.e) (hc : (p.poleMix.scale (-1)).valid)
    (hl : 2/9≤μ) (hu : μ<1/4) (hv : μ=p.γ-p.L) :
    Cubic.Reflected.Left (b.wave d ht hr) μ := by
  let w := b.wave d ht hr
  have row (x : ℝ) (hx : x∈Ioc 0 (w.U 0)) :
      μ<w.S x ∧ deriv w.S x<0 ∧ iteratedDeriv 2 (Cubic.Reflected.power ∘ w.S) x<0 := by
    have h := b.open_readings d ht hr hx
    have h' : p.PoleReading b.Z w.S x := h.self_of_nhds
    have he := b.outward d ht hr hs hx
    have hm := Projected.mix_centered (p.poleMix.scale (-1)) hc h'.pos he
    simp only [Mix.scale_first,Mix.scale_second,Mix.scale_value,neg_one_mul,origin_value b.reg] at hm
    have hS := h'.slope.eq_of_nhds
    have hhigh : μ < w.S x := by linarith only [hS,hm.pos,hv]
    refine ⟨hhigh,?_,?_⟩
    · rw [h'.first.deriv]
      exact div_neg_of_pos_of_neg hm.inc ((p.rate_sign b.reg h'.pos).1.mpr he)
    · obtain ⟨t,hp,hc⟩ := PoleReading.mirror_power b.reg h (hl.trans_lt hhigh)
      rw [hc]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp)
        (hm.extend (by linarith only [hl,hS,hv])).curvature
  exact ⟨hl,hu,fun x hx => (row x hx).1,
    fun x hx => PoleReading.smooth b.reg (b.open_readings d ht hr hx),
    fun x hx => (row x hx).2.1,fun x hx => (row x hx).2.2⟩

end Band

theorem upper_reflected (hp : p.regular) (hc : (p.poleMix.scale (-1)).valid)
    {μ : ℝ} (hl : 2/9≤μ) (hu : μ<1/4) (hv : μ=p.γ-p.L)
    (d : (Response.upperSide p.chart p.K).Data M τ E T) (hr : r=τ E) :
    ∃ f : d.v.Folding, Cubic.Reflected.Left (d.wave f hr) μ := by
  have ht := d.v.pos.trans_eq d.height
  have h := outer_band hp le_rfl (by linarith : 0 < T+1)
  have hb : T < T+1 := by linarith
  exact ⟨h.fold d hb,h.reflected d hb hr (by norm_num [Response.upperSide]) hc hl hu hv⟩

namespace Band
variable (b : Band s B) (d : s.Data M τ E T) (ht : T < B) (hr : r=τ E)

theorem ordinary (hs : 0<s.e) (hl : μ≤2/9)
    (hk : ∀ x ∈ Ioc 0 ((b.wave d ht hr).U 0), Good (H (-p.q) p.gapScale (b.Z x))
      (p.poleMix.value (b.Z x)-(p.γ-μ)) (p.poleMix.first (b.Z x)) (p.poleMix.second (b.Z x))) :
    Cubic.Ordinary.Exterior (b.wave d ht hr) μ := by
  have g := b.readings d ht hr
  have high (x : ℝ) (hx : x∈Ioc 0 ((b.wave d ht hr).U 0)) : (b.wave d ht hr).S x < μ := by
    linarith only [(hk x hx).pos,(g.read x hx).slope.eq_of_nhds]
  refine ⟨hl,high,?_,?_⟩
  · intro x hx
    rw [(g.read x hx).first.deriv]
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (hk x hx).inc)
      ((p.rate_sign b.reg (g.read x hx).pos).1.mpr (b.outward d ht hr hs hx))
  · intro x hx
    have hh := Ioo_subset_Ioc_self hx
    obtain ⟨t,hp,hc⟩ := g.power b.reg hx ((high x hh).trans_le hl)
    rw [hc]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hp)
      ((hk x hh).extend (by linarith only [hl,(g.read x hh).slope.eq_of_nhds])).curvature

end Band

theorem upper_ordinary (hp : p.regular) (hc : p.poleMix.valid)
    (hl : μ≤2/9) (hv : μ=p.γ-p.L)
    (d : (Response.upperSide p.chart p.K).Data M τ E T) (hr : r=τ E) :
    ∃ f : d.v.Folding, Cubic.Ordinary.Exterior (d.wave f hr) μ := by
  have ht := d.v.pos.trans_eq d.height
  have h := outer_band hp le_rfl (by linarith : 0 < T+1)
  have hb : T < T+1 := by linarith
  have hs : 0<(Response.upperSide p.chart p.K).e := zero_lt_one
  refine ⟨h.fold d hb,h.ordinary d hb hr hs hl ?_⟩
  intro x hx
  have he := h.outward d hb hr hs hx
  have hg := Projected.mix_centered p.poleMix hc ((h.readings d hb hr).read x hx).pos he
  rw [origin_value hp] at hg
  rw [show p.γ-μ=p.L by linarith]
  exact hg
end
end FourCycles.DoubleParams.PoleCoordinate
