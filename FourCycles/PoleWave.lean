module

public import FourCycles.CubicValley
public import FourCycles.PolePower

@[expose] public section

/-! # Ordinary wave criteria for the negative sink -/
namespace FourCycles.DoubleParams
open Set Filter Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section

variable {p : DoubleParams} {r : ℝ} {v : Wave r} {Z : ℝ → ℝ}

structure Readings (p : DoubleParams) (v : Wave r) (Z : ℝ → ℝ) : Prop where
  read : ∀ x ∈ Ioc 0 (v.U 0), p.PoleReading Z v.S x

namespace Readings

theorem power (g : p.Readings v Z) (hp : p.regular) {x : ℝ}
    (hx : x ∈ Ioo 0 (v.U 0)) (hs : v.S x < 2/9) :
    ∃ t : ℝ, 0 < t ∧ iteratedDeriv 2 (Cubic.Ordinary.power v.W) x =
      -t*PoleBasis.P (PoleBasis.H (-p.q) p.gapScale (Z x))
        (2/9-v.S x) (p.poleMix.first (Z x)) (p.poleMix.second (Z x)) := by
  have hh : ∀ᶠ t in 𝓝 x, t ∈ Ioc 0 (v.U 0) := Ioc_mem_nhds hx.1 hx.2
  exact ⟨_,PoleReading.factor_pos hp (g.read x (Ioo_subset_Ioc_self hx)) hs,
    PoleReading.power_eq hp (hh.mono g.read) (hh.mono v.slope) hs⟩

theorem exterior (g : p.Readings v Z) (hp : p.regular) (hl : p.largeNegative)
    (hg : p.gapBounds) (he : ∀ t ∈ Ioc 0 (v.U 0), Z t < p.gapScale) :
    Exterior v (min 0 p.γ) := by
  have hh : min 0 p.γ ≤ 2/9 := (min_le_left _ _).trans (by norm_num)
  have ht (t : ℝ) (ht : t ∈ Ioc 0 (v.U 0)) :=
    (g.read t ht).outer hp hl hg (he t ht)
  refine ⟨hh,fun t h => (ht t h).1,fun t h => (ht t h).2.1,?_⟩
  intro t h
  obtain ⟨hb,_,hc⟩ := ht t (Ioo_subset_Ioc_self h)
  obtain ⟨u,hu,heq⟩ := g.power hp h (hb.trans_le hh)
  rw [heq]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hc.curvature

theorem inner (g : p.Readings v Z) (hp : p.regular) (hc : p.poleMix.valid)
     (he : ∀ t ∈ Ioc 0 (v.U 0), p.gapScale < Z t)
    (h₀ : 0 < v.U 0) {γ : ℝ} (hγ : γ ≤ p.γ)
    (hs : ∃ s ∈ Ioc 0 (v.U 0), ∀ x ∈ Ioc 0 s, γ ≤ v.S x) :
    ∃ K d, Interior v γ K d := by
  have ratepos (t : ℝ) (ht : t ∈ Ioc 0 (v.U 0)) :=
    (p.rate_sign hp (g.read t ht).pos).2.mpr (he t ht)
  have hm : StrictMonoOn Z (Ioc 0 (v.U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x hx => (g.read x hx).coord.continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(g.read x hx').coord.deriv]
    exact one_div_pos.mpr (ratepos x hx')
  apply interior_of_rising h₀ (fun x hx => (g.read x hx).first.differentiableAt) hs
  intro x hx hS hd y hy
  have hmem : y ∈ Ioc 0 (v.U 0) := ⟨hx.1.trans hy.1,hy.2⟩
  rw [(g.read x hx).first.deriv,le_div_iff₀ (ratepos x hx),zero_mul] at hd
  rw [(g.read x hx).slope.eq_of_nhds] at hS
  have hh := p.poleMix.descending_of_nonneg hc (he x hx)
    (show 0 ≤ p.poleMix.value (Z x) by linarith) (neg_nonneg.mp hd)
  obtain ⟨h₁,h₂⟩ := p.poleMix.downstream hc (he x hx) hh (hm hx hmem hy.1)
  constructor
  · rw [(g.read y hmem).first.deriv]
    exact div_pos (neg_pos.mpr h₂) (ratepos y hmem)
  intro hlt hs'
  obtain ⟨t,ht,heq⟩ := g.power hp ⟨hmem.1,hlt⟩ hs'
  have hv := p.poleMix.valley hc (he y hmem) ⟨h₁.le,h₂.le⟩
  rw [heq]
  apply mul_pos_of_neg_of_neg (neg_neg_of_pos ht)
  unfold PoleBasis.P
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (by linarith) hv).trans_le (by positivity))

theorem interior (g : p.Readings v Z) (hp : p.regular) (hl : p.largeNegative)
    (hg : p.gapBounds) (he : ∀ t ∈ Ioc 0 (v.U 0), p.gapScale < Z t)
    (h₀ : 0 < v.U 0) {γ : ℝ} (hγ : γ ≤ p.γ)
    (hs : ∃ s ∈ Ioc 0 (v.U 0), ∀ x ∈ Ioc 0 s, γ ≤ v.S x) :
    ∃ K d, Interior v γ K d :=
  g.inner hp (p.poleMix_valid hl hg) he h₀ hγ hs

end Readings
end
end FourCycles.DoubleParams
