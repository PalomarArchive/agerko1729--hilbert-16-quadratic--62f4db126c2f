module

public import FourCycles.IndefiniteSides
public import FourCycles.ObliqueBounds

@[expose] public section

/-!
# The saddle mean inequality in §12.3

If the weighted inequality fails at every pair of positions, every
right slope is below every left slope. The dilation comparison then
excludes a neutral match. This argument gives the numerical inequality
without needing to locate the particular zero of the force gap.
-/

namespace FourCycles.Saddle
open Oblique Excursion

noncomputable section
variable (p : Params)

def neutral : Prop := ∃ z : Flights p, z.e.duration = z.i.duration

theorem z_order {x y : ℝ} (hx : 0 < x) (hxy : x < y) : z x < z y :=
  (div_lt_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

theorem slope_fraction (hp : p.indefinite) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    slope p y = p.γ + p.k / (1 + p.A) * (z y ^ 2 / (z y - p.p)) *
      (-p.θ + p.β * p.f (z y) - p.α / p.A * Paired.gm p (z y)) := by
  have hk := k_pos p hp
  have hA := hp.1
  have hS := S_pos p hy
  have he : z y - p.p = (y - p.A) / ((1 + y) * (1 + p.A)) := by
    unfold z Params.p
    field_simp
    ring
  unfold slope regularD Sd Jd poleD heightD Paired.gm Params.f
  rw [he]
  unfold z Params.p
  field_simp
  unfold Params.k
  ring

theorem slope_of_no_gap (hp : p.indefinite) (hg : ¬ Paired.gap p) {l n : ℝ}
    (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) : slope p n < slope p l := by
  have hn := hp.1.trans hAn
  have he : 0 < z l := div_pos hl (by linarith)
  have hi : z l < p.p := z_order hl hlA
  have hj : p.p < z n := z_order hp.1 hAn
  have hr : z n < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hL : 0 < Paired.L p (z l) := div_pos (sq_pos_of_pos he) (sub_pos.mpr hi)
  have hR : 0 < Paired.R p (z n) :=
    div_pos (sq_pos_of_pos (he.trans (hi.trans hj))) (sub_pos.mpr hj)
  have hh : p.β * Paired.mean p p.f (z l) (z n) <
      p.θ + p.α / p.A * Paired.mean p (Paired.gm p) (z l) (z n) :=
    lt_of_not_ge (fun h => hg ⟨z l, z n, he, hi, hj, hr, h⟩)
  have hk := k_pos p hp
  have hA := hp.1
  have hsum := add_pos hL hR
  let m := p.α / p.A
  let v := p.k / (1 + p.A)
  change _ < p.θ + m * _ at hh
  unfold Paired.mean at hh
  field_simp at hh
  have hv : 0 < v := div_pos hk (by linarith)
  rw [slope_fraction p hp hn hAn.ne', slope_fraction p hp hl hlA.ne,
    show z l - p.p = -(p.p - z l) by ring, div_neg]
  change p.γ + v * Paired.R p (z n) * (-p.θ + p.β * p.f (z n) - m * Paired.gm p (z n)) <
    p.γ + v * -Paired.L p (z l) * (-p.θ + p.β * p.f (z l) - m * Paired.gm p (z l))
  linarith only [mul_lt_mul_of_pos_left hh hv]

theorem gap_of_neutral (h : p.admissible) (hC : Oblique.crit p < p.C)
    (hn : neutral p) : Oblique.Paired.gap p := by
  have hq := h.2.1.1
  have hq' := h.2.1.2.1
  have hcrit : 0 ≤ Oblique.crit p := div_nonneg hq.le (sq_nonneg _)
  have hp : p.indefinite := ⟨h.1, hcrit.trans_lt hC, hq, by linarith⟩
  obtain ⟨u, hu⟩ := hn
  by_contra hg
  have hs : Slopes u.e u.i := by
    refine ⟨u.restoring h.2.2.1, fun t ht => (u.right_deriv hp ht).differentiableAt,
      fun t ht => (u.left_deriv hp ht).differentiableAt, ?_⟩
    intro s hs t ht _ _
    rw [(u.right_deriv hp ht).deriv, (u.left_deriv hp hs).deriv]
    exact slope_of_no_gap p hp hg (u.left s hs).1 (u.left s hs).2.1 (u.right t ht).1
  exact (hs.duration_order u.common).ne' hu

end
end FourCycles.Saddle
