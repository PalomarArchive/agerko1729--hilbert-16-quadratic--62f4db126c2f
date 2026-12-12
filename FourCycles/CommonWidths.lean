module

public import FourCycles.SaddleGap
public import FourCycles.RegularNests

@[expose] public section

/-! # Width and slope comparisons for either sign of C -/

namespace FourCycles.Saddle
open Filter Set Oblique Excursion
noncomputable section
variable (p : Params)

theorem force_difference (hp : p.saddleRange) (hq : p.q ≠ -1) (hk : 0 < p.k) {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) :
    W p n - W p l = (S p n - S p l) * (-p.θ + p.β * D p l n + p.α * T p l n) := by
  have hF : F p l = F p n := by
    rw [height_eq p hq] at he
    linarith only [he]
  have hS : S p l < S p n := Real.rpow_lt_rpow hl.le (hlA.trans hAn) hk
  rw [force_regular p hp.1 hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith) hp.2.2.2 (hp.1.trans hAn) hAn.ne', force_regular p hp.1 hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith) hp.2.2.2 hl hlA.ne, hF]
  unfold D T
  have := sub_pos.mpr hS
  field_simp
  ring

theorem W_deriv_all (hp : p.saddleRange) (hq : p.q ≠ -1) {y : ℝ} (hy : 0 < y) (hA : y ≠ p.A) :
    HasDerivAt (W p) (slope p y * heightD p y) y := by
  have hd := ((((F_deriv_regular p hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith) hy).const_mul (-p.γ)).sub
    ((S_deriv p hy).const_mul p.θ)).add ((J_deriv p hy).const_mul p.β)).add
    ((pole_deriv p hy hA).const_mul p.α)
  have he : W p =ᶠ[nhds y]
      (fun x => -p.γ * F p x - p.θ * S p x + p.β * J p x + p.α * pole p x) := by
    filter_upwards [eventually_gt_nhds hy, eventually_ne_nhds hA] with x hx hx'
    exact force_regular p hp.1 hp.2.1 hp.2.2.1 (by intro h; apply hq; linarith) hp.2.2.2 hx hx'
  convert! hd.congr_of_eventuallyEq he using 1
  rw [slope, add_mul, div_mul_cancel₀ _ (heightD_ne p hy hA)]
  unfold regularD
  ring

theorem fraction_all (hp : p.saddleRange) (hk : 0 < p.k) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    slope p y = p.γ + p.k / (1 + p.A) * (z y ^ 2 / (z y - p.p)) *
      (-p.θ + p.β * p.f (z y) - p.α / p.A * Paired.gm p (z y)) := by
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

theorem slope_without_gap (hp : p.saddleRange) (hk : 0 < p.k) (hg : ¬ Paired.gap p) {l n : ℝ}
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
  have hA := hp.1
  have hsum := add_pos hL hR
  let m := p.α / p.A
  let v := p.k / (1 + p.A)
  change _ < p.θ + m * _ at hh
  unfold Paired.mean at hh
  field_simp at hh
  have hv : 0 < v := div_pos hk (by linarith)
  rw [fraction_all p hp hk hn hAn.ne', fraction_all p hp hk hl hlA.ne,
    show z l - p.p = -(p.p - z l) by ring, div_neg]
  change p.γ + v * Paired.R p (z n) * (-p.θ + p.β * p.f (z n) - m * Paired.gm p (z n)) <
    p.γ + v * -Paired.L p (z l) * (-p.θ + p.β * p.f (z l) - m * Paired.gm p (z l))
  linarith only [mul_lt_mul_of_pos_left hh hv]

namespace Flights
variable {p} (z : Flights p)

theorem left_slope (hp : p.saddleRange) (hq : p.q ≠ -1) {t : ℝ} (ht : t ∈ Ioc 0 z.i.h) :
    HasDerivAt (W p ∘ z.l) (slope p (z.l t)) t := by
  obtain ⟨hy, hA, _⟩ := z.left t ht
  have hd := (W_deriv_all p hp hq hy hA.ne).comp t (z.l_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne), mul_one] at hd

theorem right_slope (hp : p.saddleRange) (hq : p.q ≠ -1) {t : ℝ} (ht : t ∈ Ioc 0 z.e.h) :
    HasDerivAt (W p ∘ z.n) (slope p (z.n t)) t := by
  have hA := (z.right t ht).1
  have hy := hp.1.trans hA
  have hd := (W_deriv_all p hp hq hy hA.ne').comp t (z.n_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne'), mul_one] at hd

theorem gap_of_short (hp : p.saddleRange) (hq : p.q ≠ -1) (hk : 0 < p.k)
    (ha : 0 < p.α) (hd : z.e.duration ≤ z.i.duration) : Paired.gap p := by
  by_contra hg
  have hs : Slopes z.e z.i := by
    refine ⟨z.restoring ha, fun t ht => (z.right_slope hp hq ht).differentiableAt,
      fun t ht => (z.left_slope hp hq ht).differentiableAt, ?_⟩
    intro s hs t ht _ _
    rw [(z.right_slope hp hq ht).deriv, (z.left_slope hp hq hs).deriv]
    exact slope_without_gap p hp hk hg (z.left s hs).1 (z.left s hs).2.1 (z.right t ht).1
  exact hd.not_gt (hs.duration_order z.common)

end Flights

/-- Between two cycles one of the matched excursions, possibly at
an endpoint, is nonrepelling. -/
theorem short_of_two {a : Plane} (hp : p.saddleRange) (hy : 0 < a.2)
    (hn : 2 ≤ (p.field.nest a).encard) : ∃ z : Flights p, z.e.duration ≤ z.i.duration := by
  obtain ⟨Γ,Γ',hΓ,hΓ',hne⟩ := one_lt_encard_iff.mp (lt_of_lt_of_le (by norm_num) hn)
  obtain ⟨u⟩ := (regular_nest hp hy).between Γ hΓ Γ' hΓ' hne
  by_contra! h
  have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : u.D x = 0) : 0 < deriv u.D x := by
    obtain ⟨z,hz⟩ := u.multiplier x hx hz
    rw [hz,sub_pos,← Real.exp_zero,Real.exp_lt_exp,sub_pos]
    exact h z
  have hh := upcross u.ab u.smooth hc u.Da.ge
  rw [u.Db] at hh
  exact lt_irrefl _ hh

theorem short_of_four (hp : p.saddleRange) (hf : p.four) :
    ∃ z : Flights p, z.e.duration ≤ z.i.duration := by
  obtain ⟨a,hy,_,hn⟩ := hf
  apply short_of_two p hp hy
  exact (show (2:ℕ∞) ≤ 4 by norm_num).trans
    (hn.trans (encard_mono (fun _ h => h.1.1)))

end
end FourCycles.Saddle
