module

public import FourCycles.RightModel

@[expose] public section

/-!
# Convexity of the right transformed slope (§7.2)

The test proved with the larger angular shift remains strict
after lowering the shift to two ninths.
-/

namespace FourCycles.Source.Right
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile}

def speed (p : Params) (t : ℝ) := (heightD p (right p t))⁻¹

theorem speed_pos (hp : p.saddleRange) (h : Positive.Represents p b) {t : ℝ} (ht : 0 < t) :
    0 < speed p t := by
  have hx := (all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) ht).1
  exact inv_pos.mpr (heightD_right p (hp.1.trans hx) hx)

namespace Realizes
variable {a : Shape} (z : Realizes p b a)
include z

theorem speed_deriv (hp : p.saddleRange) (h : Positive.Represents p b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (speed p) ((speed p t)^2*a.rate (right p t)) t := by
  obtain ⟨hx,_,hr⟩ := all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) ht
  let x := right p t
  have hA : p.A < x := hx
  have hx' := hp.1.trans hA
  have hl := sub_pos.mpr hA
  have hS := S_pos p hx'
  have he : HasDerivAt (fun x => (heightD p x)⁻¹) ((heightD p x)⁻¹*a.rate x) x := by
    let H := hasDerivAt_id x
    have hd := (((H.sub_const p.A).mul (H.const_add 1)).mul (S_deriv p hx')).div
      (H.pow 3) (pow_ne_zero _ hx'.ne')
    convert! hd.inv (heightD_right p hx' hA).ne' using 1
    simp only [Shape.rate,Shape.w,Shape.l,z.A,← z.k_eq h,heightD,id_eq,Sd,
      Nat.cast_ofNat,Nat.reduceSub,Pi.mul_apply,Pi.div_apply,Pi.pow_apply]
    field_simp; ring
  convert! he.comp t hr using 1
  unfold speed x; ring

def accel (_ : Realizes p b a) (t : ℝ) :=
  b.u*p.k*a.sd (excess p b) (right p t)*speed p t

theorem second (hp : p.saddleRange) (h : Positive.Represents p b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (rightForce p)) (z.accel t) t := by
  obtain ⟨hx,_,hr⟩ := all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) ht
  have ha := z.A.trans_lt hx
  have he : deriv (rightForce p) =ᶠ[𝓝 t]
      fun x => p.γ+b.u*p.k*a.slope (excess p b) (right p x) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact (z.force_deriv hp h hx).deriv
  have hh := (((a.slope_deriv (excess p b) ha).comp t hr).const_mul (b.u*p.k)).const_add p.γ
  convert! hh.congr_of_eventuallyEq he using 1
  unfold accel speed; ring

theorem third (hp : p.saddleRange) (h : Positive.Represents p b) {t : ℝ} (ht : 0 < t) :
    HasDerivAt z.accel (b.u*p.k*a.dd (excess p b) (right p t)*(speed p t)^2) t := by
  obtain ⟨hx,_,hr⟩ := all_right hp (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt)) ht
  have hh := ((a.sd_deriv (excess p b) (z.A.trans_lt hx)).comp t hr).const_mul (b.u*p.k)
  convert! hh.mul (z.speed_deriv hp h ht) using 1
  simp only [Function.comp_apply,speed]; ring

theorem power_convex (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    (h : Positive.Represents p b) (he : 0 < excess p b) {t : ℝ} (ht : 0 < t)
    (hx : a.B < right p t) (hr : excess p b ≤ a.R (right p t))
    (hw : deriv (rightForce p) t < 2/9) :
    0 < iteratedDeriv 2 (fun x => (2/9-deriv (rightForce p) x)^(-(2/3:ℝ))) t := by
  let D := b.u*p.k*a.dd (excess p b) (right p t)*(speed p t)^2
  have hs := speed_pos hp h ht
  have hc' := shift_large hp hc h
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hu := mul_pos b.u_pos hk
  have hγ : 0 < 2/9-deriv (rightForce p) t := sub_pos.mpr hw
  have hh : 0 < 5*(z.accel t)^2+3*(p.γ+b.u*p.k-deriv (rightForce p) t)*D := by
    rw [(z.force_deriv hp h ht).deriv]
    have hv := mul_pos (mul_pos (sq_pos_of_pos hu) (sq_pos_of_pos hs)) (a.convex_pos hx he hr)
    unfold Shape.convex at hv
    unfold accel D
    linarith only [hv]
  have hlow : 0 < 5*(z.accel t)^2+3*(2/9-deriv (rightForce p) t)*D := by
    rcases lt_or_ge 0 D with hv|hv
    · positivity
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ p.γ+b.u*p.k-2/9 by linarith only [hc']) hv]
  have hdiff : ∀ᶠ x in 𝓝 t, HasDerivAt (fun x => 2/9-deriv (rightForce p) x) (-z.accel x) x := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact (z.second hp h hx).const_sub (2/9)
  have hD : HasDerivAt (fun x => -z.accel x) (-D) t := (z.third hp h ht).neg
  rw [power_second hdiff hD hγ]
  apply mul_pos (by positivity)
  linarith only [hlow]

end Realizes

end
end FourCycles.Source.Right
