module

public import FourCycles.OneSourcePositive
public import FourCycles.WaveExtent

@[expose] public section

/-!
# Sliding the exterior section in a quadratic source chart

At original ordinate s rescale to X=sx and Y=y/s in time t/s.
The section now has ordinate one, and the coefficients have a
regular limit at zero. Both folded force and height have units
s² / S(s).
-/

namespace FourCycles.Source
open Set Filter Saddle Response
open scoped Topology
noncomputable section

def shift (p : Params) (s : ℝ) : Perko.Chart :=
  ⟨p.q,s^2,s^4*p.C,s*(1-p.A),s^3*p.e,s^2*p.j,p.A/(1+2*p.q)⟩

namespace Shift

abbrev side (p : Params) (s : ℝ) := lowerSide (shift p s).back 1
def scale (p : Params) (s : ℝ) := s^2/S p s

def primitive (p : Params) (s y : ℝ) :=
  S p y*(-s^2/p.k+s*(1-p.A)/(p.q*y)-p.A/((1+p.q)*y^2))

def height (p : Params) (s x : ℝ) := primitive p s 1-primitive p s (1-x)

variable {p : Params} {s y : ℝ}

theorem side_y (p : Params) (s x : ℝ) : (side p s).y x=1-x := by
  change 1+(-1)*x=1-x
  ring

theorem scale_pos (hs : 0 < s) : 0 < scale p s := div_pos (sq_pos_of_pos hs) (S_pos p hs)

theorem damping (hp : p.saddleRange) (s : ℝ) (hy : 0 < y) :
    (shift p s).damping y=(s*y-p.A)*(1+s*y)/y := by
  simp only [shift,Perko.Chart.damping]
  field_simp [hp.2.2.2]; ring

theorem restoring (hs : 0 < s) (hy : 0 < y) : (shift p s).R y=s^2*p.R (s*y) := by
  rw [←chart_R p]
  unfold shift Perko.Chart.R Perko.Chart.field chart Poly.eval
  dsimp only
  generalize p.A/(1+2*p.q)=g
  field_simp

theorem restoring_zero (p : Params) (y : ℝ) : (shift p 0).R y=p.q*(p.A/(1+2*p.q)/y)^2 := by
  unfold shift Perko.Chart.R Perko.Chart.field Poly.eval
  dsimp only
  ring

theorem weight (p : Params) (s : ℝ) (hy : 0 < y) : (side p s).weight y=S p y/y :=
  Measure.weight (s := Measure.lower p) rfl hy

theorem drag (hp : p.saddleRange) (s : ℝ) {x : ℝ} (hx : x < 1) :
    (side p s).a x=(p.A-s*(1-x))*(1+s*(1-x))*S p (1-x)/(1-x)^3 := by
  have hy := sub_pos.mpr hx
  rw [Side.a,side_y,weight p s hy,Perko.Chart.back_damping,damping hp s hy]
  change -(-1)*_*(-_)/_=_
  field_simp; ring

theorem drag_pos (hp : p.saddleRange) (hs : s ∈ Icc 0 p.A) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    0 < (side p s).a x := by
  have hy := sub_pos.mpr hx.2
  have hS := S_pos p hy
  have hm := mul_nonneg hs.1 hy.le
  have ht : s*(1-x)<p.A := by
    linarith only [mul_le_mul_of_nonneg_right hs.2 hy.le,mul_pos hp.1 hx.1]
  rw [drag hp s hx.2]
  positivity

theorem restoring_pos (hp : p.saddleRange) (hq : 0 < p.q) (hr : ∀ x ∈ Ioc 0 p.A, 0 < p.R x)
    (hs : s ∈ Icc 0 p.A) (hy : y ∈ Ioc 0 1) : 0 < (shift p s).R y := by
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,restoring_zero]
    have hu := hp.1
    have hv := hy.1
    positivity
  rw [restoring he hy.1]
  have hu : s*y ≤ p.A := (mul_le_of_le_one_right he.le hy.2).trans hs.2
  exact mul_pos (sq_pos_of_pos he) (hr _ ⟨mul_pos he hy.1,hu⟩)

theorem primitive_eq (hs : 0 < s) (hy : 0 < y) (hp : p.saddleRange) (hq : 0 < p.q) :
    primitive p s y=scale p s*F p (s*y) := by
  rw [F,show S p (s*y)=S p s*S p y from Real.mul_rpow hs.le hy.le]
  have hS := S_pos p hs
  unfold primitive scale K
  field_simp [hp.2.1]

theorem height_eq (hp : p.saddleRange) (hq : 0 < p.q) (hs : 0 < s) {x : ℝ} (hx : x < 1) :
    height p s x=scale p s*(Saddle.height p (s*(1-x))-Saddle.height p s) := by
  rw [height,primitive_eq hs zero_lt_one hp hq,primitive_eq hs (sub_pos.mpr hx) hp hq,
    mul_one,Saddle.height_eq p (by linarith)]
  ring

theorem height_limit (p : Params) (x : ℝ) :
    height p 0 x=p.A/(1+p.q)*(S p (1-x)/(1-x)^2-1) := by
  unfold height primitive
  rw [show S p 1=1 from Real.one_rpow _]
  simp only [zero_pow (by decide : 2≠0),zero_mul,neg_zero,zero_div,zero_add,one_pow,mul_one,one_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem height_deriv (hp : p.saddleRange) (hq : 0 < p.q) (s : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (height p s) ((side p s).a x) x := by
  let y := 1-x
  have hy : 0 < y := sub_pos.mpr hx
  have hv : HasDerivAt (primitive p s) ((p.A-s*y)*(1+s*y)*S p y/y^3) y := by
    have he := (hasDerivAt_const y (s*(1-p.A))).div ((hasDerivAt_id y).const_mul p.q)
      (show p.q*y ≠ 0 by positivity)
    have hu := (hasDerivAt_const y p.A).div (((hasDerivAt_id y).pow 2).const_mul (1+p.q))
      (show (1+p.q)*y^2 ≠ 0 by positivity)
    convert! (S_deriv p hy).mul ((he.const_add (-s^2/p.k)).sub hu) using 1
    simp only [id_eq,Pi.div_apply,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,Sd]
    field_simp [hp.2.1]
    unfold Params.k; ring
  have hd := (hv.comp x ((hasDerivAt_id x).const_sub 1)).const_sub (primitive p s 1)
  rw [drag hp s hx]
  convert! hd using 1
  unfold y; ring

theorem origin (p : Params) (s : ℝ) : height p s 0=0 := by simp [height]

theorem increasing (hp : p.saddleRange) (hq : 0 < p.q) (hs : s ∈ Icc 0 p.A) :
    StrictMonoOn (height p s) (Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    (fun _ hx => (height_deriv hp hq s hx.2).continuousAt.continuousWithinAt)
  rw [interior_Ico]
  intro x hx
  rw [(height_deriv hp hq s hx.2).deriv]
  exact drag_pos hp hs hx

theorem height_nonneg (hp : p.saddleRange) (hs : s ∈ Ioc 0 p.A) : 0 ≤ Saddle.height p s := by
  rcases hs.2.eq_or_lt with he|he
  · rw [he,height_zero]
  exact (height_pos p hp hs.1 he.ne).le

theorem unbounded (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hs : s ∈ Icc 0 p.A) (t : ℝ) : ∃ x ∈ Ioo 0 1, t < height p s x := by
  rcases hs.1.eq_or_lt with he|he
  · rw [←he]
    let c := p.A/(1+p.q)
    have hc : 0 < c := div_pos hp.1 (by positivity)
    have hu : 0 < |t|+c := by positivity
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min zero_lt_one (div_pos hc hu))
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy'
    have hv : y ≤ S p y := by
      simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_ge hy h₁.le
        (show p.k ≤ 1 by unfold Params.k; linarith only [hq])
    refine ⟨1-y,⟨sub_pos.mpr h₁,sub_lt_self _ hy⟩,?_⟩
    rw [height_limit,sub_sub_cancel]
    change t < c*(S p y/y^2-1)
    have hw : 1/y ≤ S p y/y^2 := by rw [div_le_div_iff₀ hy (sq_pos_of_pos hy)]; nlinarith only [hv,hy]
    have ht : t+c < c/y := (lt_div_iff₀ hy).mpr (by
      linarith only [(lt_div_iff₀ hu).mp h₂,mul_le_mul_of_nonneg_right (le_abs_self t) hy.le])
    rw [div_eq_mul_inv] at ht
    rw [one_div] at hw
    linarith only [ht,mul_le_mul_of_nonneg_left hw hc.le]
  have hL := scale_pos (p := p) he
  obtain ⟨y,hy,hy',hv⟩ := unbounded_left hp hq hk (Saddle.height p s+|t|/scale p s)
  have hh : Saddle.height p s < Saddle.height p y := (le_add_of_nonneg_right (by positivity)).trans_lt hv
  have hy₁ : y<s := by
    by_contra! hd
    exact hh.not_ge ((height_anti p hp).antitoneOn ⟨he,hs.2⟩ ⟨hy,hy'.le⟩ hd)
  have hx : 1-y/s < 1 := sub_lt_self 1 (div_pos hy he)
  refine ⟨1-y/s,⟨sub_pos.mpr ((div_lt_one he).mpr hy₁),hx⟩,?_⟩
  rw [height_eq hp hq he hx,sub_sub_cancel,mul_div_cancel₀ _ he.ne']
  have hu := mul_lt_mul_of_pos_left hv hL
  rw [mul_add,mul_div_cancel₀ _ hL.ne'] at hu
  linarith only [hu,le_abs_self t]

end Shift

end
end FourCycles.Source
