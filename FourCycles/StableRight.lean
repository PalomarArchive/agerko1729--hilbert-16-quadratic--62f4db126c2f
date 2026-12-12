module

public import FourCycles.StableResidual

@[expose] public section

/-! # The right-wing comparison of the force and its first two derivatives -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {p : Params} {m a t : ℝ}

theorem minor_b (hm : 2 ≤ m) (ha : m < a) (ht : a < t) :
    3*(vb m t)^2 < ((m+1)*t)*(1/(1+t))*(db m t-rate a t*vb m t) := by
  have hx : 0 < t := by linarith
  have he := sub_pos.mpr ht
  have hf := sub_pos.mpr (ha.trans ht)
  have hg := sub_pos.mpr ha
  have hp := sub_nonneg.mpr hm
  have hh : 0 < t/(1+t)*(db m t-rate a t*vb m t)-(vb m t)^2 := by
    rw [show t/(1+t)*(db m t-rate a t*vb m t)-(vb m t)^2 =
      ((m-2)*(t-m)+t*(1+t)*(a-m)/(t-a))/(1+t)^4 by
      unfold db rate vb;field_simp;ring]
    positivity
  have hd := mul_pos (show 0 < m+1 by linarith) hh
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd,mul_nonneg hp (sq_nonneg (vb m t))]

theorem minor_a (hm : 2 ≤ m) (ha : m < a) (ht : a < t) :
    3*(va m a t)^2 < ((m+1)*t)*(1/(t-a))*(da m a t-rate a t*va m a t) := by
  have hx : 0 < t := by linarith
  have hy : 0 < a := by linarith
  have he := sub_pos.mpr ht
  have hp := sub_nonneg.mpr hm
  have hj : 1 < m*a := by nlinarith
  have hl := sub_pos.mpr (div_lt_div_of_pos_left hx (by positivity : 0 < 1+t)
    (show 1+t < t+m*a by linarith))
  rw [←sub_pos,show (m+1)*t*(1/(t-a))*(da m a t-rate a t*va m a t)-3*(va m a t)^2 =
    va m a t/(t-a)*((m+1)*(t/(1+t)-t/(t+m*a))+(m-2)) by
      unfold da rate va;field_simp;ring]
  unfold va
  positivity

private theorem minor_sum {u v x y b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : 3*x^2 < u*b) (h₂ : 3*y^2 < v*c) :
    3*(x+y)^2 < (u+v)*(b+c) := by
  apply lt_of_mul_lt_mul_left _ (mul_pos hu hv).le
  linarith only [mul_lt_mul_of_pos_left h₁ (mul_pos hv (add_pos hu hv)),
    mul_lt_mul_of_pos_left h₂ (mul_pos hu (add_pos hu hv)),sq_nonneg (v*x-u*y)]

namespace Mix
variable (w : Mix p)
include w

theorem minor (hm : 2 ≤ index p) (ht : p.A < t) :
    3*(V p t)^2 < (index p+1)*t*U p t*(I p t-Stable.rate p.A t*V p t) := by
  have hα := w.alpha
  have hβ := w.beta
  have hx := w.A.trans ht
  have hg := sub_pos.mpr ht
  have h₁ := mul_lt_mul_of_pos_left (minor_b hm w.station ht) (sq_pos_of_pos hβ)
  have h₂ := mul_lt_mul_of_pos_left (minor_a hm w.station ht) (sq_pos_of_pos hα)
  have hb : 3*(p.β*vb (index p) t)^2 < (p.β/(1+t))*
      ((index p+1)*t*p.β*(db (index p) t-Stable.rate p.A t*vb (index p) t)) := by
    convert! h₁ using 1 <;> ring
  have ha : 3*(p.α*va (index p) p.A t)^2 < (p.α/(t-p.A))*
      ((index p+1)*t*p.α*(da (index p) p.A t-Stable.rate p.A t*va (index p) p.A t)) := by
    convert! h₂ using 1 <;> ring
  have h := minor_sum (by positivity) (by positivity) hb ha
  unfold V I U
  convert! h using 1
  ring

theorem right_minor (hm : 2 ≤ index p) (ht : p.A < t) (hp : 1+2*index p < t)
    (hs : 0 < D1 p t) : 3*D1 p t^2 < (H p t-roof p t)*D2 p t := by
  have ha := w.A
  have hx := ha.trans ht
  have hα := w.alpha
  have hβ := w.beta
  have hq := w.q
  have hh := w.idx
  have hθ := w.theta
  have hg := sub_pos.mpr ht
  have hmt := sub_pos.mpr (w.station.trans ht)
  have hr : 0 < scale p t := by unfold scale;positivity
  have hi : 0 < I p t := by
    have h₁ : 0 < t-1-2*index p := by linarith
    have h₂ : 0 < t-(t-p.A) := by linarith
    unfold I da db
    positivity
  have hv : 0 < V p t := by unfold V va vb;positivity
  have hu : 0 < U p t := by unfold U;positivity
  have hl : 0 < V p t+p.θ*index p := by
    rw [w.Dval hx ht.ne'] at hs
    exact pos_of_mul_pos_right hs hr.le
  let r := (V p t+p.θ*index p)/V p t
  have hz : 0 < r := div_pos hl hv
  have hz' : r < 1 := (div_lt_one hv).mpr (by linarith only [mul_pos hθ hh])
  have he : r*V p t = V p t+p.θ*index p := div_mul_cancel₀ _ hv.ne'
  have hk := S_pos p hx
  have hden := heightD_right p hx ht
  let u := (index p+1)*t
  have hpos : 0 < u := by unfold u;positivity
  let R := I p t-Stable.rate p.A t*V p t
  have hmin : 3*(V p t)^2 < u*U p t*R := w.minor hm ht
  have hR : 0 < R := pos_of_mul_pos_right ((by positivity : 0 < 3*(V p t)^2).trans hmin)
    (mul_pos hpos hu).le
  have hH : r*S p t*U p t < H p t-roof p t := by
    have hm' : 0 < t+index p*p.A := by positivity
    have hd : 0 < U p t*(t+index p*p.A)-(t-p.A)*V p t := by
      rw [show U p t*(t+index p*p.A)-(t-p.A)*V p t =
        p.β*t*(1+p.A)*(1+index p)/(1+t)^2 by
          unfold U V va vb;field_simp;ring]
      positivity
    have hf : H p t-roof p t-r*S p t*U p t =
        ((-p.θ)*index p*S p t)/(V p t*(t+index p*p.A))*
          (U p t*(t+index p*p.A)-(t-p.A)*V p t) := by
      rw [w.Hval hx ht.ne']
      unfold roof r
      field_simp;ring
    rw [←sub_pos,hf];positivity
  have hD : r*scale p t*R < D2 p t*heightD p t := by
    rw [w.D2val hx ht.ne',←he]
    unfold R
    linarith only [mul_pos (mul_pos hr hi) (sub_pos.mpr hz')]
  have hK := mul_lt_mul hH hD.le (by positivity : 0 < r*scale p t*R)
    ((mul_pos (mul_pos hz hk) hu).trans hH).le
  apply lt_of_mul_lt_mul_right _ hden.le
  rw [w.Dval hx ht.ne',←he]
  rw [w.scale_height hx ht.ne'] at hK
  unfold u at hmin
  linarith only [hK,mul_lt_mul_of_pos_left hmin
    (show 0 < r^2*scale p t^2*heightD p t by positivity)]

end Mix

end
end FourCycles.One.Stable
