module

public import FourCycles.StableRates

@[expose] public section

/-! # Regular excess and slope on the two wings (§9) -/

namespace FourCycles.One.Stable
open Set Filter Saddle
open scoped Topology
noncomputable section
variable {p : Params} {x y t : ℝ}

def H (p : Params) (t : ℝ) := Saddle.W p t+p.γ*Saddle.F p t
def D1 (p : Params) (t : ℝ) := p.γ-Saddle.slope p t
def scale (p : Params) (t : ℝ) := p.q*t^2/((t-p.A)*(1+t))
def rate (a t : ℝ) := 2/t-1/(t-a)-1/(1+t)
def U (p : Params) (t : ℝ) := p.β/(1+t)+p.α/(t-p.A)
def va (m a t : ℝ) := (t+m*a)/(t-a)^2
def vb (m t : ℝ) := (t-m)/(1+t)^2
def da (m a t : ℝ) := (t-(t-a)+t+2*m*a)/(t-a)^3
def db (m t : ℝ) := (t-1-2*m)/(1+t)^3
def V (p : Params) (t : ℝ) := p.β*vb (index p) t+p.α*va (index p) p.A t
def I (p : Params) (t : ℝ) := p.β*db (index p) t+p.α*da (index p) p.A t
def roof (p : Params) (t : ℝ) := -p.θ*S p t*(index p+1)*t/(t+index p*p.A)

namespace Mix
variable (w : Mix p)
include w

theorem theta : 0 < -p.θ := pos_of_mul_pos_left w.first w.k.le

theorem Hval (ht : 0 < t) (he : t ≠ p.A) : H p t = S p t*(-p.θ+U p t) := by
  have hp := w.toConditions.range
  unfold H
  rw [force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith [w.q]) hp.2.2.2 ht he]
  unfold J pole U
  ring

theorem Dval (ht : 0 < t) (he : t ≠ p.A) :
    D1 p t = scale p t*(V p t+p.θ*index p) := by
  have ha := w.A
  have hq := w.q
  rw [D1,formula w.toConditions ht he]
  unfold R Q N
  rw [diff w.toConditions ht]
  unfold frac scale V va vb index
  field_simp;unfold Params.k;ring

theorem Hd (ht : 0 < t) (he : t ≠ p.A) : HasDerivAt (H p) (-D1 p t*heightD p t) t := by
  have hp := w.toConditions.range
  have hf := F_deriv_regular p hp.2.1 hp.2.2.1 (by linarith [w.q]) ht
  have hw := W_deriv_all p hp (by linarith [w.q]) ht he
  apply (hw.add (hf.const_mul p.γ)).congr_deriv
  unfold D1
  ring

theorem Dd (ht : 0 < t) (he : t ≠ p.A) : HasDerivAt (D1 p) (-D2 p t*heightD p t) t := by
  unfold D2
  rw [neg_mul,div_mul_cancel₀ _ (heightD_ne p ht he)]
  exact (slope_d w.toConditions ht he).differentiableAt.hasDerivAt.const_sub p.γ

theorem scale_height (ht : 0 < t) (he : t ≠ p.A) :
    S p t = (index p+1)*t*scale p t*heightD p t := by
  have hm := w.idx
  unfold scale heightD
  rw [w.frac_index.1]
  field_simp

omit w in
theorem scale_d (ht : 0 < t) (he : t ≠ p.A) :
    HasDerivAt (scale p) (scale p t*Stable.rate p.A t) t := by
  have hd := hasDerivAt_id' t
  have hh := sub_ne_zero.mpr he
  apply (((hd.pow 2).const_mul p.q).div ((hd.sub_const p.A).mul (hd.const_add 1))
    (mul_ne_zero hh (by positivity : 1+t ≠ 0))).congr_deriv
  unfold scale Stable.rate
  norm_num; field_simp; ring

omit w in
theorem Vd (ht : 0 < t) (he : t ≠ p.A) : HasDerivAt (V p) (-I p t) t := by
  have hd := hasDerivAt_id' t
  have ha := (hd.add_const (index p*p.A)).div ((hd.sub_const p.A).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr he))
  have hb := (hd.sub_const (index p)).div ((hd.const_add 1).pow 2) (by positivity : (1+t)^2 ≠ 0)
  apply ((hb.const_mul p.β).add (ha.const_mul p.α)).congr_deriv
  unfold I db da
  norm_num; field_simp;ring

theorem D2val (ht : 0 < t) (he : t ≠ p.A) :
    D2 p t*heightD p t = scale p t*(I p t-Stable.rate p.A t*(V p t+p.θ*index p)) := by
  have h : D1 p =ᶠ[𝓝 t] (scale p * (fun z => V p z+p.θ*index p)) := by
    filter_upwards [eventually_gt_nhds ht,eventually_ne_nhds he] with z hz hne
    exact w.Dval hz hne
  have hd := (scale_d ht he).mul ((Vd ht he).add_const (p.θ*index p))
  have hh := (w.Dd ht he).unique (hd.congr_of_eventuallyEq h)
  linarith only [hh]

theorem left_pos (ht : t ∈ Ioo 0 p.A) (hs : 0 ≤ D1 p t) : 0 < H p t := by
  have he := ht.2.ne
  have hq := w.q
  have hm := w.idx
  have hα := w.alpha
  have hβ := w.beta
  have hx := ht.1
  have hy := sub_pos.mpr ht.2
  have hb : scale p t < 0 := div_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by positivity))
  rw [w.Dval hx he] at hs
  have hh := nonpos_of_mul_nonneg_right hs hb
  have ha : 0 < V p t+index p*U p t := by
    rw [show V p t+index p*U p t = (1+index p)*t*(p.β/(1+t)^2+p.α/(t-p.A)^2) by
      unfold V va vb U;field_simp;ring]
    positivity
  rw [w.Hval hx he]
  exact mul_pos (S_pos p hx) (pos_of_mul_pos_right (by linarith only [hh,ha]) hm.le)

theorem left_below {b : Positive.Profile} (h : Positive.Represents p b)
    (ht : t ∈ Ioo 0 p.A) (hs : 0 ≤ D1 p t) : t < b.ρ := by
  have hv := w.left_pos ht hs
  unfold H at hv
  rw [Positive.correction_force p w.q (sub_pos.mp w.k) w.A ht.1 ht.2.ne,h.correction_eq] at hv
  by_contra! hh
  have hi : S p t*(b.u*(t-b.ρ)*(t+b.S))/((t-p.A)*(1+t)) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (S_pos p ht.1).le (mul_nonneg (mul_nonneg b.u_pos.le (sub_nonneg.mpr hh))
        (add_pos ht.1 b.S_pos).le)) (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by linarith [ht.1])).le
  linarith only [hi,hv]

theorem Fval (ht : 0 < t) :
    -F p t = S p t*(index p+1)*Cert.num (index p) p.A t/(index p*(index p+2)*t^2) := by
  have hm := w.idx
  unfold F Saddle.K Cert.num
  rw [w.frac_index.1,w.frac_index.2]
  field_simp;ring

theorem roof_mono (hx : 0 < x) (hxy : x ≤ y) : roof p x ≤ roof p y := by
  have hv := w.theta
  have hm := w.idx
  have ha := w.A
  have hy := hx.trans_le hxy
  have hs := S_pos p hx
  have hs' := S_pos p hy
  have hh : S p x ≤ S p y := Real.rpow_le_rpow hx.le hxy w.k.le
  have hk : x/(x+index p*p.A) ≤ y/(y+index p*p.A) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hxy (mul_pos hm ha).le]
  unfold roof
  rw [mul_div_assoc,mul_div_assoc]
  gcongr

end Mix

end
end FourCycles.One.Stable
