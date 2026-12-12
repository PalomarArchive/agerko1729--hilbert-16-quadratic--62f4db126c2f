module

public import FourCycles.StableSlope
public import FourCycles.StableSign

@[expose] public section

/-! # Differential column identities for the two folded slopes -/

namespace FourCycles.One.Stable.Cert
open Set
noncomputable section
variable {m a t c b : ℝ}

def f (m a t : ℝ) := t^2*(t-(m*a+2*m+1)/(a-m))/(1+t)^3
def g (m a t : ℝ) := t^2*(m-t)/((t-a)*(1+t)^3)
def h (m a t : ℝ) := -a*t^2*(t+m*a)/((t-a)^3*(1+t))

def df (m a t : ℝ) :=
  t*((3*(a-m)+(m*a+2*m+1))*t-2*(m*a+2*m+1))/((a-m)*(1+t)^4)
def dg (m a t : ℝ) := t*K m a t/((t-a)^2*(1+t)^4)
def dh (m a t : ℝ) := a*t*L m a t/((t-a)^4*(1+t)^2)

theorem f_d (hm : m<a) (ht : 0 < t) : HasDerivAt (f m a) (df m a t) t := by
  have hg := sub_pos.mpr hm
  have hd := hasDerivAt_id' t
  apply ((((hd.pow 2).mul (hd.sub_const ((m*a+2*m+1)/(a-m)))).div
    ((hd.const_add 1).pow 3) (by positivity : (1+t)^3 ≠ 0))).congr_deriv
  unfold df
  norm_num;field_simp;ring

theorem g_d (ht : 0 < t) (hne : t ≠ a) : HasDerivAt (g m a) (dg m a t) t := by
  have he := sub_ne_zero.mpr hne
  have hd := hasDerivAt_id' t
  apply (((hd.pow 2).mul (hd.const_sub m)).div
    ((hd.sub_const a).mul ((hd.const_add 1).pow 3)) (mul_ne_zero he (by positivity : (1+t)^3 ≠ 0))).congr_deriv
  unfold dg K
  norm_num;field_simp;ring

theorem h_d (ht : 0 < t) (hne : t ≠ a) : HasDerivAt (h m a) (dh m a t) t := by
  have he := sub_ne_zero.mpr hne
  have hd := hasDerivAt_id' t
  apply ((((hd.pow 2).const_mul (-a)).mul (hd.add_const (m*a))).div
    (((hd.sub_const a).pow 3).mul (hd.const_add 1))
    (mul_ne_zero (pow_ne_zero _ he) (by positivity))).congr_deriv
  unfold dh L
  norm_num;field_simp;ring

def test (m a t c b value rate : ℝ) :=
  t*num m a t*rate+(t-a)*(1+t)*(c*value-b)

theorem Columns.tf (w : Columns m a t c b) (hm : m < a) (ht : 0 < t) :
    0 < test m a t c b (Cert.f m a t) (df m a t) := by
  have he := sub_pos.mpr hm
  have hv : 0 < colF m a t c b / ((a-m)*(1+t)^4) := div_pos w.f (by positivity)
  convert! hv using 1
  unfold test Cert.f df colF
  field_simp; ring

theorem Columns.tg (w : Columns m a t c b) (ht : 0 < t) (hne : t ≠ a) :
    0 < test m a t c 0 (g m a t) (dg m a t) := by
  have he := sub_ne_zero.mpr hne
  have hi := sq_pos_of_ne_zero he
  have hv : 0 < t^2*colB m a t c / ((t-a)^2*(1+t)^4) :=
    div_pos (mul_pos (sq_pos_of_pos ht) w.b) (by positivity)
  convert! hv using 1
  unfold test g dg colB
  field_simp; ring

theorem Columns.th (w : Columns m a t c b) (ht : 0 < t) (hne : t ≠ a) :
    0 < test m a t c 0 (g m a t+h m a t) (dg m a t+dh m a t) := by
  have he := sub_ne_zero.mpr hne
  have hi : 0 < (t-a)^4 := by positivity
  have hv : 0 < t^2*colP m a t c / ((t-a)^4*(1+t)^4) :=
    div_pos (mul_pos (sq_pos_of_pos ht) w.p) (by positivity)
  convert! hv using 1
  unfold test g h dg dh colP colB
  field_simp; ring

theorem dh_pos (hm : 0 < m) (ha : 0 < a) (ht : 0 < t) (he : t ≠ a) : 0 < dh m a t := by
  have := sub_ne_zero.mpr he
  unfold dh L
  positivity

theorem dg_pos (hm : 0 < m) (ht : m < t) (ha : t < a) : 0 < dg m a t := by
  have hx := sub_pos.mpr ht
  have hy := sub_pos.mpr ha
  have ht' := hm.trans ht
  have he : 0 < (3+m)*t-2*m := by linarith [mul_pos hm ht']
  have hz : 0 < K m a t := by
    rw [show K m a t = (t-m)*t*(1+t)+(a-t)*((3+m)*t-2*m) by unfold K;ring]
    positivity
  have hi := sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)
  unfold dg
  positivity

theorem Columns.dg_right (w : Columns m a t c b) (hm : 0 < m) (ha : m < a) (ht : a < t)
    (hc : 0 < c) (hu : 0 < num m a t) : 0 < dg m a t := by
  have hh := (hm.trans ha).trans ht
  have hv := sub_pos.mpr ht
  have hg : g m a t < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hh) (sub_neg.mpr (ha.trans ht)))
      (by positivity)
  have hd := w.tg hh ht.ne'
  unfold test at hd
  have hf : (t-a)*(1+t)*(c*g m a t-0) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by simpa using mul_neg_of_pos_of_neg hc hg)
  exact pos_of_mul_pos_right (by linarith only [hd,hf] : 0 < t*num m a t*dg m a t) (by positivity)

end
end FourCycles.One.Stable.Cert
