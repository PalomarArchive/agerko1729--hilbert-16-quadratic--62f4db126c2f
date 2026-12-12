module

public import FourCycles.StableReduced

@[expose] public section

/-! # Logarithmic differentiation on the two height branches -/

namespace FourCycles.One.Stable.Power
open Set Filter
noncomputable section
set_option maxHeartbeats 1800000

def Ω (p : Params) (x : ℝ) :=
  -p.γ*Saddle.F p x - p.θ*Saddle.S p x + p.β*Saddle.J p x

def JP (m a x : ℝ) := 2+x/(x+m*a)-3*Z x a-Z x (-1)
def rate (p : Params) (x : ℝ) := 1/(x*Saddle.heightD p x)
def powζ (a b c e x : ℝ) := (ζ a b c x)^(-e)
def dpow (p : Params) (b c e x : ℝ) := -e*powζ p.A b c e x*J p.A b c x*rate p x

variable {p : Params} {a b c x m e : ℝ}

theorem rate_left (p : Params) (hx : 0 < x) : rate p x = -Third.L p x := by
  unfold rate Saddle.heightD Third.L
  rw [show p.A-x = -(x-p.A) by ring]
  field_simp

theorem rate_right (p : Params) (hx : 0 < x) : rate p x = Third.R p x := by
  unfold rate Saddle.heightD Third.R
  field_simp

theorem zd (hy : x ≠ a) (hx : 0 < x) : HasDerivAt (fun t => Z t a) (V x a/x) x := by
  convert! (hasDerivAt_id' x).div ((hasDerivAt_id' x).sub_const a) (sub_ne_zero.mpr hy) using 1
  unfold V Z;field_simp

theorem jd (hx : 0 < x) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    HasDerivAt (J a b c) (N a b c x/x) x := by
  have h := (((zd (by linarith : x ≠ -1) hx).const_mul 3).const_sub 2)
  convert! ((h.add (zd hb hx)).add (zd hc hx)).sub (zd ha hx) using 1
  unfold N;ring

theorem zeta_d (hx : 0 < x) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    HasDerivAt (ζ a b c) (ζ a b c x*(J a b c x/x)) x := by
  have f := hasDerivAt_id' x
  have hl := (f.pow 2).div ((f.const_add 1).pow 3) (by change (1+x)^3 ≠ 0;positivity)
  have hr := ((f.sub_const b).mul (f.const_sub c)).div (f.sub_const a) (sub_ne_zero.mpr ha)
  convert! hl.mul hr using 1
  simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  unfold ζ J Z
  rw [show x - -1 = 1+x by ring]
  field_simp;ring

theorem zeta_diff (hx : 0 < x) (ha : x ≠ a) : DifferentiableAt ℝ (ζ a b c) x := by
  unfold ζ;fun_prop (disch := (first | positivity | exact sub_ne_zero.mpr ha))

theorem pi_d (hx : 0 < x) (ha : x ≠ a) (hm : 0 < m*a) :
    HasDerivAt (π m a) (π m a x*(JP m a x/x)) x := by
  have f := hasDerivAt_id' x
  have hl := (f.pow 2).mul (f.add_const (m*a))
  have hr := ((f.sub_const a).pow 3).mul (f.const_add 1)
  convert! hl.div hr (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ha)) (by positivity)) using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  unfold π JP Z
  rw [show x - -1 = 1+x by ring]
  field_simp;ring

theorem pow_d (hx : 0 < x) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c)
    (hz : 0 < ζ a b c x) : HasDerivAt (powζ a b c e)
      (-e*powζ a b c e x*J a b c x/x) x := by
  convert! (zeta_d hx ha hb hc).rpow_const (p := -e) (.inl hz.ne') using 1
  rw [Real.rpow_sub hz,Real.rpow_one]
  unfold powζ;field_simp

private theorem rate_d (p : Params) (hx : 0 < x) (ha : x ≠ p.A) :
    HasDerivAt (rate p) (rate p x*(1+p.q-Z x (-1)-Z x p.A)/x) x := by
  have hs := Saddle.S_pos p hx
  have f := hasDerivAt_id' x
  have h := ((f.sub_const p.A).mul (f.const_add 1)).mul (Saddle.S_deriv p hx)
  have hh := (f.pow 2).div h (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha)
    (by positivity)) hs.ne')
  have he : rate p =ᶠ[nhds x] Third.R p :=
    (eventually_gt_nhds hx).mono (fun _ hu => rate_right p hu)
  convert! hh.congr_of_eventuallyEq he using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
  rw [rate_right p hx]
  unfold Third.R Z Saddle.Sd
  rw [show x - -1 = 1+x by ring]
  field_simp
  unfold Params.k;ring

theorem dpow_d (hx : 0 < x) (ha : x ≠ p.A) (hb : x ≠ b) (hc : x ≠ c)
    (hz : 0 < ζ p.A b c x) :
    HasDerivAt (dpow p b c e)
      (e*powζ p.A b c e x*rate p x*testSign p.A b c x p.q e/x) x := by
  convert! ((((pow_d (e := e) hx ha hb hc hz).const_mul (-e)).mul (jd hx ha hb hc)).mul
    (rate_d p hx ha)) using 1
  simp only [Pi.mul_apply,testSign]
  ring

end
end FourCycles.One.Stable.Power
