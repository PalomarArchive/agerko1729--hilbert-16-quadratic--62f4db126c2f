module

public import FourCycles.StableLogarithmic
public import FourCycles.StableRates

@[expose] public section

/-! # Decomposing the physical slope into a regular deficit and a pole -/

namespace FourCycles.One.Stable.Power
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

def dz (p : Params) (b c x : ℝ) := deriv (ζ p.A b c) x/Saddle.heightD p x
def dp (p : Params) (x : ℝ) := π (index p) p.A x*JP (index p) p.A x*rate p x

variable {p : Params} {a b c x m e : ℝ}

theorem dz_eq (hx : 0 < x) (ha : x ≠ p.A) (hb : x ≠ b) (hc : x ≠ c) :
    dz p b c x = ζ p.A b c x*(J p.A b c x*rate p x) := by
  rw [dz,(zeta_d hx ha hb hc).deriv,rate]
  simp only [one_div,mul_inv_rev]
  ring

namespace Range
variable (w : Range p b c)
include w

theorem cfpos : 0 < cf p := mul_pos (neg_pos.mpr w.theta) w.k
theorem qindex : p.q*index p = p.k := by
  have := w.q;unfold index;field_simp

theorem smooth_eq (hx : 0 < x) (ha : x ≠ p.A) :
    -p.θ*Saddle.Sd p x+p.β*Saddle.Jd p x = -cf p*ζ p.A b c x*Saddle.heightD p x := by
  have hr : p.q*(b*c-1) = p.k*(b+c+2) := by
    rw [w.roots,←w.qindex];ring
  have he : p.k*(1+x)^2+(b*c-1)*(p.k-p.q*x) = -p.k*(x-b)*(c-x) := by
    linear_combination -x*hr
  rw [w.beta]
  unfold Saddle.Sd Saddle.Jd cf ζ Saddle.heightD
  field_simp
  linear_combination -p.θ*Saddle.S p x*he

theorem smooth_cont (hx : 0 < x) : DifferentiableAt ℝ (Ω p) x := by
  have h := Saddle.F_deriv_regular p w.k.ne' w.q.ne' (by linarith [w.q]) hx
  exact ((((h.const_mul (-p.γ)).sub ((Saddle.S_deriv p hx).const_mul p.θ)).add
    ((Saddle.J_deriv p hx).const_mul p.β))).differentiableAt

theorem smooth_deriv (hx : 0 < x) (ha : x ≠ p.A) :
    HasDerivAt (Ω p) ((p.γ-cf p*ζ p.A b c x)*Saddle.heightD p x) x := by
  have h := Saddle.F_deriv_regular p w.k.ne' w.q.ne' (by linarith [w.q]) hx
  convert! ((h.const_mul (-p.γ)).sub ((Saddle.S_deriv p hx).const_mul p.θ)).add
    ((Saddle.J_deriv p hx).const_mul p.β) using 1
  linear_combination -w.smooth_eq hx ha

theorem formula (hx : 0 < x) (ha : x ≠ p.A) :
    Saddle.slope p x = p.γ-cf p*ζ p.A b c x-p.α*p.q*π (index p) p.A x := by
  have hp : Saddle.poleD p x = -p.q*π (index p) p.A x*Saddle.heightD p x := by
    unfold Saddle.poleD π Saddle.heightD
    rw [←w.qindex]
    field_simp;ring
  have hh : Saddle.heightD p x ≠ 0 := by
    rcases lt_or_gt_of_ne ha with h|h
    · exact (Saddle.heightD_left p hx h).ne
    exact (Saddle.heightD_right p hx h).ne'
  unfold Saddle.slope Saddle.regularD
  rw [w.smooth_eq hx ha,hp]
  field_simp;ring

theorem second (hx : 0 < x) (ha : x ≠ p.A) :
    D2 p x = -cf p*dz p b c x - p.α*p.q*dp p x := by
  have hp := pi_d hx ha (mul_pos w.pos w.H.1)
  have hz := (zeta_diff (b := b) (c := c) hx ha).hasDerivAt
  have h := ((hz.const_mul (cf p)).const_sub p.γ).sub (hp.const_mul (p.α*p.q))
  have he : Saddle.slope p =ᶠ[𝓝 x]
      (fun t => p.γ-cf p*ζ p.A b c t-p.α*p.q*π (index p) p.A t) := by
    filter_upwards [eventually_gt_nhds hx,eventually_ne_nhds ha] with t ht hu
    exact w.formula ht hu
  rw [D2,(h.congr_of_eventuallyEq he).deriv,dz,dp,rate]
  simp only [one_div,mul_inv_rev]
  ring

theorem negative_pole (hx : x ∈ Ioo 0 p.A) : π (index p) p.A x < 0 := by
  have := w.pos
  have := w.H.1
  have := hx.1
  have hh : (x-p.A)^3 < 0 := (by decide : Odd 3).pow_neg (sub_neg.mpr hx.2)
  exact div_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hh (by positivity))

theorem positive_pole (hx : p.A < x) : 0 < π (index p) p.A x := by
  have := w.pos
  have := w.H.1
  have := w.H.1.trans hx
  have := sub_pos.mpr hx
  unfold π;positivity

theorem left_jump (hx : x ∈ Ioo 0 p.A) (hb : x < b) :
    max 0 (J p.A b c x) < JP (index p) p.A x := by
  have h₀ := hx.1
  have hm := w.pos
  have hA := w.H.1
  have h (z : ℝ) (hz : x < z) : Z x z < 0 := div_neg_of_pos_of_neg h₀ (sub_neg.mpr hz)
  have hl : 0 < Z x (-1) ∧ Z x (-1) < 1 :=
    ⟨div_pos h₀ (by linarith),(div_lt_one (by linarith)).mpr (by linarith)⟩
  have hd : 0 < x/(x+index p*p.A) := by positivity
  unfold J JP
  exact max_lt (by linarith [h p.A hx.2,hl.2])
    (by linarith [h p.A hx.2,h b hb,h c (hb.trans w.bc),hl.1])

theorem right_jump (hx : p.A < x) : JP (index p) p.A x < -Third.X p.A x := by
  have h₀ := w.H.1.trans hx
  have hm := w.pos
  have hA := w.H.1
  have hp := sub_pos.mpr hx
  have he : JP (index p) p.A x = -Third.X p.A x-index p*p.A/(x+index p*p.A) := by
    unfold JP Third.X Z
    rw [show x - -1 = 1+x by ring]
    field_simp;ring
  rw [he]
  exact sub_lt_self _ (by positivity)

theorem tail_fall (hx : c ≤ x) : dz p b c x < 0 := by
  have hb := w.bc.trans_le hx
  have ha := w.ac.trans_le hx
  have hx₀ := w.H.1.trans ha
  have hu := sub_pos.mpr ha
  have hv := sub_pos.mpr hb
  let f := fun t => t^2*(t-b)/(1+t)^3
  let g := fun t => (c-t)/(t-p.A)
  have he : ζ p.A b c = f*g := by ext t;unfold ζ f g;dsimp;ring
  have h := hasDerivAt_id' x
  have hf : HasDerivAt f (x*((3+b)*x-2*b)/(1+x)^4) x := by
    convert! ((h.pow 2).mul (h.sub_const b)).div ((h.const_add 1).pow 3) (by change (1+x)^3 ≠ 0;positivity) using 1
    simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub]
    field_simp;ring
  have hg : HasDerivAt g ((p.A-c)/(x-p.A)^2) x := by
    convert! (h.const_sub c).div (h.sub_const p.A) hu.ne' using 1
    ring
  have hf₀ : 0 < f x := by unfold f;positivity
  have hg₀ : g x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hu.le
  have hf' : 0 < x*((3+b)*x-2*b)/(1+x)^4 := by
    have : 0 < (3+b)*x-2*b := by linarith only [hb,hx₀,mul_pos w.bpos hx₀]
    positivity
  have hg' : (p.A-c)/(x-p.A)^2 < 0 := div_neg_of_neg_of_pos (sub_neg.mpr w.ac) (by positivity)
  rw [dz,he,(hf.mul hg).deriv]
  exact div_neg_of_neg_of_pos (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hf'.le hg₀)
    (mul_neg_of_pos_of_neg hf₀ hg')) (Saddle.heightD_right p hx₀ ha)

theorem tail_rise (hx : c ≤ x) (ha : 0 ≤ p.α) : 0 < D2 p x := by
  have hh := w.ac.trans_le hx
  have hx' := w.H.1.trans hh
  have hz := mul_pos_of_neg_of_neg (neg_neg_of_pos w.cfpos) (w.tail_fall hx)
  have hj := (w.right_jump hh).trans (neg_neg_of_pos (Third.X_pos w.H.1 hh))
  have hd : dp p x < 0 := by
    rw [dp,rate_right p hx']
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (w.positive_pole hh) hj)
      (Third.R_pos p w.H.1 hh)
  rw [w.second hx' hh.ne']
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha w.q.le) hd.le).trans_lt hz)

end Range

end
end FourCycles.One.Stable.Power
