module

public import FourCycles.SourceCurvature
public import FourCycles.LowWork

@[expose] public section

/-!
# Pole size at a source with a periodic orbit

The equal-height pair can be enlarged until the section radius
is k/q. The scale is at most the ratio of the two radii by
nonnegativity of the second moment about the original section.
At k/q the smooth reference force has nonpositive gap.
-/
noncomputable section
open Set
namespace FourCycles.One
open Saddle

variable {p : Params} {l n : ℝ}

theorem Pair.scale_le (v : Pair p l n) (hp : p.saddleRange) (hq : 0 < p.q)
    {M u : ℝ} (hu : 1 ≤ u) (w : Pair (move p M) (u*l) (u*n)) : u*p.A ≤ M := by
  let a := mass p n-mass p l
  let b := moment p n-moment p l
  let c := moment' p n-moment' p l
  have hln := v.lower.trans v.upper
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨hc,hb,_⟩ := moment_bounds v.pos hln (by linarith) hq.ne'
  change 0 < c at hc
  have hb' : 0 < b := (mul_pos v.pos hc).trans hb
  let f := fun x : ℝ => mass p x-2*p.A*moment p x+p.A^2*moment' p x
  have hd {x : ℝ} (hx : 0 < x) : HasDerivAt f ((x-p.A)^2*S p x/x^3) x := by
    convert! ((massD hp.2.1 hx).sub ((momentD hq.ne' hx).const_mul (2*p.A))).add
      ((momentD' (by linarith) hx).const_mul (p.A^2)) using 1
    unfold rate
    field_simp
    ring
  have hm : MonotoneOn f (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx => (hd hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' : 0 < x := interior_subset hx
        rw [(hd hx').deriv]
        have := S_pos p hx'
        positivity)
  have hv : 0 ≤ a-2*p.A*b+p.A^2*c := by
    have h := hm v.pos v.high hln.le
    unfold f at h
    unfold a b c
    linarith only [h]
  have he : p.A*(b+c) = a+b := by
    have h := v.values (by linarith)
    rw [potential_mean hp hq v.pos,potential_mean hp hq v.high] at h
    unfold a b c
    linarith only [h]
  have h₁ : 0 ≤ a-p.A*b := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 1+p.A by linarith [hp.1])
    linarith only [congrArg (fun x => p.A*x) he,hv]
  have he' : M*(u*b+c) = u*(u*a+b) := by
    have h := w.values (show -1 < p.q by linarith)
    rw [scaled_potential hp hq v.pos hu',scaled_potential hp hq v.high hu'] at h
    have hh := mul_left_cancel₀ (div_ne_zero (S_pos p hu').ne' (pow_ne_zero _ hu'.ne')) h
    unfold a b c
    linarith only [hh]
  apply (mul_le_mul_iff_left₀ (show 0 < u*b+c by positivity)).mp
  linarith only [he',congrArg (fun x => u*x) he,
    mul_nonneg (mul_nonneg hu'.le (sub_nonneg.mpr hu)) h₁]

theorem Pair.level_lt (v : Pair p l n) (hp : p.saddleRange) (hk : 0 < p.k)
    (hq : 1/3 ≤ p.q) (hd : 0 < D p l n) : p.p < p.k ∧ D p l n < p.f p.p := by
  have h := (secant_bounds hp hk v.pos v.lower v.upper).1
  have h' := (div_lt_one (show 0 < 1+n by linarith [v.high])).mpr (show 1 < 1+n by linarith [v.high])
  obtain ⟨w,hc,he⟩ := Shape.exists_level hk hd (h.trans h')
  have hs : S p l < S p n := Real.rpow_lt_rpow v.pos.le (v.lower.trans v.upper) hk
  have hU : w.U l = w.U n := by
    unfold Shape.U
    rw [he]
    have ht := div_mul_cancel₀ (J p n-J p l) (sub_pos.mpr hs).ne'
    change D p l n*(S p n-S p l) = _ at ht
    linarith only [ht]
  have hb : p.p < w.b := by
    by_contra! hn
    have hk' : p.k ≤ 2/3 := by unfold Params.k; linarith
    obtain ⟨z,hz⟩ := w.peak.pair_of_eq v.pos (v.lower.trans v.upper) hU
    have hf := w.small hp z hc (by linarith [w.kin]) hn
    rw [Shape.Δ,hz,v.equal,sub_self] at hf
    exact lt_irrefl _ hf
  have hb' : w.b < p.k := by unfold Shape.c at hc; linarith
  refine ⟨hb.trans hb',?_⟩
  rw [←he]
  exact div_lt_div_of_pos_right (mul_lt_mul (sub_lt_sub_left hb 1)
    (sub_le_sub_left hb.le p.k) (sub_pos.mpr hb') (sub_pos.mpr (hb.trans w.one)).le) hk

theorem Pair.J_bound (v : Pair p l n) (hp : p.saddleRange) (hk : 0 < p.k)
    (hq : 1/3 ≤ p.q) (hr : p.A ≤ p.k/p.q) :
    (p.q*p.A)*J p n ≤ p.k*J p l := by
  have hq' : 0 < p.q := by linarith
  let M := p.k/p.q
  let z := move p M
  obtain ⟨u,hu,w,_⟩ := v.enlarge hp hq' hk hr
  have hu' := zero_lt_one.trans_le hu
  have hM : z.p = p.k := by
    change (p.k/p.q)/(1+p.k/p.q) = p.k
    field_simp
    unfold Params.k
    ring
  have hd : D z (u*l) (u*n) ≤ 0 := by
    by_contra! hh
    have he := (w.level_lt (move_range hp (div_pos hk hq')) hk hq hh).1
    exact hM.not_lt he
  have hs : S z (u*l) < S z (u*n) := Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) hk
  have h : J z (u*n) ≤ J z (u*l) := by
    have he := (div_le_iff₀ (sub_pos.mpr hs)).mp hd
    linarith only [he]
  have he {x : ℝ} (hx : 0 < x) : J z (u*x) = S p u*(S p x/(1+u*x)) := by
    change (u*x)^p.k/(1+u*x) = _
    rw [Real.mul_rpow hu'.le hx.le]
    unfold S
    ring
  rw [he v.high,he v.pos,mul_le_mul_iff_right₀ (S_pos p hu')] at h
  have h₁ : J p n/u ≤ S p n/(1+u*n) := by
    rw [J,div_div]
    have hn := v.high
    apply div_le_div_of_nonneg_left (S_pos p hn).le (by positivity)
    linarith
  have h₂ : S p l/(1+u*l) ≤ J p l :=
    div_le_div_of_nonneg_left (S_pos p v.pos).le (by linarith [v.pos])
      (by linarith only [mul_le_mul_of_nonneg_right hu v.pos.le])
  have h₃ := (div_le_iff₀ hu').mp ((h₁.trans h).trans h₂)
  have h₄ := (le_div_iff₀ hq').mp (v.scale_le hp hq' hu w)
  have hl : 0 < J p l := div_pos (S_pos p v.pos) (by linarith [v.pos])
  linarith only [mul_le_mul_of_nonneg_left h₃ (mul_pos hq' hp.1).le,
    mul_le_mul_of_nonneg_right h₄ hl.le]

end FourCycles.One

namespace FourCycles.Saddle.Source

variable {p : Params} (s : Source p)
def weight (p : Params) := p.θ / p.f p.p
include s

theorem f_pos : 0 < p.f p.p :=
  div_pos (mul_pos (sub_pos.mpr s.one) (sub_pos.mpr (s.below.trans s.b_lt))) s.hk
theorem weight_pos : 0 < weight p := div_pos (theta_pos p s.hp) s.f_pos
theorem weight_eq : weight p*p.f p.p = p.θ := div_mul_cancel₀ _ s.f_pos.ne'
theorem weight_lt : weight p < p.β := by
  rw [weight,div_lt_iff₀ s.f_pos,←s.level]
  apply mul_lt_mul_of_pos_left _ s.hβ
  exact div_lt_div_of_pos_right s.N_upper s.hk

theorem pole_size (hm : matched p) (hq : 1/3 ≤ p.q) :
    -p.α*(1-p.p)*p.k < (p.β-weight p)*(p.k-p.p) := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  obtain ⟨l,n,hl,hlA,hAn,hh,hw⟩ := hm.1
  let w : One.Pair p l n := ⟨hl,hlA,hAn,hh⟩
  have hJ : 0 < J p n := div_pos (S_pos p w.high) (by linarith [w.high])
  have hpol : J p n < pole p n-pole p l := by
    have h₁ : J p n < pole p n := div_lt_div_of_pos_left (S_pos p w.high)
      (sub_pos.mpr hAn) (by linarith [hp.1])
    have h₂ : pole p l < 0 := div_neg_of_pos_of_neg (S_pos p hl) (sub_neg.mpr hlA)
    linarith
  have hS := sub_pos.mpr (S_mono p s.hp hl (hlA.trans hAn))
  rw [force p s.hp hl hlA.ne,force p s.hp w.high hAn.ne',w.values (by linarith [s.hq])] at hw
  have h₁ : -p.α*J p n < p.β*(J p n-J p l)-p.θ*(S p n-S p l) := by
    linarith only [mul_lt_mul_of_pos_left hpol (neg_pos.mpr s.α),hw]
  have hD : 0 < Saddle.D p l n := by
    apply div_pos _ hS
    apply pos_of_mul_pos_right _ s.hβ.le
    linarith only [h₁,mul_pos (neg_pos.mpr s.α) hJ,mul_pos (theta_pos p s.hp) hS]
  have h₂ := (div_lt_iff₀ hS).mp (w.level_lt hp s.hk hq hD).2
  have h₃ : -p.α*J p n < (p.β-weight p)*(J p n-J p l) := by
    rw [←s.weight_eq] at h₁
    linarith only [h₁,mul_lt_mul_of_pos_left h₂ s.weight_pos]
  have h₄ : -p.α*p.k < (p.β-weight p)*(p.k-p.q*p.A) := by
    apply (mul_lt_mul_iff_left₀ hJ).mp
    linarith only [mul_lt_mul_of_pos_left h₃ s.hk,mul_le_mul_of_nonneg_left
      (w.J_bound hp s.hk hq s.radius.le) (sub_pos.mpr s.weight_lt).le]
  have he : (1-p.p)*(p.k-p.q*p.A) = p.k-p.p := by
    have := hp.1
    unfold Params.p Params.k
    field_simp
    ring
  rw [←he]
  linarith only [mul_lt_mul_of_pos_left h₄ (sub_pos.mpr s.one)]

end FourCycles.Saddle.Source
