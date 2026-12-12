module

public import FourCycles.SourceReciprocal

@[expose] public section

/-!
# Exterior comparison at the critical coefficient (§11.2)

Separate the pole and the J component from the smooth profile
peaking at the section. The latter's force, including the affine
term, has a rational lower bound with a double zero at the
section. Its slope deficit never exceeds kC+γ.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source

def boundC (p : Params) := p.k*(p.t/p.A)^2-p.t/p.A
def boundD (p : Params) := p.t^2*(p.k-(1+p.q)*p.A)*(1+p.A)^2/p.A^2

variable {p : Params} (s : Source p) {x y : ℝ}
include s

theorem bound_eq : boundD p*p.f p.p = boundC p+p.γ/p.k := by
  have hk := s.hk
  have ha := s.hp.1
  have hq := s.hq
  unfold boundD boundC Params.f Params.p Params.γ Params.t
  field_simp
  unfold Params.k
  ring

theorem limit_force (hy : 0 < y) :
    (boundD p*(1-p.f p.p-z y)-p.γ*K p y)*y^2*(1+y) =
      (y-p.A)^2*(p.q*p.t^2/p.A-boundC p*y) := by
  have hk := s.hk
  have ha := s.hp.1
  have hq := s.hq
  have hr : boundD p*(1-p.f p.p-z y)-p.γ*K p y =
      boundD p*(1-z y)-(boundC p+p.γ/p.k)-p.γ*K p y := by linarith only [s.bound_eq]
  rw [hr]
  unfold boundD boundC z K Params.γ Params.t
  field_simp
  unfold Params.k
  ring

theorem bound_pos (hy : y ∈ Ioo 0 p.A) (hq : 1/3 ≤ p.q)
    (hC : boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) :
    0 ≤ weight p*(1-p.f p.p-z y)-p.γ*K p y := by
  have hx : z y ∈ Ioo 0 p.p := ⟨(z_mem hy.1).1,z_order hy.1 hy.2⟩
  have hA := s.hp.1
  have hq' := s.hq
  have hd : boundD p ≤ weight p := by
    rw [weight,le_div_iff₀ s.f_pos,s.bound_eq,theta_eq]
    exact add_le_add_left hC _
  have hv : boundC p*p.A ≤ p.q*p.t^2/p.A := by
    rw [Params.p,le_div_iff₀ (by linarith)] at hp
    have he : (p.q*p.t^2/p.A-boundC p*p.A)*p.A = p.t^2*((1+2*p.q)*p.A+2*p.q-1) := by
      unfold boundC Params.k Params.t
      field_simp
      ring
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hA
    rw [he]
    exact mul_nonneg (sq_nonneg _) (by linarith only [hp])
  have hw : boundC p*y ≤ p.q*p.t^2/p.A := by
    rcases le_total 0 (boundC p) with h | h
    · exact (mul_le_mul_of_nonneg_left hy.2.le h).trans hv
    exact (mul_nonpos_of_nonpos_of_nonneg h hy.1.le).trans (by positivity)
  have hb : 0 ≤ boundD p*(1-p.f p.p-z y)-p.γ*K p y := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hy.1)
    apply nonneg_of_mul_nonneg_left _ (show 0 < 1+y by linarith [hy.1])
    rw [s.limit_force hy.1]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hw)
  linarith only [hb,mul_le_mul_of_nonneg_right hd (s.section_peak hx hq).1.le]

theorem bound_slope (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q)) :
    -g p x*weight p*Y p (p.f p.p) x < n p := by
  have hp := (s.positive_small hq hA).2
  have hk : p.k < 1 := by unfold Params.k;linarith
  have hn : n p = weight p*((1-p.p)*(p.k-p.p)) := by
    have h := s.weight_eq
    rw [theta_eq,Params.f] at h
    have := s.hk.ne'
    field_simp at h
    unfold n
    linarith only [h]
  have he : -g p x*Y p (p.f p.p) x = (1-p.p)*x^2*(1+p.k-p.p-x) := by
    have := s.hk.ne'
    have := (sub_neg.mpr hx.2).ne
    unfold g Y Params.f
    field_simp
    ring
  have hlt : x^2*(1+p.k-p.p-x) < p.k-p.p := by
    have hx' : 2*x < 1 := by linarith only [hx.2,hp,hk]
    linarith only [mul_lt_mul_of_pos_left (show 1+p.k-p.p-x < 2 by linarith [hx.1,s.pos])
      (sq_pos_of_pos hx.1),mul_lt_mul_of_pos_right hx' hx.1,hx.2,hp]
  rw [hn]
  linarith only [mul_lt_mul_of_pos_left hlt (mul_pos s.weight_pos (sub_pos.mpr s.one)),
    congrArg (fun a => weight p*a) he]

theorem J_product (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) :
    3*(Y p 0 x)^2 < (1-x)*V p 0 x := by
  have hp := sub_pos.mpr (s.below.trans s.b_lt)
  have hk := sub_pos.mpr (hx.2.trans (s.below.trans s.b_lt))
  have hv := sq_pos_of_pos (sub_pos.mpr (hx.2.trans s.one))
  have h₁ := mul_pos (div_pos (R_pos ⟨hx.1,hx.2.trans s.one⟩) (sub_pos.mpr hx.2)) hp
  have h₂ := mul_nonneg (show 0 ≤ 3*p.q-1 by linarith) hk.le
  rw [(J_coeff hx).1,Y]
  linarith only [mul_pos hv (add_pos_of_nonneg_of_pos h₂ h₁)]

theorem positive_left (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q))
    (hC : boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) (hy : y ∈ Ioo 0 p.A)
    (hl : slope p y < -p.k*p.C) :
    (slope p y+p.k*p.C)^2 < p.q*W p y*s.curvature y := by
  let x := z y
  have hx : x ∈ Ioo 0 p.p := ⟨(z_mem hy.1).1,z_order hy.1 hy.2⟩
  have hsmall := (s.positive_small hq hA).2
  have hp' : p.p ≤ p.q := by unfold Params.k at hsmall;linarith only [hsmall,hq]
  let a := p.β-weight p
  let b := weight p
  let j := a*(1-x)
  let d := -g p x*a*Y p 0 x
  let v := (g p x)^2*a*V p 0 x
  have ha : 0 < a := sub_pos.mpr s.weight_lt
  have hb := s.weight_pos
  have hg := (s.left_pole hx).1
  have hf := mul_pos_of_neg_of_neg s.α (s.left_pole hx).2.1
  have hj : 0 < j := mul_pos ha (sub_pos.mpr (hx.2.trans s.one))
  have jd : 3*d^2 < j*v := by
    unfold j d v
    linarith only [mul_lt_mul_of_pos_left (s.J_product hx hq)
      (mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero hg.ne))]
  have hv := pos_of_mul_pos_right ((show 0 ≤ 3*d^2 by positivity).trans_lt jd) hj.le
  have hd : 3*(p.α*M p x)^2 ≤ (p.α*f p x)*(p.α*f₂ p x) := by
    linarith only [mul_le_mul_of_nonneg_left (s.left_pole_bound hx hq hp') (sq_nonneg p.α)]
  have hprod := cauchy_lt hj hf (by norm_num : (0:ℝ) ≤ 3) jd hd
  have he : b*p.f p.p = p.β*p.f s.w.b := s.weight_eq.trans s.level.symm
  have hval : j ≤ s.W₀ y := by
    have hu := s.bound_pos hy hq hC hp
    change 0 ≤ b*(1-p.f p.p-x)-p.γ*K p y at hu
    change (p.β-b)*(1-x) ≤ p.β*(1-p.f s.w.b-x)-p.γ*K p y
    linarith only [hu,he]
  have hcurv : v ≤ p.β*s.U₂ x := by
    obtain ⟨hu,_,h⟩ := s.section_peak hx hq
    have hv' := pos_of_mul_pos_right ((show 0 ≤ 3*(Y p (p.f p.p) x)^2 by positivity).trans_lt h) hu.le
    have heq : a*V p 0 x+b*V p (p.f p.p) x = p.β*V p (p.f s.w.b) x := by
      change (p.β-b)*_ + _ = _
      unfold V Y
      linarith only [congrArg (fun z => (2*(1-x)+R x/(p.p-x))*p.k*z) he]
    rw [s.coeff_curv hx]
    unfold v
    linarith only [congrArg (fun z => (g p x)^2*z) heq,
      mul_pos (sq_pos_of_ne_zero hg.ne) (mul_pos (show 0 < b from hb) hv')]
  have hshift : -slope p y-p.k*p.C < d+p.α*M p x := by
    have hc := s.bound_slope hx hq hA
    have hY : a*Y p 0 x+b*Y p (p.f p.p) x = p.β*Y p (p.f s.w.b) x := by
      change (p.β-b)*_ + _ = _
      unfold Y
      linarith only [congrArg (fun c => p.k*c) he]
    change -g p x*b*Y p (p.f p.p) x < p.k*p.C+p.γ at hc
    rw [s.slope_eq hy.1 hy.2.ne]
    change -(p.γ-p.β*s.Z x-p.α*M p x)-p.k*p.C < d+p.α*M p x
    rw [s.coeff_eq]
    unfold d
    linarith only [hc,congrArg (fun z => -g p x*z) hY]
  have hres := pow_le_pow_left₀ (show 0 ≤ -slope p y-p.k*p.C by linarith only [hl]) hshift.le 2
  have hle := mul_le_mul (add_le_add_left hval (p.α*f p x)) (add_le_add_left hcurv (p.α*f₂ p x))
    (add_pos hv (mul_pos_of_neg_of_neg s.α (s.left_pole hx).2.2)).le (add_pos (hj.trans_le hval) hf).le
  have hbound := mul_lt_mul_of_pos_left (hprod.trans_le hle) s.hq
  rw [mul_assoc,s.product_norm hy.1 hy.2.ne]
  change _ < p.q*((s.W₀ y+p.α*f p x)*(p.β*s.U₂ x+p.α*f₂ p x))
  linarith only [hbound,hres,mul_nonneg (show 0 ≤ 3*p.q-1 by linarith) (sq_nonneg (d+p.α*M p x))]

theorem positive_product (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q))
    (hC : boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) {l n : ℝ}
    (hl : l ∈ Ioo 0 p.A) (hn : p.A < n) (hw : 0 < W p n) (hv : 0 < W p l)
    (he : slope p n = slope p l) : W p n*s.curvature n < W p l*s.curvature l := by
  rcases le_or_gt (s.curvature n) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos hw.le h).trans_lt (mul_pos hv (s.left hl).2)
  have hd := (he.trans_lt (s.left hl).1).le
  have ha := s.positive_right hq hA hn hd h
  have hb := s.positive_left hq hA hC hp hl (he ▸ (s.right hn hd h.le).1)
  apply lt_of_mul_lt_mul_left _ s.hq.le
  rw [he] at ha
  linarith only [ha,hb]

end FourCycles.Saddle.Source
