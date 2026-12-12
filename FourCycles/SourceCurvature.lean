module

public import FourCycles.SourceRight

@[expose] public section

/-!
# Normalized source curvatures (§11)

Dividing the force by y^k and multiplying its height curvature by
the same factor eliminates fractional powers from their product.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source

theorem cauchy {a b c d e x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ c)
    (h : c*x^2 ≤ a*b) (h' : c*y^2 ≤ d*e) : c*(x+y)^2 ≤ (a+d)*(b+e) := by
  apply (mul_le_mul_iff_left₀ (mul_pos ha hd)).mp
  linarith only [mul_nonneg hc (sq_nonneg (d*x-a*y)),
    mul_le_mul_of_nonneg_left h (mul_pos hd (add_pos ha hd)).le,
    mul_le_mul_of_nonneg_left h' (mul_pos ha (add_pos ha hd)).le]

theorem cauchy_lt {a b c d e x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ c)
    (h : c*x^2 < a*b) (h' : c*y^2 ≤ d*e) : c*(x+y)^2 < (a+d)*(b+e) := by
  apply (mul_lt_mul_iff_left₀ (mul_pos ha hd)).mp
  linarith only [mul_nonneg hc (sq_nonneg (d*x-a*y)),
    mul_lt_mul_of_pos_left h (mul_pos hd (add_pos ha hd)),
    mul_le_mul_of_nonneg_left h' (mul_pos ha (add_pos ha hd)).le]

theorem cauchy_sub {a b c d e x y : ℝ} (ha : d < a) (hd : 0 < d) (hc : 0 ≤ c)
    (h : a*b < c*x^2) (h' : c*y^2 ≤ d*e) : (a-d)*(b-e) < c*(x-y)^2 := by
  by_contra! hn
  simpa only [sub_add_cancel,not_le_of_gt h] using cauchy (sub_pos.mpr ha) hd hc hn h'

variable {p : Params} (s : Source p)

def R (x : ℝ) := x*(1-x)
def g (p : Params) (x : ℝ) := (1-p.p)*x^2/(x-p.p)
def f (p : Params) (x : ℝ) := (1-p.p)*(1-x)/(x-p.p)
def U (x : ℝ) := s.w.P-x
def U₂ (x : ℝ) := -R x*g p x*s.Zd x
def f₂ (p : Params) (x : ℝ) := -R x*g p x*Md p x
def W₀ (y : ℝ) := p.β*s.U (z y)-p.γ*K p y

theorem R_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < R x := mul_pos hx.1 (sub_pos.mpr hx.2)
include s
theorem left_pole {x : ℝ} (hx : x ∈ Ioo 0 p.p) :
    g p x < 0 ∧ f p x < 0 ∧ f₂ p x < 0 := by
  have hx' : x ∈ Ioo 0 1 := ⟨hx.1,hx.2.trans s.one⟩
  have hu := sub_pos.mpr s.one
  have hg : g p x < 0 := div_neg_of_pos_of_neg (mul_pos hu (sq_pos_of_pos hx.1)) (sub_neg.mpr hx.2)
  exact ⟨hg,div_neg_of_pos_of_neg (mul_pos hu (sub_pos.mpr hx'.2)) (sub_neg.mpr hx.2),
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos (R_pos hx')) hg)
      (s.Md_neg hx' hx.2.ne)⟩

theorem right_pole {x : ℝ} (hx : x ∈ Ioo p.p 1) :
    0 < g p x ∧ 0 < f p x ∧ 0 < f₂ p x := by
  have hx' : x ∈ Ioo 0 1 := ⟨s.pos.trans hx.1,hx.2⟩
  have hu := sub_pos.mpr s.one
  have hg : 0 < g p x := div_pos (mul_pos hu (sq_pos_of_pos hx'.1)) (sub_pos.mpr hx.1)
  exact ⟨hg,div_pos (mul_pos hu (sub_pos.mpr hx'.2)) (sub_pos.mpr hx.1),
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (R_pos hx')) hg)
      (s.Md_neg hx' hx.1.ne')⟩

theorem W_norm {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    W p y = S p y*(s.W₀ y + p.α*f p (z y)) := by
  have h := s.hp.1
  rw [force p s.hp hy hn,←s.level]
  unfold W₀ U Shape.P f J F pole
  rw [s.z_sub hy]
  unfold z Params.p
  field_simp
  ring

theorem curvature_norm {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    s.curvature y*S p y = p.β*s.U₂ (z y)+p.α*f₂ p (z y) := by
  have := s.hp.1
  have := (S_pos p hy).ne'
  unfold curvature U₂ f₂ Qd R g heightD
  rw [s.z_sub hy]
  unfold z Params.p
  field_simp
  ring

theorem product_norm {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    W p y*s.curvature y = (s.W₀ y+p.α*f p (z y))*(p.β*s.U₂ (z y)+p.α*f₂ p (z y)) := by
  rw [s.W_norm hy hn,←s.curvature_norm hy hn]
  ring

theorem Z_eq (x : ℝ) : s.Z x = g p x*(s.w.c-x)*(x-s.w.b) := by
  unfold Z H ratio g; ring

theorem U_eq (x : ℝ) :
    (s.w.c-x)*(s.w.b-x) = (p.k-x)*s.U x-(1-s.w.P)*x := by
  have h := (eq_div_iff s.hk.ne').mp s.w.P_eq
  unfold U Shape.c at *
  linarith only [h]

theorem log_bound {x : ℝ} (hx : x ∈ Ioo 0 1) (hne : x ≠ p.p) (hz : 0 < s.Z x) :
    (2-3*x)*s.Z x < R x*s.Zd x := by
  have hr : 0 < s.ratio x := pos_of_mul_pos_right hz (mul_pos (sub_pos.mpr s.one) (s.H_pos hx)).le
  have hH : (2-3*x)*s.H x < R x*s.Hd x := by
    unfold H R Hd
    linarith only [mul_pos (pow_pos hx.1 3) (sub_pos.mpr s.c)]
  unfold Z Zd
  linarith only [mul_pos (mul_pos (mul_pos (sub_pos.mpr s.one) (R_pos hx)) (s.H_pos hx)) (s.rd_pos hne),
    mul_lt_mul_of_pos_left hH (mul_pos (sub_pos.mpr s.one) hr)]

theorem left_smooth {x : ℝ} (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) :
    0 < s.U x ∧ 0 < s.Z x ∧ 0 < s.U₂ x ∧ 3*(s.Z x)^2 < s.U x*s.U₂ x := by
  have hu : 0 < s.U x := sub_pos.mpr ((hx.2.trans s.below).trans s.w.P_gt)
  have hg := (s.left_pole hx).1
  have hz : 0 < s.Z x := by
    rw [s.Z_eq]
    exact mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos hg (sub_pos.mpr ((hx.2.trans s.one).trans s.c)))
      (sub_neg.mpr (hx.2.trans s.below))
  have h := s.log_bound ⟨hx.1,hx.2.trans s.one⟩ hx.2.ne hz
  have h' : 3*(p.k-x)*s.Z x < R x*s.Zd x :=
    (mul_le_mul_of_nonneg_right (by unfold Params.k; linarith) hz.le).trans_lt h
  have he : s.Z x ≤ -g p x*(p.k-x)*s.U x := by
    rw [s.Z_eq]
    linarith only [congrArg (fun u => g p x*u) (s.U_eq x),
      mul_nonpos_of_nonpos_of_nonneg hg.le (mul_nonneg (sub_nonneg.mpr s.w.P_le) hx.1.le)]
  have hs : 3*(s.Z x)^2 < s.U x*s.U₂ x := by
    unfold U₂
    linarith only [mul_lt_mul_of_pos_left h' (mul_pos (neg_pos.mpr hg) hu),
      mul_le_mul_of_nonneg_left he hz.le]
  exact ⟨hu,hz,pos_of_mul_pos_right ((by positivity : 0 < 3*(s.Z x)^2).trans hs) hu.le,hs⟩

theorem pole_product {x : ℝ} (hx : x ∈ Ioo 0 1) (hn : x ≠ p.p) :
    (f p x*f₂ p x-3*(M p x)^2)*(D p x)^2 =
      (M p x)^2*(p.p-x)*((3*p.q-1)*D p x+(p.q-p.p)*R x) := by
  have := (s.D_pos hx).ne'
  have := hx.1.ne'
  have := (sub_pos.mpr hx.2).ne'
  unfold f f₂ Md M R g
  field_simp
  unfold D Params.k
  ring

theorem left_pole_bound {x : ℝ} (hx : x ∈ Ioo 0 p.p) (hq : 1/3 ≤ p.q) (hp : p.p ≤ p.q) :
    3*(M p x)^2 ≤ f p x*f₂ p x := by
  have hh : x ∈ Ioo 0 1 := ⟨hx.1,hx.2.trans s.one⟩
  have hd := s.D_pos hh
  have := R_pos hh
  have := sub_pos.mpr hx.2
  have : 0 ≤ 3*p.q-1 := by linarith
  have := sub_nonneg.mpr hp
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hd)
  rw [s.pole_product hh hx.2.ne]
  positivity

theorem left_product {y : ℝ} (hy : y ∈ Ioo 0 p.A) (hq : 1/3 ≤ p.q)
    (hp : p.p ≤ p.q) (hK : K p y ≤ 0) :
    3*(p.γ-slope p y)^2 < W p y*s.curvature y := by
  let x := z y
  have hx : x ∈ Ioo 0 p.p := ⟨(z_mem hy.1).1,z_order hy.1 hy.2⟩
  obtain ⟨hu,hz,hu',hs⟩ := s.left_smooth hx hq
  obtain ⟨_,hf,hf'⟩ := s.left_pole hx
  have hp' := s.left_pole_bound hx hq hp
  have h₁ : 3*(p.β*s.Z x)^2 < (p.β*s.U x)*(p.β*s.U₂ x) := by
    linarith only [mul_lt_mul_of_pos_left hs (sq_pos_of_pos s.hβ)]
  have h₂ : 3*(p.α*M p x)^2 ≤ (p.α*f p x)*(p.α*f₂ p x) := by
    linarith only [mul_le_mul_of_nonneg_left hp' (sq_nonneg p.α)]
  have hh := cauchy_lt (mul_pos s.hβ hu) (mul_pos_of_neg_of_neg s.α hf)
    (by norm_num : (0:ℝ) ≤ 3) h₁ h₂
  have hγ := gamma_pos p s.hp
  have ht := mul_nonpos_of_nonneg_of_nonpos hγ.le hK
  have hv := add_pos (mul_pos s.hβ hu') (mul_pos_of_neg_of_neg s.α hf')
  rw [s.slope_eq hy.1 hy.2.ne,s.product_norm hy.1 hy.2.ne]
  change 3*(p.γ-(p.γ-p.β*s.Z x-p.α*M p x))^2 <
    (p.β*s.U x-p.γ*K p y+p.α*f p x)*(p.β*s.U₂ x+p.α*f₂ p x)
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg ht hv.le]

end FourCycles.Saddle.Source
