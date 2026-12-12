module

public import FourCycles.SourceLimit

@[expose] public section

/-!
# Auxiliary powers for the large-ratio comparison (§11.4)

The height derivative factors into a ratio of affine functions
and a single exponential with nonincreasing exponent. This
factorization also covers a maximum exactly at the fold.
-/
noncomputable section
open Set
namespace FourCycles.Saddle

def eta (p : Params) := (1+p.q)/2

structure SourceProxy (p : Params) where
  h : LowIndex p
  c : ℝ
  u : ℝ
  a : ℝ
  one : 1 ≤ c
  pow : 1 ≤ u
  lim : u*eta p ≤ p.k
  pos : 0 < a
  bound : a ≤ p.A
  eqn : (2+u-2*c)*a = 2*c

namespace SourceProxy
variable {p : Params} (g : SourceProxy p)

def B (y : ℝ) := g.c+(g.c-1)*y
def F (y : ℝ) := Real.exp (-eta p*(2*Real.log (z y)+g.u*Real.log (g.c-z y)))
def T (y : ℝ) := (g.u/(g.c-z y)-2/z y)/(1+y)^2
def M (y : ℝ) := Real.exp ((g.u*eta p-p.k)*Real.log (1+y)-(1+g.u*eta p)*Real.log (g.B y))
def D (y : ℝ) := eta p*(2+g.u-2*g.c)*((y-g.a)/(y-p.A))*g.M y

include g
theorem eta_pos : 0 < eta p := by unfold eta;linarith [g.h.lo]
theorem coeff : 0 < 2+g.u-2*g.c := pos_of_mul_pos_left (by rw [g.eqn];linarith [g.one]) g.pos.le

theorem Bpos {y : ℝ} (hy : 0 < y) : 0 < g.B y :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le g.one) (mul_nonneg (sub_nonneg.mpr g.one) hy.le)

theorem B_eq {y : ℝ} (hy : 0 < y) : g.c-z y = g.B y/(1+y) := by
  unfold B z
  field_simp
  ring

theorem Fpos (y : ℝ) : 0 < g.F y := Real.exp_pos _
theorem Mpos (y : ℝ) : 0 < g.M y := Real.exp_pos _

theorem deriv {y : ℝ} (hy : 0 < y) : HasDerivAt g.F (g.F y*eta p*g.T y) y := by
  have h := z_deriv hy
  have hx := z_mem hy
  have hc := sub_pos.mpr (hx.2.trans_le g.one)
  apply (((((h.log hx.1.ne').const_mul 2).add
    (((h.const_sub g.c).log hc.ne').const_mul g.u)).const_mul (-eta p)).exp).congr_deriv
  unfold T F
  simp only [Pi.add_apply]
  ring

theorem F_eq {y : ℝ} (hy : 0 < y) :
    g.F y = S p y*g.M y*(1+y)^2*g.B y/y^2 := by
  have hu : 0 < 1+y := by linarith
  have hb := g.Bpos hy
  have hs := S_pos p hy
  have hm := g.Mpos y
  apply Real.strictMonoOn_log.injOn (g.Fpos y) (show 0 < S p y*g.M y*(1+y)^2*g.B y/y^2 by positivity)
  rw [F,Real.log_exp,g.B_eq hy,z,Real.log_div hy.ne' hu.ne',Real.log_div hb.ne' hu.ne']
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) hb.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul hs.ne' hm.ne',
    Real.log_pow,Real.log_pow,S,Real.log_rpow hy,M,Real.log_exp]
  unfold eta Params.k
  ring

theorem factor {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    g.F y*eta p*g.T y = g.D y*heightD p y := by
  have hb := g.Bpos hy
  rw [g.F_eq hy,T,g.B_eq hy]
  unfold D heightD z
  field_simp
  unfold B
  linear_combination (S p y*g.M y*eta p)*g.eqn

theorem M_anti : AntitoneOn g.M (Ioi 0) := by
  intro x hx y _ h
  have hh : 0 < 1+x := by linarith [show 0 < x from hx]
  have hb : g.B x ≤ g.B y := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr g.one)]
  unfold M
  rw [Real.exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonpos_left (Real.log_le_log hh (by linarith)) (sub_nonpos.mpr g.lim))
    (mul_le_mul_of_nonneg_left (Real.log_le_log (g.Bpos hx) hb)
      (by have := g.pow;have := g.eta_pos;positivity))

theorem D_pos {y : ℝ} (hy : y < g.a ∨ p.A < y) : 0 < g.D y := by
  have h : 0 < (y-g.a)/(y-p.A) := by
    rcases hy with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans_le g.bound))
    exact div_pos (sub_pos.mpr (g.bound.trans_lt h)) (sub_pos.mpr h)
  exact mul_pos (mul_pos (mul_pos g.eta_pos g.coeff) h) (g.Mpos y)

theorem D_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hs : y < g.a ∨ p.A < x ∨ g.a = p.A ∧ x < p.A ∧ p.A < y) : g.D y ≤ g.D x := by
  have hh : (y-g.a)/(y-p.A) ≤ (x-g.a)/(x-p.A) := by
    rcases hs with h | h | ⟨he,h,h'⟩
    · have ht := h.trans_le g.bound
      rw [show y-p.A=-(p.A-y) by ring,show x-p.A=-(p.A-x) by ring,div_neg,div_neg,
        neg_le_neg_iff,div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr g.bound)]
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr g.bound)]
    rw [he,div_self (sub_ne_zero.mpr h'.ne'),div_self (sub_ne_zero.mpr h.ne)]
  have h₁ : 0 < g.D x := g.D_pos (hs.elim (fun h => .inl (hxy.trans_lt h))
    (fun h => h.elim Or.inr (fun h => Or.inl (h.2.1.trans_eq h.1.symm))))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (mul_pos g.eta_pos g.coeff).le)
    (g.M_anti hx (hx.trans_le hxy) hxy) (g.Mpos y).le (pos_of_mul_pos_left h₁ (g.Mpos x).le).le

theorem minimum : g.F g.a ≤ g.F p.A := by
  rcases g.bound.eq_or_lt with he | hlt
  · rw [he]
  have hs : StrictMonoOn g.F (Icc g.a p.A) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hy => (g.deriv (g.pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    have hh := g.pos.trans hy.1
    rw [(g.deriv hh).deriv,g.factor hh hy.2.ne]
    refine mul_pos_of_neg_of_neg ?_ (heightD_left p hh hy.2)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos g.eta_pos g.coeff)
      (div_neg_of_pos_of_neg (sub_pos.mpr hy.1) (sub_neg.mpr hy.2))) (g.Mpos y)
  exact (hs (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt).le

end SourceProxy
end FourCycles.Saddle
