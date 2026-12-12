module

public import FourCycles.SourceLimit

@[expose] public section

/-!
# Signed curvature on both wings (Lemma 10.6)

No normalization of the residues is needed. The slope minus the
reference level is the product of U and G even beyond the change
of sign of the pole derivative.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.CommonSource
variable (p : Params)

def U (y : ℝ) := y^2/((y-p.A)*(1+y))
def Ud (y : ℝ) := y*((1-p.A)*y-2*p.A)/((y-p.A)*(1+y))^2
def r (y : ℝ) := (p.k-p.q*y)/(1+y)^2
def rd (y : ℝ) := (p.q-2/(1+y))/(1+y)^2
def b (y : ℝ) := -(p.k*p.A+p.q*y)/(y-p.A)^2
def bd (y : ℝ) := (p.q+2*p.A/(y-p.A))/(y-p.A)^2
def G (y : ℝ) := p.β*r p y-p.k*p.θ+p.α*b p y
def Gd (y : ℝ) := p.β*rd p y+p.α*bd p y
def C2 (y : ℝ) := (Ud p y*G p y+U p y*Gd p y)/heightD p y
def smooth (y : ℝ) := p.β/(1+y)-p.θ+p.α/(y-p.A)
def X (y : ℝ) := p.β/(1+y)^2+p.α/(y-p.A)^2

theorem U_deriv {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : HasDerivAt (U p) (Ud p y) y := by
  have h := hasDerivAt_id y
  convert! (h.pow 2).div ((h.sub_const p.A).mul (h.const_add 1))
    (mul_ne_zero (sub_ne_zero.mpr hn) (show 1+y ≠ 0 by linarith)) using 1
  simp [Ud]
  ring

theorem r_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (r p) (rd p y) y := by
  have h := hasDerivAt_id y
  convert! ((h.const_mul p.q).const_sub p.k).div ((h.const_add 1).pow 2) (show (1+y)^2 ≠ 0 by positivity) using 1
  simp [rd,Params.k]
  field_simp
  ring

theorem b_deriv {y : ℝ} (hn : y ≠ p.A) : HasDerivAt (b p) (bd p y) y := by
  have h := hasDerivAt_id y
  convert! (((h.const_mul p.q).const_add (p.k*p.A)).neg).div ((h.sub_const p.A).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr hn)) using 1
  simp [bd,Params.k]
  field_simp
  ring

theorem G_deriv {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : HasDerivAt (G p) (Gd p y) y :=
  (((r_deriv p hy).const_mul p.β).sub_const (p.k*p.θ)).add ((b_deriv p hn).const_mul p.α)

theorem slope_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : slope p y = p.γ+U p y*G p y := by
  have := (S_pos p hy).ne'
  unfold slope regularD Sd Jd poleD heightD U G r b
  field_simp
  ring

theorem slope_d {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    HasDerivAt (slope p) (C2 p y*heightD p y) y := by
  have he : slope p =ᶠ[𝓝 y] fun x => p.γ+U p x*G p x := by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds hn] with z hz hn
    exact slope_eq p hz hn
  rw [C2,div_mul_cancel₀ _ (heightD_ne p hy hn)]
  exact (((U_deriv p hy hn).mul (G_deriv p hy hn)).const_add _).congr_of_eventuallyEq he

theorem G_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : G p y = p.k*smooth p y-y*X p y := by
  unfold G smooth X r b Params.k
  field_simp
  ring

theorem U_right {y : ℝ} (hy : 0 < y) (hA : p.A < y) : 0 < U p y := by
  unfold U; positivity

theorem U_left {y : ℝ} (hy : 0 < y) (hA : y < p.A) : U p y < 0 := by
  exact div_neg_of_pos_of_neg (sq_pos_of_pos hy) (mul_neg_of_neg_of_pos (sub_neg.mpr hA) (by linarith))

theorem Ud_neg {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) (ht : y < p.A ∨ 1 ≤ p.A) :
    Ud p y < 0 := by
  have hh : (1-p.A)*y-2*p.A < 0 := by
    rcases ht with h | h
    · linarith only [h,hy,mul_pos (hy.trans h) hy]
    linarith only [h,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hy.le]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy hh)
    (sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) (by linarith)))

theorem rd_neg {y : ℝ} (hy : 0 < y) (hq : p.q < 0) : rd p y < 0 := by
  unfold rd
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hq.trans (by positivity))) (by positivity)

theorem bd_pos {y : ℝ} (hA : 0 < p.A) (hy : p.A < y) (hb : 0 ≤ p.k*p.A+p.q*y) :
    0 < bd p y := by
  unfold bd
  refine div_pos ?_ (sq_pos_of_pos (sub_pos.mpr hy))
  have hh := (lt_div_iff₀ (sub_pos.mpr hy)).mpr
    (show -p.q*(y-p.A) < 2*p.A by unfold Params.k at hb;linarith only [hA,hb])
  linarith only [hh]

variable {p} (s : CommonSource p)
include s
theorem force_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    W p y = -p.γ*F p y+S p y*smooth p y := by
  rw [force_regular p s.h.reg.1 s.h.hk.ne' s.h.reg.2.2.1 (by linarith [s.h.lo]) s.h.reg.2.2.2 hy hn]
  unfold J pole smooth
  ring

theorem near_falls {y : ℝ} (hy : p.A < y) (hq : p.q < 0) (hb : 0 ≤ p.k*p.A+p.q*y) :
    Gd p y < 0 :=
  add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg s.hβ (rd_neg p (s.h.reg.1.trans hy) hq))
    (mul_nonpos_of_nonpos_of_nonneg s.α (bd_pos p s.h.reg.1 hy hb).le)

theorem pole_far {y : ℝ} (hy : p.A < y) (hq : p.q < 0) (hb : p.k*p.A+p.q*y ≤ 0) :
    3*p.A < y ∧ F p y < 0 := by
  have hA := s.h.reg.1
  have hpos := hA.trans hy
  have hk := s.h.hk
  have hP : 0 < 1+2*p.q := by linarith [s.h.lo]
  have h₁ : 3*p.A < y := by
    apply (mul_lt_mul_iff_left₀ (neg_pos.mpr hq)).mp
    unfold Params.k at hb
    linarith only [hb,mul_pos hA hP]
  have h₂ : (1-p.A)/(p.q*y) < 1/p.k := by
    rw [div_lt_iff_of_neg (mul_neg_of_neg_of_pos hq hpos),one_div_mul_eq_div,div_lt_iff₀ hk]
    linarith only [hb,hk]
  have h₃ := div_pos hA (mul_pos (show 0 < 1+p.q by linarith [s.h.lo]) (sq_pos_of_pos hpos))
  exact ⟨h₁,mul_neg_of_pos_of_neg (S_pos p hpos) (by unfold K;rw [neg_div];linarith only [h₂,h₃])⟩

end FourCycles.Saddle.CommonSource
