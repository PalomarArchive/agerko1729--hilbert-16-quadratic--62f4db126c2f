module

public import FourCycles.SinhGrowth
public import FourCycles.SinkStrict

@[expose] public section

/-! # Logarithmic coordinates for testing a nonpositive secant (§10.5) -/

namespace FourCycles.SinhPair
open Real FourCycles.Saddle Set Filter
open scoped Topology
noncomputable section

def m (p : Params) := p.k/p.q
def X (p : Params) (l n : ℝ) := p.q * ((log n - log l)/2)
def Y (l n : ℝ) := exp ((log n + log l)/2)
def Z (p : Params) (l n : ℝ) := exp (((log n + log l)/2)*p.k)

theorem exponents {p : Params} (hq : 0 < p.q) {l n : ℝ} (hl : 0 < l) (hn : 0 < n) :
    let x := X p l n
    let v := exp (m p*x)
    let u := exp x
    n = Y l n * (v*u) ∧ l = Y l n / (v*u) ∧
      S p n = Z p l n * v ∧ S p l = Z p l n / v := by
  have he : m p * X p l n = p.k*((log n-log l)/2) := by unfold m X; field_simp
  dsimp only
  rw [he]
  unfold Y Z X S
  rw [rpow_def_of_pos hn,rpow_def_of_pos hl]
  simp only [← exp_add,← exp_sub]
  constructor
  · rw [show (log n+log l)/2+(p.k*((log n-log l)/2)+p.q*((log n-log l)/2))=log n by
      unfold Params.k; ring,exp_log hn]
  constructor
  · rw [show (log n+log l)/2-(p.k*((log n-log l)/2)+p.q*((log n-log l)/2))=log l by
      unfold Params.k; ring,exp_log hl]
  constructor <;> congr 1 <;> ring

theorem X_pos {p : Params} (hq : 0 < p.q) {l n : ℝ} (hl : 0 < l) (hln : l < n) :
    0 < X p l n := mul_pos hq (div_pos (sub_pos.mpr (log_lt_log hl hln)) (by norm_num))

/-- The divided powers in the equal-height relation share one factor. -/
theorem powers {p : Params} (hq : 0 < p.q) {l n : ℝ} (hl : 0 < l) (hn : 0 < n) :
    let x := X p l n
    let y := Y l n
    let a := Z p l n
    S p n - S p l = 2*a*sinh (m p*x) ∧
    S p l/l - S p n/n = 2*a*sinh x/y ∧
    S p l/l^2 - S p n/n^2 = 2*a*sinh ((m p+2)*x)/y^2 := by
  obtain ⟨he,hf,hg,hh⟩ := exponents hq hl hn
  let x := X p l n
  let y := Y l n
  let a := Z p l n
  change n = y*(exp (m p*x)*exp x) at he
  change l = y/(exp (m p*x)*exp x) at hf
  change S p n = a*exp (m p*x) at hg
  change S p l = a/exp (m p*x) at hh
  change S p n - S p l = 2*a*sinh (m p*x) ∧
    S p l/l - S p n/n = 2*a*sinh x/y ∧
    S p l/l^2 - S p n/n^2 = 2*a*sinh ((m p+2)*x)/y^2
  rw [hg,hh,he,hf]
  have hY : 0 < y := exp_pos _
  rw [show (m p+2)*x = m p*x+(x+x) by ring]
  simp only [sinh_eq,exp_neg,exp_add]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem quadratic {p : Params} (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ}
    (hl : 0 < l) (hln : l < n) (he : height p l = height p n) :
    R (m p) (X p l n) * (Y l n)^2 = c (m p) p.A (Y l n) + b (m p) p.A (X p l n) := by
  have hn := hl.trans hln
  have hS := sinh_pos_iff.mpr (X_pos hq hl hln)
  have ha : 0 < Z p l n := exp_pos _
  have hy : 0 < Y l n := exp_pos _
  have hh : (S p n - S p l) / p.k = (p.A-1)/p.q*(S p l/l - S p n/n) +
      p.A/(1+p.q)*(S p l/l^2 - S p n/n^2) := by
    rw [height_eq p (by linarith)] at he
    have hf : F p l = F p n := by linarith only [he]
    unfold F K at hf
    simp only [div_eq_mul_inv,mul_inv_rev] at hf ⊢
    linear_combination hf
  obtain ⟨h₁,h₂,h₃⟩ := powers hq hl hn
  rw [h₁,h₂,h₃] at hh
  have hm : m p+2 = (1+p.q)/p.q := by unfold m Params.k; field_simp; ring
  have hrat : m p / (m p+2) = p.k/(1+p.q) := by rw [hm,m]; field_simp
  unfold c b R
  rw [show m p*p.A/(m p+2) = m p/(m p+2)*p.A by ring,hrat]
  change _ = p.k/p.q*(p.A-1)*Y l n + _
  field_simp at hh ⊢
  linarith only [hh]

theorem formula {p : Params} (hq : 0 < p.q) (hk : 0 < p.k) {l n : ℝ}
    (hl : 0 < l) (hln : l < n) :
    J p l / J p n = 1 + (Y l n / R (m p) (X p l n)-1) *
      (1-exp (-(2*m p*X p l n)))/(1+l) := by
  have hn := hl.trans hln
  let x := X p l n
  let y := Y l n
  let a := Z p l n
  let v := m p*x
  have hx : 0 < x := X_pos hq hl hln
  have hv : 0 < v := mul_pos (div_pos hk hq) hx
  have hy : 0 < y := exp_pos _
  have ha : 0 < a := exp_pos _
  have hs := sinh_pos_iff.mpr hv
  have ht := sinh_pos_iff.mpr hx
  obtain ⟨he,hf,hg,hh⟩ := exponents hq hl hn
  change n = y*(exp v*exp x) at he
  change l = y/(exp v*exp x) at hf
  change S p n = a*exp v at hg
  change S p l = a/exp v at hh
  rw [mul_assoc 2]
  change (S p l/(1+l))/(S p n/(1+n)) = 1+(y/(sinh v/sinh x)-1)*(1-exp (-(2*v)))/(1+l)
  rw [hg,hh]
  field_simp
  rw [he,hf,show 2*v=v+v by ring]
  simp only [sinh_eq,exp_neg,exp_add]
  field_simp; ring

end
end FourCycles.SinhPair
