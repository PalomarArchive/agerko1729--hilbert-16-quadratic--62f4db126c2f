module

public import FourCycles.SinhPair

@[expose] public section

/-! # Growth of the scaled positive root in §10.5 -/

namespace FourCycles.SinhPair
open Real
noncomputable section

def R (m x : ℝ) := sinh (m*x) / sinh x
def r (m x : ℝ) := G (m*x)-G x
def c (m A y : ℝ) := m*(A-1)*y
def b (m A x : ℝ) := m*A/(m+2)*R (m+2) x

theorem R_pos {m x : ℝ} (hm : 0 < m) (hx : 0 < x) : 0 < R m x :=
  div_pos (sinh_pos_iff.mpr (mul_pos hm hx)) (sinh_pos_iff.mpr hx)

theorem R_deriv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (R m) (R m x * r m x / x) x := by
  have h₁ := sinh_pos_iff.mpr (mul_pos hm hx)
  have h₂ := sinh_pos_iff.mpr hx
  have he := ((hasDerivAt_sinh (m*x)).comp x ((hasDerivAt_id x).const_mul m)).div
    (hasDerivAt_sinh x) h₂.ne'
  convert! he using 1
  simp only [Function.comp_apply,mul_one,R,r,G,H]
  field_simp

theorem R_product {m x : ℝ} (hm : 0 < m) (hm' : m < 2) (hx : 0 < x) :
    m*(m+2)*cosh (m*x)*(1+cosh (m*x)) < 2*R m x*R (m+2) x := by
  have hi := product (mul_pos hm hx) (show m*x/2 < x by nlinarith)
  have hh := mul_lt_mul_of_pos_left hi (show 0 < m*(m+2) by positivity)
  have hs := sinh_pos_iff.mpr hx
  have he : m*(m+2)*(2*U (m*x)*N (m*x) x) = 2*R m x*R (m+2) x := by
    rw [N,show m*x+2*x=(m+2)*x by ring]
    unfold U R; field_simp
  rw [he] at hh
  linarith only [hh]

theorem b_pos {m A x : ℝ} (hm : 0 < m) (hA : 0 < A) (hx : 0 < x) : 0 < b m A x :=
  mul_pos (by positivity) (R_pos (by linarith) hx)

theorem c_bound {m A x y : ℝ} (hm : 0 < m) (hm' : m < 2) (hA : 0 < A) (hA' : A ≤ 2)
    (hx : 0 < x) (hy : 0 < y) (he : R m x*y^2 = c m A y + b m A x) :
    c m A y*cosh (m*x) < b m A x := by
  by_contra! h
  let Z := cosh (m*x)
  have hZ : 0 < Z := cosh_pos _
  have hR := R_pos hm hx
  have hC : c m A y ≤ m*y := by
    unfold c
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA') (mul_pos hm hy).le]
  have he' : R m x*y ≤ m*(1+Z) := by
    apply (mul_le_mul_iff_left₀ hy).mp
    change b m A x ≤ c m A y*Z at h
    linarith only [he,h,mul_le_mul_of_nonneg_right hC (show 0 ≤ 1+Z by linarith)]
  have h₂ : 2*R (m+2) x ≤ (m+2)*Z*y := by
    apply (mul_le_mul_iff_right₀ (mul_pos hm hA)).mp
    unfold b c at h
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)] at h
    change _ ≤ m*(A-1)*y*Z*(m+2) at h
    linarith only [h,mul_nonneg (sub_nonneg.mpr hA') (show 0 ≤ m*y*Z*(m+2) by positivity)]
  have hp := R_product hm hm' hx
  change m*(m+2)*Z*(1+Z) < _ at hp
  linarith only [hp,mul_le_mul_of_nonneg_left h₂ hR.le,
    mul_le_mul_of_nonneg_right he' (show 0 ≤ (m+2)*Z by positivity)]

theorem root_gain {m A x y : ℝ} (hm : 0 < m) (hm' : m < 2) (hA : 0 < A)
    (hcase : m ≤ 1 ∨ A ≤ 2) (hx : 0 < x) (hy : 0 < y)
    (he : R m x*y^2 = c m A y + b m A x) :
    r m x * (3*b m A x + 2*c m A y) < r (m+2) x * b m A x := by
  have hb := b_pos hm hA hx
  have hh := mul_pos (R_pos hm hx) (sq_pos_of_pos hy)
  have hr : 0 < r (m+2) x := sub_pos.mpr (G_mono hx (show 0<(m+2)*x by positivity) (by nlinarith))
  rcases le_or_gt (r m x) 0 with hl | hl
  · exact (mul_nonpos_of_nonpos_of_nonneg hl (by linarith)).trans_lt (mul_pos hr hb)
  have hupper : A ≤ 2 := by
    rcases hcase with hu | hu
    · exact ((sub_pos.mp hl).not_ge
        (G_mono.monotoneOn (mul_pos hm hx) hx (by nlinarith))).elim
    exact hu
  have hgt := growth (mul_pos hm hx) (show m*x/2 < x by nlinarith)
  rw [show m*x+2*x = (m+2)*x by ring] at hgt
  change (3+2/cosh (m*x))*r m x < r (m+2) x at hgt
  have hc := (lt_div_iff₀ (cosh_pos (m*x))).mpr (c_bound hm hm' hA hupper hx hy he)
  have h₁ := mul_lt_mul_of_pos_left hc hl
  have h₂ := mul_lt_mul_of_pos_right hgt hb
  simp only [div_eq_mul_inv] at h₁ h₂
  linarith only [h₁,h₂]

open Filter in
open scoped Topology in
theorem scaled_increases {m A : ℝ} (hm : 0 < m) (hm' : m < 2) (hA : 0 < A)
    (hcase : m ≤ 1 ∨ A ≤ 2) {X Y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : 0 < X t) (hy : 0 < Y t) (hX : HasDerivAt X dx t) (hY : HasDerivAt Y dy t)
    (hxd : 0 < dx) (h : ∀ᶠ u in 𝓝 t, R m (X u)*(Y u)^2 = c m A (Y u)+b m A (X u)) :
    ∃ a, 0 < a ∧ HasDerivAt (fun u => Y u / R m (X u)) a t := by
  let M := R m (X t)
  let v := dx/X t
  let f := r m (X t)
  let g := r (m+2) (X t)
  let B := b m A (X t)
  let C := c m A (Y t)
  have hb : 0 < B := b_pos hm hA hx
  have hm₀ : 0 < M := R_pos hm hx
  have hv : 0 < v := div_pos hxd hx
  have he : M*(Y t)^2 = C+B := h.self_of_nhds
  have hd : HasDerivAt (fun u => R m (X u)) (M*f*v) t := by
    convert! (R_deriv hm hx).comp t hX using 1
    unfold M f v; ring
  have hB : HasDerivAt (fun u => b m A (X u)) (B*g*v) t := by
    have hu := (R_deriv (show 0<m+2 by linarith) hx).comp t hX
    convert! hu.const_mul (m*A/(m+2)) using 1
    unfold B b g v; ring
  have hl := hd.mul (hY.pow 2)
  have hr := (hY.const_mul (m*(A-1))).add hB
  have he' := hl.unique (hr.congr_of_eventuallyEq h)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he'
  have hz : 0 < 2*M*Y t-m*(A-1) := by
    apply pos_of_mul_pos_left (b := Y t) _ hy.le
    unfold C c at he
    linarith only [he,hb,mul_pos hm₀ (sq_pos_of_pos hy)]
  have hgt : f*(3*B+2*C)<g*B := root_gain hm hm' hA hcase hx hy he
  have hh : (dy-Y t*f*v)*(2*M*Y t-m*(A-1)) = v*(g*B-f*(3*B+2*C)) := by
    change M*f*v*Y t^2 + M*(2*Y t*dy) = m*(A-1)*dy+B*g*v at he'
    unfold C c at he ⊢
    linear_combination he' - 3*f*v*he
  have hdy := pos_of_mul_pos_left ((mul_pos hv (sub_pos.mpr hgt)).trans_eq hh.symm) hz.le
  refine ⟨(dy-Y t*f*v)/M,div_pos hdy hm₀,?_⟩
  convert! hY.div hd hm₀.ne' using 1
  change _ = (dy*M-Y t*(M*f*v))/M^2
  field_simp

end
end FourCycles.SinhPair
