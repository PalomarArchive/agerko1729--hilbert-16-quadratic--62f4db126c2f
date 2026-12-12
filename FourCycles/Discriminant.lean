module

public import Mathlib.Analysis.Analytic.Constructions
public import FourCycles.Field
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Signatures and generic directions (§2.2)

Binary discriminants include the direction at infinity. The line of
perturbations ends at Q = (x²,y²), where both discriminants are nonzero.
-/

namespace FourCycles.Field

open Set Filter
open scoped Topology

variable (F : Field)

def hXX : ℝ := 2 * (F.X.xx * F.Y.xy - F.X.xy * F.Y.xx)
def hXY : ℝ := 4 * (F.X.xx * F.Y.yy - F.X.yy * F.Y.xx)
def hYY : ℝ := 2 * (F.X.xy * F.Y.yy - F.X.yy * F.Y.xy)

theorem H_apply (z : Plane) :
    F.H z = F.hXX * z.1^2 + F.hXY * z.1 * z.2 + F.hYY * z.2^2 := by
  simp only [H, det, quad, Poly.quad, Poly.dx, Poly.dy, hXX, hXY, hYY]
  ring

def discH : ℝ := F.hXY^2 - 4 * F.hXX * F.hYY

theorem T_apply (z : Plane) :
    F.T z = F.Y.xx * z.1^3 + (F.Y.xy - F.X.xx) * z.1^2 * z.2 +
      (F.Y.yy - F.X.xy) * z.1 * z.2^2 - F.X.yy * z.2^3 := by
  simp only [T, quad, Poly.quad, Poly.eval]
  ring

def discT : ℝ :=
  let a := F.Y.xx
  let b := F.Y.xy - F.X.xx
  let c := F.Y.yy - F.X.xy
  let d := -F.X.yy
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

def negativeDefinite : Prop := ∀ z : Plane, z ≠ 0 → F.H z < 0
def indefinite : Prop := (∃ u, 0 < F.H u) ∧ ∃ v, F.H v < 0

theorem complete_square (z : Plane) :
    4 * F.hXX * F.H z = (2 * F.hXX * z.1 + F.hXY * z.2)^2 - F.discH * z.2^2 := by
  rw [H_apply, discH]
  ring

private theorem sign_product (h : F.discH < 0) {z : Plane} (hz : z ≠ 0) :
    0 < F.hXX * F.H z := by
  have hxx : F.hXX ≠ 0 := by
    intro he
    simp only [discH, he, mul_zero, zero_mul, sub_zero] at h
    exact h.not_ge (sq_nonneg _)
  rcases eq_or_ne z.2 0 with hy | hy
  · have hx : z.1 ≠ 0 := fun he => hz (Prod.ext he hy)
    rw [F.H_apply, hy]
    have he : 0 < (F.hXX * z.1)^2 := sq_pos_of_ne_zero (mul_ne_zero hxx hx)
    nlinarith only [he]
  · have he := mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hy)
    linarith only [F.complete_square z, he, sq_nonneg (2 * F.hXX * z.1 + F.hXY * z.2)]

theorem definite_of_disc_neg (h : F.discH < 0) :
    F.positiveDefinite ∨ F.negativeDefinite := by
  rcases le_or_gt 0 F.hXX with hp | hn
  · left
    intro z hz
    exact pos_of_mul_pos_right (F.sign_product h hz) hp
  · right
    intro z hz
    exact neg_of_mul_pos_right (F.sign_product h hz) hn.le

theorem indefinite_of_disc_pos (h : 0 < F.discH) : F.indefinite := by
  have hx : F.H (1,0) = F.hXX := by simp [H_apply]
  have hy : F.H (-F.hXY, 2*F.hXX) = -F.hXX * F.discH := by rw [F.H_apply, discH]; ring
  rcases lt_trichotomy F.hXX 0 with hn | hz | hp
  · exact ⟨⟨_, hy.symm ▸ mul_pos (neg_pos.mpr hn) h⟩, ⟨_, hx.symm ▸ hn⟩⟩
  · have hxy : F.hXY ≠ 0 := by intro he; simp [discH, hz, he] at h
    have he (c : ℝ) : F.H ((c - F.hYY) / F.hXY, 1) = c := by
      rw [F.H_apply, hz]
      simp [mul_div_cancel₀ _ hxy]
    exact ⟨⟨_, (he 1).symm ▸ zero_lt_one⟩, ⟨_, (he (-1)).symm ▸ neg_one_lt_zero⟩⟩
  · exact ⟨⟨_, hx.symm ▸ hp⟩, ⟨_, hy.symm ▸ mul_neg_of_neg_of_pos (neg_neg_of_pos hp) h⟩⟩

theorem signatures (h : F.discH ≠ 0) :
    F.positiveDefinite ∨ F.negativeDefinite ∨ F.indefinite := by
  rcases lt_or_gt_of_ne h with hn | hp
  · exact (F.definite_of_disc_neg hn).imp_right Or.inl
  · exact .inr (.inr (F.indefinite_of_disc_pos hp))

/-- A line varying only the two quadratic forms. -/
def toSquares (t : ℝ) : Field :=
  ⟨{ F.X with xx := (1-t)*F.X.xx + t, xy := (1-t)*F.X.xy, yy := (1-t)*F.X.yy },
   { F.Y with xx := (1-t)*F.Y.xx, xy := (1-t)*F.Y.xy, yy := (1-t)*F.Y.yy + t }⟩

@[simp] theorem toSquares_zero : F.toSquares 0 = F := by simp [toSquares]

/-- Both discriminants can be made nonzero simultaneously, arbitrarily close to F. -/
theorem generic_frequently :
    ∃ᶠ t in 𝓝 (0 : ℝ), (F.toSquares t).discT ≠ 0 ∧ (F.toSquares t).discH ≠ 0 := by
  let g := fun t => (F.toSquares t).discT * (F.toSquares t).discH
  have ha : AnalyticOnNhd ℝ g univ := by
    intro x _
    dsimp only [g, discT, discH, hXX, hXY, hYY, toSquares]
    fun_prop
  have hone : g 1 ≠ 0 := by norm_num [g, discT, discH, hXX, hXY, hYY, toSquares]
  have hn : ∃ᶠ t in 𝓝 (0 : ℝ), g t ≠ 0 := by
    by_contra hh
    have he : g =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by simpa using! not_frequently.mp hh
    exact hone (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) 1)
  exact hn.mono fun _ ht => mul_ne_zero_iff.mp ht

end FourCycles.Field
