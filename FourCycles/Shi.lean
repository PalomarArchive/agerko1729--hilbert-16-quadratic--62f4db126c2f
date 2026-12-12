module

public import FourCycles.StarCycles
public import FourCycles.BarrierSong
public import FourCycles.Guards

@[expose] public section

/-!
# An explicit witness for the classical (3,1) lower bound

This rational perturbation is based on the example of Songling Shi.
Coordinates are (y,x). The second coordinate of the field is x′.
The second chart translates the equilibrium (1,0) to (0,0).
-/

namespace FourCycles.Shi
open Set Barriers Rotation
noncomputable section

def ν : ℝ := -(1/(10^28)^12)
def δ : ℝ := 1/10^56
def ε : ℝ := 1/10^168
def a : ℝ := 5-δ
def b : ℝ := 25-9*δ+8*ε

def X (x y : ℝ) : ℝ := y*(y-1)+(ν+a*y)*x-10*x^2
def Y (x y : ℝ) : ℝ := x*(1+x-b*y)-ν*y*(y-1)

def field : Field := ⟨⟨-ν,-b,1,ν,1,0⟩,⟨1,a,-10,-1,ν,0⟩⟩
def shifted : Field := ⟨⟨-ν,-b,1,-ν,1-b,0⟩,⟨1,a,-10,1,ν+a,0⟩⟩

theorem eval (z : Plane) : field.eval z = (Y z.2 z.1, X z.2 z.1) := by
  unfold field Field.eval Poly.eval Y X
  apply Prod.ext <;> dsimp only <;> ring

theorem eval_shifted (z : Plane) : shifted.eval z = (Y z.2 (1+z.1), X z.2 (1+z.1)) := by
  unfold shifted Field.eval Poly.eval Y X
  apply Prod.ext <;> dsimp only <;> ring

theorem shifted_zero : shifted.eval 0 = 0 := by simp [eval_shifted,X,Y]

def translate : Conjugacy shifted field where
  map := Homeomorph.addLeft (1,0)
  scale := 1
  nz := one_ne_zero
  df := (differentiable_const (1,0)).add differentiable_id
  db := (differentiable_const (-(1,0))).add differentiable_id
  velocity z := by
    have hd : HasFDerivAt (Homeomorph.addLeft ((1,0) : Plane))
        (ContinuousLinearMap.id ℝ Plane) z := (hasFDerivAt_id z).const_add (1,0)
    rw [hd.fderiv,one_smul,ContinuousLinearMap.id_apply,eval,eval_shifted]
    change (Y (0+z.2) (1+z.1),X (0+z.2) (1+z.1)) = _
    simp only [zero_add]

theorem exact_jet : song.field 1 = field := by
  norm_num [song,Data.field,field,a,b,ν,δ,ε]

theorem primary : 3 ≤ (field.nest 0).encard := by
  rw [← exact_jet]
  apply Data.lower_bound (h := 3) (s := -1) song_good (by norm_num)
  intro j hj
  interval_cases j
  · simpa [level] using song_oval1
  · simpa [level] using song_oval2
  · simpa [level] using song_oval3
  · simpa [level, show (-1:ℝ)^3 = -1 by norm_num] using song_oval4

def roof : ℝ := 100000000000
def slope : ℝ := 65229852213967/10^15
def wall : ℝ := 20000000

theorem coeff_bounds :
    -1/100 < ν ∧ ν ≤ 0 ∧ 4 < a ∧ a ≤ 5 ∧ 24 < b ∧ b ≤ 25 := by
  norm_num [ν,ε,δ,a,b]

/-- The angular numerator about (1,0). The steep lower side of the
polygon controls the cubic term for x large and positive. -/
theorem rotation {x y : ℝ} (hy : 3/100 ≤ y) (hw : slope*x ≤ y)
    (hx : x ≤ roof) (hne : (y-1,x) ≠ (0,0)) :
    0 < (y-1)*X x y - x*Y x y := by
  obtain ⟨hn,hn',ha,ha',hb,hb'⟩ := coeff_bounds
  have hy' : 0 < y := by linarith
  have hg : (y-1)*X x y - x*Y x y =
      (9+(b-10)*y-x)*x^2 + ((a+ν)*y+ν)*x*(y-1) + y*(y-1)^2 := by unfold X Y; ring
  rw [hg]
  by_cases hz : x = 0
  · subst x
    have he : y-1 ≠ 0 := by intro h; exact hne (by simp [h])
    simpa using mul_pos hy' (sq_pos_of_ne_zero he)
  have hz' := sq_pos_of_ne_zero hz
  by_cases hh : x ≤ 9+7*y
  · have hc : 0 ≤ (a+ν)*y+ν := by
      nlinarith only [hy,hn,mul_nonneg (show 0 ≤ a+ν-1 by linarith) hy'.le]
    have hd : (a+ν)*y+ν ≤ 5*y := by
      nlinarith only [hn', mul_nonneg (show 0 ≤ 5-a-ν by linarith) hy'.le]
    have he : 7*y < 9+(b-10)*y-x := by
      nlinarith only [hh,mul_pos (sub_pos.mpr hb) hy']
    have h1 := mul_lt_mul_of_pos_right he hz'
    rcases le_total 0 (x*(y-1)) with h|h
    · linarith only [h1,mul_nonneg hc h,mul_nonneg hy'.le hz'.le,
        mul_nonneg hy'.le (sq_nonneg (y-1))]
    · linarith only [h1,mul_le_mul_of_nonpos_right hd h,
        mul_nonneg hy'.le (sq_nonneg (2*(y-1)+5*x)),mul_nonneg hy'.le hz'.le]
  · have hyx : y ≤ x := by linarith
    have hxp : 0 < x := hy'.trans_le hyx
    have hs : 0 ≤ slope*x := mul_nonneg (by norm_num [slope]) hxp.le
    have h0 : -(1/roof) ≤ (b-10)*slope + (a+ν)*slope^2 + slope^3 - 1 := by
      norm_num [slope,roof,a,b,δ,ε,ν]
    have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hxp.le 3)
    have h2 := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (b-10)*x^2 by exact mul_nonneg (by linarith) hz'.le)
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hw 2)
      (show 0 ≤ (a+ν)*x by exact mul_nonneg (by linarith) hxp.le)
    have h4 := pow_le_pow_left₀ hs hw 3
    have h5 : x^3 / roof ≤ x^2 := (div_le_iff₀ (by norm_num [roof])).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hx hz'.le])
    have h6 := mul_le_mul_of_nonneg_right ha' (mul_pos hxp hy').le
    have h7 := mul_le_mul_of_nonneg_left hyx hxp.le
    have h8 := pow_le_pow_left₀ hy'.le hyx 2
    have h9 := mul_nonpos_of_nonpos_of_nonneg hn' hxp.le
    rw [div_eq_mul_inv] at h1 h5
    linarith only [h1,h2,h3,h4,h5,h6,h7,h8,h9,hy',hz']

end
end FourCycles.Shi
