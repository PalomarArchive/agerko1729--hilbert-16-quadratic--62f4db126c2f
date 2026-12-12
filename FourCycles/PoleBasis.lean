module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import FourCycles.Response

@[expose] public section

/-!
# Basis of the exterior slope deficit (§10)

D, T and N are functions of reciprocal displacement z = 1/(y−1).
The first and second jets are given explicitly for the sign tests.
-/

namespace FourCycles.PoleBasis
open Set
noncomputable section

def D (a b z : ℝ) := (1+z)^2*(a-b-z)
def D1 (a b z : ℝ) := (1+z)*(2*a-2*b-1-3*z)
def D2 (a b z : ℝ) := 2*(a-b-2-3*z)
def T (b z : ℝ) := (1+z)^2/(b-z)
def T1 (b z : ℝ) := (1+z)*(2*b-z+1)/(b-z)^2
def T2 (b z : ℝ) := 2*(1+b)^2/(b-z)^3
def w (a b z : ℝ) := (1+a)*(a-b)*(b-z)^2+(1+b)*z*((1+a+b)*z-a*b)
def w1 (a b z : ℝ) := -2*(1+a)*(a-b)*(b-z)+(1+b)*(2*(1+a+b)*z-a*b)
def w2 (a b : ℝ) := 2*((1+a)*(a-b)+(1+b)*(1+a+b))
def G (a b z : ℝ) := (1+z)^2*w a b z
def G1 (a b z : ℝ) := (1+z)*(2*w a b z+(1+z)*w1 a b z)
def G2 (a b z : ℝ) := 2*w a b z+4*(1+z)*w1 a b z+(1+z)^2*w2 a b
def F (a b z : ℝ) := (2*w a b z+(1+z)*w1 a b z)*(b-z)+3*(1+z)*w a b z
def Gs (a b z : ℝ) := (b-z)*G1 a b z+3*G a b z
def Gss (a b z : ℝ) := (b-z)^2*G2 a b z+6*(b-z)*G1 a b z+12*G a b z
def N (a b z : ℝ) := G a b z/(b-z)^3
def N1 (a b z : ℝ) := Gs a b z/(b-z)^4
def N2 (a b z : ℝ) := Gss a b z/(b-z)^5

def H (a b z : ℝ) := -1/(b-z)-(a+2+4*z)/(z*(1+z))
def L (h v u : ℝ) := u-h*v
def P (h s v u : ℝ) := 3*s*L h v u-5*v^2

variable (a b z : ℝ)

theorem Dd : HasDerivAt (D a b) (D1 a b z) z := by
  apply ((((hasDerivAt_id z).const_add 1).pow 2).mul
    ((hasDerivAt_id z).const_sub (a-b))).congr_deriv
  dsimp [D1]; ring

theorem Dd1 : HasDerivAt (D1 a b) (D2 a b z) z := by
  apply (((hasDerivAt_id z).const_add 1).mul
    (((hasDerivAt_id z).const_mul 3).const_sub (2*a-2*b-1))).congr_deriv
  dsimp [D2]; ring

theorem Td (hn : b-z ≠ 0) : HasDerivAt (T b) (T1 b z) z := by
  apply ((((hasDerivAt_id z).const_add 1).pow 2).div ((hasDerivAt_id z).const_sub b) hn).congr_deriv
  dsimp [T1]; ring

theorem Td1 (hn : b-z ≠ 0) : HasDerivAt (T1 b) (T2 b z) z := by
  have hd := hasDerivAt_id z
  apply (((hd.const_add 1).mul ((hd.const_sub (2*b)).add_const 1)).div
    ((hd.const_sub b).pow 2) (pow_ne_zero 2 hn)).congr_deriv
  dsimp [T2]; field_simp; ring

theorem wd : HasDerivAt (w a b) (w1 a b z) z := by
  have hd := hasDerivAt_id z
  apply ((((hd.const_sub b).pow 2).const_mul ((1+a)*(a-b))).add
    ((hd.const_mul (1+b)).mul ((hd.const_mul (1+a+b)).sub_const (a*b)))).congr_deriv
  dsimp [w1]; ring

theorem wd1 : HasDerivAt (w1 a b) (w2 a b) z := by
  have hd := hasDerivAt_id z
  apply (((hd.const_sub b).const_mul (-2*(1+a)*(a-b))).add
    (((hd.const_mul (2*(1+a+b))).sub_const (a*b)).const_mul (1+b))).congr_deriv
  dsimp [w2]; ring

theorem Gd : HasDerivAt (G a b) (G1 a b z) z := by
  apply ((((hasDerivAt_id z).const_add 1).pow 2).mul (wd a b z)).congr_deriv
  dsimp [G1]; ring

theorem Gd1 : HasDerivAt (G1 a b) (G2 a b z) z := by
  have hd := (hasDerivAt_id z).const_add 1
  apply (hd.mul (((wd a b z).const_mul 2).add (hd.mul (wd1 a b z)))).congr_deriv
  dsimp [G2]; ring

theorem Gs_eq : Gs a b z = (1+z)*F a b z := by unfold Gs F G1 G; ring

theorem Nd (hn : b-z ≠ 0) : HasDerivAt (N a b) (N1 a b z) z := by
  apply ((Gd a b z).div (((hasDerivAt_id z).const_sub b).pow 3) (pow_ne_zero 3 hn)).congr_deriv
  dsimp [N1,Gs]; field_simp; ring

theorem Nd1 (hn : b-z ≠ 0) : HasDerivAt (N1 a b) (N2 a b z) z := by
  have hd := (hasDerivAt_id z).const_sub b
  have hg := (hd.mul (Gd1 a b z)).add ((Gd a b z).const_mul 3)
  apply (hg.div (hd.pow 4) (pow_ne_zero 4 hn)).congr_deriv
  dsimp [N2,Gss]; field_simp; ring

def numerator (a b z : ℝ) :=
  (9*b*G a b z-(1+a)*(a-b)*(b-z)^3)*
    (z*(Gss a b z+Gs a b z)+(b-z)*(a+2+4*z)*F a b z)-15*b*z*(Gs a b z)^2

theorem Ndefect (hb : 0 < b) (hz : 0 < z) (hn : b-z ≠ 0) :
    P (H a b z) (N a b z-N a b 0/9) (N1 a b z) (N2 a b z) =
      numerator a b z/(3*b*z*(b-z)^8) := by
  have hi : N a b 0 = (1+a)*(a-b)/b := by simp only [N,G,w,sub_zero]; field_simp; ring
  rw [hi]
  unfold numerator P L H N N1 N2
  rw [Gs_eq]
  field_simp; ring

end
end FourCycles.PoleBasis
