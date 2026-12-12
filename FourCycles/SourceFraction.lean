module

public import FourCycles.SourceDomains

@[expose] public section

/-! # Rational forms of the source inequalities (§11.3) -/

noncomputable section
open Set
namespace FourCycles.Saddle.SourceChecks

variable (q a y : ℝ)
def delta := (1+y)*(y-a)
def T (e : Residues ℝ) := -y^2*(inputs q a y).J e/(delta a y)^3
def X (e : Residues ℝ) := y^3*(inputs q a y).H e/(delta a y)^5
def P (e : Residues ℝ) := (inputs q a y).P e/(4*delta a y)
def P₀ (e : Residues ℝ) := (1-2*q)*(a*(e.t-e.c)+e.r)/2
def rho := (inputs q a y).G/(q*(1+q)*y)
def P₁ (e : Residues ℝ) := P q a y e + 3*q*e.c*(rho q a y)^2/4
def Z (e : Residues ℝ) := (delta a y)^3*X q a y e/y^4
def L (e : Residues ℝ) := (delta a y)^2*T q a y e/y^3
def K (e : Residues ℝ) := q*(e.t-e.r)+(1-2*q)*(a*e.t+e.r)/(2*y)
def extra := (6*q*(1-a)+(1+2*q))*(12*y+17)/(24*q*y^2)

theorem D_eq : (inputs q a y).D = delta a y := by simp [Inputs.D,Inputs.L,Inputs.M,delta,inputs]

variable {q a y} {e : Residues ℝ}

theorem del_left (hy : y ∈ Ioo 0 a) : delta a y < 0 :=
  mul_neg_of_pos_of_neg (by linarith [hy.1]) (sub_neg.mpr hy.2)
theorem del_right (hy : 0 < y) (ha : a < y) : 0 < delta a y :=
  mul_pos (by linarith) (sub_pos.mpr ha)

theorem signs (hy : y ∈ Ioo 0 a) (he : 0 < (inputs q a y).J e) (hh : (inputs q a y).H e < 0) :
    0 < T q a y e ∧ 0 < X q a y e := by
  have ht := del_left hy
  exact ⟨div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hy.1)) he)
    (Odd.pow_neg (⟨1,rfl⟩ : Odd 3) ht),
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (pow_pos hy.1 _) hh) (Odd.pow_neg (⟨2,rfl⟩ : Odd 5) ht)⟩

theorem left_test (hy : y ∈ Ioo 0 a) (hp : 0 < (inputs q a y).leftA e) :
    T q a y e ^ 3 < P₀ q a e * X q a y e ^ 2 := by
  have hn := (del_left hy).ne
  have he : P₀ q a e*X q a y e^2-T q a y e^3 =
      (inputs q a y).leftA e*y^6/(2*(delta a y)^10) := by
    unfold P₀ X T Inputs.leftA
    rw [D_eq]
    simp only [Inputs.s,inputs]
    field_simp
    ring
  rw [←sub_pos,he]
  have := hy.1
  positivity

theorem mid_test (hy : y ∈ Ioo 0 a) (hp : 0 < (inputs q a y).leftB e) :
    T q a y e^3 < P q a y e*X q a y e^2 := by
  have hh := del_left hy
  have hn := hh.ne
  have he : P q a y e*X q a y e^2-T q a y e^3 =
      -(inputs q a y).leftB e*y^6/(4*(delta a y)^11) := by
    unfold P X T Inputs.leftB
    rw [D_eq]
    simp only [inputs]
    field_simp
    ring
  rw [←sub_pos,he]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (pow_pos hy.1 _))
    (mul_neg_of_pos_of_neg (by norm_num) (Odd.pow_neg (⟨5,rfl⟩ : Odd 11) hh))

theorem small_upper (hq : 0 < q) (hy : 0 < y) (ha : a < y) (hp : 0 < (inputs q a y).rightA e) :
    K q a y e+(2+extra q a y)*Z q a y e < 3*L q a y e := by
  have hd := del_right hy ha
  have he : 3*L q a y e-(K q a y e+(2+extra q a y)*Z q a y e) =
      (inputs q a y).rightA e/(24*q*y^3*(delta a y)^2) := by
    unfold L K extra Z T X Inputs.rightA
    rw [D_eq]
    simp only [Inputs.s,inputs]
    field_simp
    ring
  rw [←sub_pos,he]
  positivity

theorem mid_upper (hq : 0 < q) (hy : 0 < y) (ha : a < y) (hp : 0 < (inputs q a y).rightB e) :
    P₁ q a y e < 3*rho q a y^2*T q a y e-2*rho q a y^3*X q a y e := by
  have hd := del_right hy ha
  have he : 3*rho q a y^2*T q a y e-2*rho q a y^3*X q a y e-P₁ q a y e =
      (inputs q a y).rightB e/(4*q^3*(1+q)^3*y^2*(delta a y)^5) := by
    unfold P₁ P rho T X Inputs.rightB
    rw [D_eq]
    simp only [Inputs.n,inputs]
    field_simp
    ring
  rw [←sub_pos,he]
  positivity

end FourCycles.Saddle.SourceChecks
