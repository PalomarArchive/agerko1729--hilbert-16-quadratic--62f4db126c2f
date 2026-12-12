module

public import FourCycles.SourcePacked

@[expose] public section

/-! # Evaluation of the polynomial tests at real inputs -/

noncomputable section
namespace FourCycles.Saddle.SourceChecks
open FourCycles.Packing Poly
abbrev A := Poly 3

def Inputs.real (d : Inputs A) (x : Fin 3 → ℝ) : Inputs ℝ :=
  ⟨eval x d.Q,eval x d.B,eval x d.a,eval x d.b,eval x d.v,eval x d.w⟩
def Residues.real (e : Residues A) (x : Fin 3 → ℝ) : Residues ℝ :=
  ⟨eval x e.t,eval x e.c,eval x e.r⟩

variable {x : Fin 3 → ℝ} {d : Inputs A} {e : Residues A}

theorem real_packed (side : Side) :
    (packed side).real x = Inputs.make side (x 0) (x 1) (x 2) := by
  cases side <;> simp [packed,Inputs.make,Inputs.real]

@[simp] theorem eval_k : eval x (d.k) = (d.real x).k := by
  simp [Inputs.k,Inputs.real]

@[simp] theorem eval_s : eval x (d.s) = (d.real x).s := by
  simp [Inputs.s,Inputs.real]

@[simp] theorem eval_n : eval x (d.n) = (d.real x).n := by
  simp [Inputs.n,Inputs.real]

@[simp] theorem eval_L : eval x (d.L) = (d.real x).L := by
  simp [Inputs.L,Inputs.real]

@[simp] theorem eval_M : eval x (d.M) = (d.real x).M := by
  simp [Inputs.M,Inputs.real]

@[simp] theorem eval_D : eval x (d.D) = (d.real x).D := by
  simp [Inputs.D,Inputs.real]

@[simp] theorem eval_J : eval x (d.J e) = (d.real x).J (e.real x) := by
  simp [Inputs.J,Inputs.real,Residues.real]

@[simp] theorem eval_Jd : eval x (d.Jd e) = (d.real x).Jd (e.real x) := by
  simp [Inputs.Jd,Inputs.real,Residues.real]

@[simp] theorem eval_H : eval x (d.H e) = (d.real x).H (e.real x) := by
  simp [Inputs.H,Inputs.real,Residues.real]

@[simp] theorem eval_G : eval x (d.G) = (d.real x).G := by
  simp [Inputs.G,Inputs.real]

@[simp] theorem eval_f : eval x (d.f e) = (d.real x).f (e.real x) := by
  simp [Inputs.f,Inputs.real,Residues.real]

@[simp] theorem eval_E : eval x (d.E e) = (d.real x).E (e.real x) := by
  simp [Inputs.E,Inputs.real,Residues.real]

@[simp] theorem eval_P : eval x (d.P e) = (d.real x).P (e.real x) := by
  simp [Inputs.P,Inputs.real,Residues.real]

@[simp] theorem eval_leftA : eval x (d.leftA e) = (d.real x).leftA (e.real x) := by
  simp [Inputs.leftA,Inputs.real,Residues.real]

@[simp] theorem eval_leftB : eval x (d.leftB e) = (d.real x).leftB (e.real x) := by
  simp [Inputs.leftB,Inputs.real,Residues.real]

@[simp] theorem eval_rightA : eval x (d.rightA e) = (d.real x).rightA (e.real x) := by
  simp [Inputs.rightA,Inputs.real,Residues.real]

@[simp] theorem eval_rightB : eval x (d.rightB e) = (d.real x).rightB (e.real x) := by
  simp [Inputs.rightB,Inputs.real,Residues.real]

theorem real_params (side : Side) (r : Row) :
    (d.params side r).real x = (d.real x).params side r := by
  cases r <;> cases side <;> simp [Inputs.params,Residues.real,Inputs.real,Inputs.k]

variable {h i j : ℝ}
theorem nonneg (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) : ∀ k : Fin 3, 0 ≤ ![h,i,j] k := by
  intro k
  fin_cases k <;> assumption


theorem test_smallL (r : Row) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 < j) :
    let d := Inputs.make .smallL h i j
    let e := d.params .smallL r
    0 < d.J e ∧ d.H e < 0 ∧ 0 < d.leftA e := by
  have hx := nonneg hh hi hj.le
  have h0 := sound (smallL_J r) hx
  have h1 := sound (smallL_H r) hx
  have h2 := sound (smallL_leftA r) hx
  simp only [eval_sub,eval_neg,eval_pow,eval_one,eval_var,eval_J,eval_H,eval_leftA,
    real_params,real_packed,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  dsimp only
  exact ⟨by linarith only [h0],by linarith only [h1],by linarith only [h2,sq_pos_of_pos hj]⟩

theorem test_midL (r : Row) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 < j) :
    let d := Inputs.make .midL h i j
    let e := d.params .midL r
    0 < d.J e ∧ d.H e < 0 ∧ 0 < d.leftB e := by
  have hx := nonneg hh hi hj.le
  have h0 := sound (midL_J r) hx
  have h1 := sound (midL_H r) hx
  have h2 := sound (midL_leftB r) hx
  simp only [eval_sub,eval_neg,eval_pow,eval_one,eval_var,eval_J,eval_H,eval_leftB,
    real_params,real_packed,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  dsimp only
  exact ⟨by linarith only [h0],by linarith only [h1],by linarith only [h2,sq_pos_of_pos hj]⟩

theorem test_smallR (r : Row) (hh : 0 ≤ h) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    let d := Inputs.make .smallR h i j
    let e := d.params .smallR r
    0 < d.rightA e := by
  have hx := nonneg hh hi hj
  have h0 := sound (smallR_rightA r) hx
  simp only [eval_sub,eval_one,eval_rightA,
    real_params,real_packed,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0
  dsimp only
  linarith only [h0]

theorem test_midR (r : Row) (hh : 0 < h) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    let d := Inputs.make .midR h i j
    let e := d.params .midR r
    0 < d.rightB e := by
  have hx := nonneg hh.le hi hj
  have h0 := sound (midR_rightB r) hx
  simp only [eval_sub,eval_pow,eval_var,eval_rightB,
    real_params,real_packed,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h0
  dsimp only
  linarith only [h0,pow_pos hh 3]

end FourCycles.Saddle.SourceChecks
