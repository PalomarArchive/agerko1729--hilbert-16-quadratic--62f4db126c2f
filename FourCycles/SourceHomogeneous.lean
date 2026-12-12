module

public import FourCycles.SourceEvaluate

@[expose] public section

/-! # Homogeneous forms of the two-potential tests -/

noncomputable section
namespace FourCycles.Saddle.SourceChecks

def inputs (q a y : ℝ) : Inputs ℝ := ⟨q,1,a,1,y,1⟩

structure Spec (d : Inputs ℝ) (q a y : ℝ) : Prop where
  posB : 0 < d.B
  posb : 0 < d.b
  posw : 0 < d.w
  eqQ : d.Q = d.B*q
  eqa : d.a = d.b*a
  eqv : d.v = d.w*y

structure Scale (e f : Residues ℝ) (z : ℝ) : Prop where
  pos : 0 < z
  t : e.t = z*f.t
  c : e.c = z*f.c
  r : e.r = z*f.r

namespace Spec
variable {d : Inputs ℝ} {q a y : ℝ} (h : Spec d q a y)
variable {e f : Residues ℝ} {z : ℝ}
include h

theorem scale (side : Side) (r : Row) :
    ∃ z, Scale (d.params side r) ((inputs q a y).params side r) z := by
  rcases r with _|_|_
  · exact ⟨1,one_pos,(one_mul _).symm,(one_mul _).symm,(one_mul _).symm⟩
  · by_cases hs : side = .smallR
    · simp only [Inputs.params,ite_eq_left hs]
      exact ⟨1,one_pos,(one_mul _).symm,(one_mul _).symm,(one_mul _).symm⟩
    simp only [Inputs.params,ite_eq_right hs]
    refine ⟨d.B*d.b^2,mul_pos h.posB (sq_pos_of_pos h.posb),?_,?_,?_⟩
    all_goals simp only [Inputs.k,inputs,h.eqQ,h.eqa];ring
  exact ⟨1,one_pos,(one_mul _).symm,(one_mul _).symm,(one_mul _).symm⟩

theorem form_k :
    d.k = d.B*(inputs q a y).k := by
  unfold Inputs.k
  simp only [h.eqQ,inputs]
  ring

theorem form_s :
    d.s = d.B*(inputs q a y).s := by
  unfold Inputs.s
  simp only [h.eqQ,inputs]
  ring

theorem form_n :
    d.n = d.B*(inputs q a y).n := by
  unfold Inputs.n
  simp only [h.eqQ,inputs]
  ring

theorem form_L :
    d.L = d.w*(inputs q a y).L := by
  unfold Inputs.L
  simp only [h.eqv,inputs]
  ring

theorem form_M :
    d.M = d.b*d.w*(inputs q a y).M := by
  unfold Inputs.M
  simp only [h.eqa,h.eqv,inputs]
  ring

theorem form_D :
    d.D = d.b*d.w^2*(inputs q a y).D := by
  unfold Inputs.D
  rw [h.form_L,h.form_M]
  simp only [inputs]
  ring

theorem form_J (g : Scale e f z) :
    d.J e = z*d.B*d.b^2*d.w^4*(inputs q a y).J f := by
  unfold Inputs.J
  rw [h.form_k,h.form_L,h.form_M,h.form_D]
  simp only [g.t,g.c,g.r,h.eqQ,h.eqa,h.eqv,inputs]
  ring

theorem form_Jd (g : Scale e f z) :
    d.Jd e = z*d.B*d.b^3*d.w^6*(inputs q a y).Jd f := by
  unfold Inputs.Jd
  rw [h.form_L,h.form_M]
  simp only [g.t,g.r,h.eqQ,h.eqa,inputs]
  ring

theorem form_H (g : Scale e f z) :
    d.H e = z*d.B*d.b^3*d.w^7*(inputs q a y).H f := by
  unfold Inputs.H
  rw [h.form_J g,h.form_Jd g]
  simp only [h.eqa,h.eqv,inputs]
  ring

theorem form_G :
    d.G = d.B^2*d.b*d.w^2*(inputs q a y).G := by
  unfold Inputs.G
  rw [h.form_k,h.form_n]
  simp only [h.eqQ,h.eqa,h.eqv,inputs]
  ring

theorem form_f (g : Scale e f z) :
    d.f e = z*d.b*d.w^2*(inputs q a y).f f := by
  unfold Inputs.f
  rw [h.form_L,h.form_M,h.form_D]
  simp only [g.t,g.c,g.r,inputs]
  ring

theorem form_E (g : Scale e f z) :
    d.E e = z*d.B^2*d.b*d.w^2*(inputs q a y).E f := by
  unfold Inputs.E
  rw [h.form_k,h.form_s]
  simp only [g.t,g.c,g.r,h.eqQ,h.eqa,h.eqv,inputs]
  ring

theorem form_P (g : Scale e f z) :
    d.P e = z*d.B^2*d.b^2*d.w^4*(inputs q a y).P f := by
  unfold Inputs.P
  rw [h.form_D,h.form_G,h.form_f g,h.form_E g]
  simp only [inputs]
  ring

theorem form_leftA (g : Scale e f z) :
    d.leftA e = z^3*d.B^3*d.b^7*d.w^14*(inputs q a y).leftA f := by
  unfold Inputs.leftA
  rw [h.form_s,h.form_D,h.form_J g,h.form_H g]
  simp only [g.t,g.c,g.r,h.eqa,inputs]
  ring

theorem form_leftB (g : Scale e f z) :
    d.leftB e = z^3*d.B^4*d.b^8*d.w^18*(inputs q a y).leftB f := by
  unfold Inputs.leftB
  rw [h.form_D,h.form_J g,h.form_H g,h.form_P g]
  simp only [inputs]
  ring

theorem form_rightA (g : Scale e f z) :
    d.rightA e = z*d.B^2*d.b^4*d.w^9*(inputs q a y).rightA f := by
  unfold Inputs.rightA
  rw [h.form_s,h.form_D,h.form_J g,h.form_H g]
  simp only [g.t,g.r,h.eqQ,h.eqa,h.eqv,inputs]
  ring

theorem form_rightB (g : Scale e f z) :
    d.rightB e = z*d.B^8*d.b^7*d.w^15*(inputs q a y).rightB f := by
  unfold Inputs.rightB
  rw [h.form_n,h.form_D,h.form_J g,h.form_H g,h.form_G,h.form_P g]
  simp only [g.c,h.eqQ,h.eqv,inputs]
  ring

end Spec
end FourCycles.Saddle.SourceChecks
