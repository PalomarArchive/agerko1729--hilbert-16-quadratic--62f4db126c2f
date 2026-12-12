module

public import FourCycles.DoubleParams
public import FourCycles.ThreeDirections

@[expose] public section

/-! # Reduction to the normalized chart with two positive damping zeros (§6.2) -/

namespace FourCycles.Perko.Chart
noncomputable section

structure BothRoots (c : Chart) where
  r : ℝ
  s : ℝ
  hr : 0 < r
  hrs : r < s
  B_ne : c.B ≠ 0
  sum : c.d = -c.B*(r+s)
  prod : (1+2*c.q)*c.g = -c.B*r*s

variable {c : Chart}

/-- An upper mark puts a zero of the damping polynomial on the positive
half-line. Nonzero discriminant and constant coefficient remove degeneracies. -/
theorem classify_roots {a : Plane} (ha : a ∈ c.field.marks) (hy : 0 < a.2)
    (hB : c.B ≠ 0) (hp : (1+2*c.q)*c.g ≠ 0) (hd : c.d^2+4*c.B*(1+2*c.q)*c.g ≠ 0) :
    Nonempty c.Roots ∨ Nonempty c.BothRoots := by
  obtain ⟨r,hr,he⟩ := mark_root ha
  have h₁ := pos_of_mul_pos_left hr hy.le
  let s := -c.d/c.B - r
  have hs : c.d = -c.B*(r+s) := by dsimp [s]; field_simp; ring
  have hpr : (1+2*c.q)*c.g = -c.B*r*s := by linear_combination r*hs - he
  have hne : r ≠ s := by
    intro hn
    apply hd
    rw [hs]
    linear_combination 4*c.B*hpr + (r-s)*c.B^2*hn
  have hsn : s ≠ 0 := fun h => hp (by rw [hpr, h, mul_zero])
  rcases lt_or_gt_of_ne hsn with hn | hu
  · exact .inl ⟨⟨r,-s,h₁,neg_pos.mpr hn,hB,by linarith only [hs],by linarith only [hpr]⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact .inr ⟨⟨r,s,h₁,hlt,hB,hs,hpr⟩⟩
  · exact .inr ⟨⟨s,r,hu,hgt,hB,by linarith only [hs],by linarith only [hpr]⟩⟩

namespace BothRoots
variable (w : BothRoots c)

include w in
theorem P_ne : 1+2*c.q ≠ 0 := by
  have hs := (w.hr.trans w.hrs).ne'
  exact left_ne_zero_of_mul
    (w.prod.symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne') hs)

def params : DoubleParams :=
  ⟨c.q, c.C / c.B^2, w.s / w.r, c.e / (c.B^2*w.r), c.j / (c.B*w.r)^2⟩

def matrix : Mat := ⟨(-c.B*w.r)⁻¹, 0, 0, w.r⁻¹⟩

theorem det_nz : w.matrix.det ≠ 0 := by simp [matrix, Mat.det, w.B_ne, w.hr.ne']

theorem velocity (z : Plane) :
    w.params.field.eval (w.matrix.apply z) =
      (-c.B*w.r)⁻¹ • w.matrix.apply (c.field.eval z) := by
  have hn := w.B_ne
  have hs := w.hr.ne'
  have hq := w.P_ne
  have he : c.g = -c.B*w.r*w.s/(1+2*c.q) :=
    (eq_div_iff hq).mpr (by rw [mul_comm]; exact w.prod)
  apply Prod.ext <;> dsimp [params, matrix, Mat.apply, DoubleParams.field, DoubleParams.chart,
    field, Field.eval, Poly.eval] <;>
    simp only [w.sum, he, zero_mul, zero_add, add_zero] <;> field_simp
  ring

def change : Conjugacy c.field w.params.field where
  map := w.matrix.affine w.det_nz 0
  scale := (-c.B*w.r)⁻¹
  nz := inv_ne_zero (mul_ne_zero (neg_ne_zero.mpr w.B_ne) w.hr.ne')
  df z := (w.matrix.affine_deriv w.det_nz 0 z).differentiableAt
  db := w.matrix.affine_symm_diff w.det_nz 0
  velocity z := by
    rw [(w.matrix.affine_deriv w.det_nz 0 z).fderiv]
    change w.params.field.eval (w.matrix.apply z + 0) = _ • w.matrix.apply _
    rw [add_zero, w.velocity]

theorem ordinate (z : Plane) : (w.change.map z).2 = z.2 / w.r := by
  change (w.matrix.apply z + 0).2 = _
  simp [matrix, Mat.apply, div_eq_mul_inv, mul_comm]

theorem trace (z : Plane) :
    w.params.field.trace (w.change.map z) = c.field.trace z / (-c.B*w.r) := by
  change w.params.field.trace (w.matrix.apply z + 0) = _
  have hs := w.hr.ne'
  have hb := w.B_ne
  dsimp [params, matrix, Mat.apply, field, DoubleParams.field, DoubleParams.chart,
    Field.trace, Poly.dx, Poly.dy]
  rw [w.sum]
  field_simp
  ring

theorem L_score : w.params.L * ((1+2*c.q)^2*c.B^2) = c.score := by
  have hp := w.P_ne
  have hb := w.B_ne
  have ht : 1 + c.q*2 ≠ 0 := by rwa [mul_comm]
  dsimp [params, DoubleParams.L, score]
  field_simp

end BothRoots
end
end FourCycles.Perko.Chart
