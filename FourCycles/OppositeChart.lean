module

public import FourCycles.ScalarChart

@[expose] public section

/-! # Opposite damping roots (§§7, 10 and 11.6) -/

namespace FourCycles.Perko.Chart
noncomputable section

/-- r and −s are the two roots. The identities state Vieta's relations
without first dividing by the leading coefficient. -/
structure Roots (c : Chart) where
  r : ℝ
  s : ℝ
  hr : 0 < r
  hs : 0 < s
  B_ne : c.B ≠ 0
  sum : c.d = c.B * (s - r)
  prod : (1 + 2*c.q) * c.g = c.B * s * r

variable {c : Chart}

theorem opposite {a b : Plane} (ha : a ∈ c.field.marks) (hb : b ∈ c.field.marks) (hn : a ≠ b) :
    a.2 * b.2 < 0 := by
  simpa [field, Poly.dx] using
    good_opposite ((disk_marks c.field).subset_good ha) ((disk_marks c.field).subset_good hb) hn

theorem roots_of_strong {a b : Plane} (ha : a ∈ c.field.marks) (hb : b ∈ c.field.marks)
    (hn : a ≠ b) (ht : c.field.trace a ≠ 0) : Nonempty (Roots c) := by
  have hab := opposite ha hb hn
  obtain ⟨u, hu, eu⟩ := mark_root ha
  obtain ⟨v, hv, ev⟩ := mark_root hb
  have huv : u*v < 0 := neg_of_mul_pos_left
    (by rw [mul_mul_mul_comm]; exact mul_pos hu hv) hab.le
  obtain ⟨r,s,hr,hs,he,hf⟩ : ∃ r s : ℝ, 0 < r ∧ s < 0 ∧
      c.B*r^2 + c.d*r - (1+2*c.q)*c.g = 0 ∧ c.B*s^2 + c.d*s - (1+2*c.q)*c.g = 0 := by
    rcases mul_neg_iff.mp huv with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · exact ⟨u,v,hu',hv',eu,ev⟩
    · exact ⟨v,u,hv',hu',ev,eu⟩
  have hdiff : r - s ≠ 0 := by linarith
  have hsum : c.B*(r+s) + c.d = 0 :=
    (mul_eq_zero.mp (show (r-s)*(c.B*(r+s) + c.d) = 0 by
      linear_combination he - hf)).resolve_left hdiff
  have hprod : (1+2*c.q)*c.g = c.B*(-s)*r := by linear_combination r*hsum - he
  have hB : c.B ≠ 0 := by
    intro h
    have hzero := congrArg Prod.snd ((disk_marks c.field).subset_good ha).1
    have hh : a.1 * a.2 + c.g = 0 := by simpa [field, Field.eval, Poly.eval] using hzero
    have hscale : c.field.trace a * a.2 = 0 := by
      rw [h] at hsum hprod
      dsimp only [field, Field.trace, Poly.dx, Poly.dy]
      rw [h]
      linear_combination (1+2*c.q)*hh - hprod + a.2*hsum
    exact (mul_ne_zero ht (left_ne_zero_of_mul hab.ne)) hscale
  exact ⟨⟨r,-s,hr,neg_pos.mpr hs,hB,by linarith only [hsum],hprod⟩⟩

namespace Roots
variable (w : Roots c)

include w in
theorem P_ne : 1 + 2*c.q ≠ 0 :=
  left_ne_zero_of_mul (w.prod.symm ▸ mul_ne_zero (mul_ne_zero w.B_ne w.hs.ne') w.hr.ne')

def params : Params :=
  ⟨c.q, c.C / c.B^2, w.r / w.s, c.e / (c.B^2*w.s), c.j / (c.B*w.s)^2⟩

def matrix : Mat := ⟨(c.B*w.s)⁻¹, 0, 0, w.s⁻¹⟩

theorem det_nz : w.matrix.det ≠ 0 := by
  simp [matrix, Mat.det, w.B_ne, w.hs.ne']

theorem velocity (z : Plane) :
    w.params.field.eval (w.matrix.apply z) =
      (c.B*w.s)⁻¹ • w.matrix.apply (c.field.eval z) := by
  have hn := w.B_ne
  have hs := w.hs.ne'
  have hq := w.P_ne
  have he : c.g = c.B * w.s * w.r / (1+2*c.q) :=
    (eq_div_iff hq).mpr (by rw [mul_comm]; exact w.prod)
  rw [Params.field_eval]
  apply Prod.ext <;> dsimp [params, matrix, Mat.apply, field, Field.eval, Poly.eval] <;>
    simp only [w.sum, he, zero_mul, zero_add, add_zero] <;> field_simp
  ring

/-- The abscissa and time are both reversed for negative B. -/
def change : Conjugacy c.field w.params.field where
  map := w.matrix.affine w.det_nz 0
  scale := (c.B*w.s)⁻¹
  nz := inv_ne_zero (mul_ne_zero w.B_ne w.hs.ne')
  df z := (w.matrix.affine_deriv w.det_nz 0 z).differentiableAt
  db := w.matrix.affine_symm_diff w.det_nz 0
  velocity z := by
    rw [(w.matrix.affine_deriv w.det_nz 0 z).fderiv]
    change w.params.field.eval (w.matrix.apply z + 0) = _ • w.matrix.apply _
    rw [add_zero, w.velocity]

theorem ordinate (z : Plane) : (w.change.map z).2 = z.2 / w.s := by
  change (w.matrix.apply z + 0).2 = _
  simp [matrix, Mat.apply, div_eq_mul_inv, mul_comm]

theorem trace (z : Plane) :
    w.params.field.trace (w.change.map z) = c.field.trace z / (c.B*w.s) := by
  change w.params.field.trace (w.matrix.apply z + 0) = _
  have hs := w.hs.ne'
  have hb := w.B_ne
  dsimp [params, matrix, Mat.apply, field, Params.field, Field.trace, Poly.dx, Poly.dy]
  rw [w.sum]
  field_simp
  ring

theorem one_angle (h : c.field.discT < 0) : 1 + 4*w.params.k*w.params.C < 0 := by
  have ha := c.one_direction_angle h
  have hb := w.B_ne
  have he : (1+4*w.params.k*w.params.C)*c.B^2 = c.B^2 + 4*(1-c.q)*c.C := by
    dsimp [params, Params.k]; field_simp
  apply neg_of_mul_neg_left (b := c.B^2) _ (sq_nonneg _)
  rw [he]
  linarith only [ha]

end Roots
end
end FourCycles.Perko.Chart
