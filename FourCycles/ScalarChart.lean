module

public import FourCycles.Horizontal
public import FourCycles.Mechanical

@[expose] public section

/-! # Construction of the scalar chart (2.2) -/

namespace FourCycles
open Perko
noncomputable section

namespace Horizontal

variable (F : Field)

def matrix : Mat := ⟨F.Y.xy, F.Y.yy, 0, 1⟩
def linear : Mat :=
  let c := F.Y.x / F.Y.xy
  let a := F.X.x + F.Y.yy * c
  ⟨a, F.Y.xy * F.X.y + F.Y.yy * F.Y.y - F.Y.yy * a, c, F.Y.y - F.Y.yy * c⟩

def q := F.X.xx / F.Y.xy
def B := F.X.xy + (1 - 2*q F)*F.Y.yy
def C := F.Y.xy*F.X.yy - F.X.xy*F.Y.yy + q F * F.Y.yy^2

def normalized : Chart :=
  let L := linear F
  let z := (matrix F).apply (Perko.const F)
  ⟨q F, B F, C F, L.a - 2*q F*L.d - B F*L.c, L.b - B F*L.d - 2*C F*L.c,
    q F*L.d^2 + B F*L.d*L.c + C F*L.c^2 - L.a*L.d - L.b*L.c + z.1, z.2 - L.c*L.d⟩

private theorem translate (z : Plane) :
    (normalized F).field.eval (z + offset (linear F)) =
      (q F * z.1^2 + B F * z.1*z.2 + C F * z.2^2, z.1*z.2) +
        (linear F).apply z + (matrix F).apply (Perko.const F) := by
  apply Prod.ext <;>
    dsimp [normalized, Chart.field, Field.eval, Poly.eval, offset, Mat.apply] <;> ring

theorem scalar_velocity (hx : F.Y.xx = 0) (hm : F.Y.xy ≠ 0) (z : Plane) :
    (normalized F).field.eval ((matrix F).apply z + offset (linear F)) =
      (matrix F).apply (F.eval z) := by
  rw [translate]
  apply Prod.ext <;>
    dsimp [linear, matrix, q, B, C, Perko.const, Mat.apply, Field.eval, Poly.eval] <;>
    rw [hx] <;> field_simp <;> ring

theorem scalar_trace (hm : F.Y.xy ≠ 0) (z : Plane) :
    (normalized F).field.trace ((matrix F).apply z + offset (linear F)) = F.trace z := by
  dsimp [normalized, Chart.field, Field.trace, Poly.dx, Poly.dy, offset, matrix, linear,
    Mat.apply, q, B]
  field_simp
  ring

end Horizontal

namespace Perko.Chart

theorem H_apply (c : Chart) (z : Plane) :
    c.field.H z = 2*(c.q*z.1^2-c.C*z.2^2) := by
  simp only [Field.H_apply, Field.hXX, Field.hXY, Field.hYY, field]
  ring

theorem angular (c : Chart) :
    c.field.discT = (1-c.q)^2 * (c.B^2 - 4*(c.q-1)*c.C) := by
  unfold Field.discT field
  ring

theorem indefinite_coefficients (c : Chart) (h : c.field.indefinite) :
    0 < c.q * c.C := by
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  rw [H_apply] at hx hy
  have l : 0 < c.q ∨ c.C < 0 := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh.1 (sq_nonneg x.1),
      mul_nonneg hh.2 (sq_nonneg x.2)]
  have r : c.q < 0 ∨ 0 < c.C := by
    by_contra! hh
    linarith [mul_nonneg hh.1 (sq_nonneg y.1),
      mul_nonpos_of_nonpos_of_nonneg hh.2 (sq_nonneg y.2)]
  rcases l with hl | hl <;> rcases r with hr | hr
  · linarith
  · exact mul_pos hl hr
  · exact mul_pos_of_neg_of_neg hr hl
  · linarith

theorem positive_coefficients (c : Chart) (h : c.field.positiveDefinite) :
    0 < c.q ∧ c.C < 0 := by
  have hx := h (1,0) (by simp)
  have hy := h (0,1) (by simp)
  rw [H_apply] at hx hy
  constructor <;> nlinarith

theorem one_direction_angle (c : Chart) (h : c.field.discT < 0) :
    c.B^2 < 4*(c.q-1)*c.C := by
  rw [angular] at h
  exact sub_neg.mp (neg_of_mul_neg_right h (sq_nonneg _))

theorem one_indefinite (c : Chart) (h : c.field.discT < 0) (hi : c.field.indefinite) :
    c.q < 0 ∨ 1 < c.q := by
  have he := c.one_direction_angle h
  rcases mul_pos_iff.mp (c.indefinite_coefficients hi) with ⟨_,hC⟩ | ⟨hq,_⟩
  · right
    by_contra! hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hC.le, sq_nonneg c.B]
  · exact .inl hq

end Perko.Chart

namespace Horizontal
variable (F : Field)

theorem scalar_H (hx : F.Y.xx = 0) (hm : F.Y.xy ≠ 0) (z : Plane) :
    (normalized F).field.H ((matrix F).apply z) = F.H z := by
  rw [Chart.H_apply, Field.H_apply]
  dsimp only [normalized, q, C, Mat.apply, matrix, Field.hXX, Field.hXY, Field.hYY]
  rw [hx]
  field_simp
  ring

theorem scalar_disc (hx : F.Y.xx = 0) (hm : F.Y.xy ≠ 0) :
    F.discT = F.Y.xy^2 * (normalized F).field.discT := by
  rw [Chart.angular]
  dsimp only [normalized, Field.discT, q, B, C]
  rw [hx]
  field_simp
  ring

def scalarChange (hx : F.Y.xx = 0) (hm : F.Y.xy ≠ 0) :
    ChartChange F (normalized F).field :=
  ChartChange.ofMat (matrix F) (by simpa [matrix, Mat.det] using hm) (offset (linear F))
    (scalar_velocity F hx hm) (scalar_trace F hm) (scalar_H F hx hm)
    ⟨_, sq_pos_of_ne_zero hm, scalar_disc F hx hm⟩

/-- For two occupied nests the construction works at *every* real direction. -/
theorem scalar_of_pair {a b v : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hab : a ≠ b) (hv : v ≠ 0) (ht : F.T v = 0) :
    ∃ c : Chart, ∃ e : ChartChange F c.field, (e.lin v).2 = 0 := by
  obtain ⟨G, m, hv', hx⟩ := of_direction F hv ht
  have hm := mixed_ne hx (m.toConjugacy.mark ha) (m.toConjugacy.mark hb) (m.map.injective.ne hab)
  refine ⟨normalized G, m.trans (scalarChange G hx hm), ?_⟩
  change 0 * (m.lin v).1 + 1 * (m.lin v).2 = 0
  simp [hv']

theorem scalar_exists {a b : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hab : a ≠ b) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) := by
  obtain ⟨M, h⟩ := radial_frame F
  obtain ⟨c, e, _⟩ := scalar_of_pair F ha hb hab M.nonzero h
  exact ⟨c, ⟨e⟩⟩

end Horizontal
end
end FourCycles
