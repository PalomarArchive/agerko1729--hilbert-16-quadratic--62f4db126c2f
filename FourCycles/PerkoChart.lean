module

public import FourCycles.PerkoFactor

@[expose] public section

/-!
# The single-direction chart (the auxiliary Perko bound)

For the homogeneous term `ℓ(z) Mz`, take `ℓ(z)` as ordinate and
`ℓ(Mz)` as abscissa. Cayley–Hamilton gives the new quadratic
coefficients `tr M` and `-det M`. A translation of both coordinates
then gives the exact chart velocity `y' = xy + g`.
-/

namespace FourCycles.Perko

noncomputable section

namespace Mat

def mul (P M : Mat) : Mat :=
  ⟨P.a*M.a + P.b*M.c, P.a*M.b + P.b*M.d, P.c*M.a + P.d*M.c, P.c*M.b + P.d*M.d⟩

def inv (M : Mat) : Mat := ⟨M.d/M.det, -M.b/M.det, -M.c/M.det, M.a/M.det⟩

theorem mul_apply (P M : Mat) (z : Plane) : (P.mul M).apply z = P.apply (M.apply z) := by
  apply Prod.ext <;> dsimp [apply, mul] <;> ring

theorem inv_apply (M : Mat) (h : M.det ≠ 0) (z : Plane) : M.inv.apply (M.apply z) = z := by
  apply Prod.ext <;> dsimp [apply, inv] <;> field_simp <;> unfold det <;> ring

theorem apply_inv (M : Mat) (h : M.det ≠ 0) (z : Plane) : M.apply (M.inv.apply z) = z := by
  apply Prod.ext <;> dsimp [apply, inv] <;> field_simp <;> unfold det <;> ring

def linear (M : Mat) : Plane →L[ℝ] Plane where
  toFun := M.apply
  map_add' := by intro x y; apply Prod.ext <;> dsimp [apply] <;> ring
  map_smul' := by intro t x; apply Prod.ext <;> dsimp [apply] <;> ring
  cont := by unfold apply; fun_prop

def affine (P : Mat) (h : P.det ≠ 0) (c : Plane) : Plane ≃ₜ Plane where
  toFun := fun z => P.apply z + c
  invFun := fun z => P.inv.apply (z - c)
  left_inv z := by simp only [add_sub_cancel_right, inv_apply P h]
  right_inv z := by simp only [apply_inv P h, sub_add_cancel]
  continuous_toFun := P.linear.continuous.add continuous_const
  continuous_invFun := P.inv.linear.continuous.comp (continuous_id.sub continuous_const)

theorem affine_deriv (P : Mat) (h : P.det ≠ 0) (c z : Plane) :
    HasFDerivAt (P.affine h c) P.linear z := P.linear.hasFDerivAt.add_const c

theorem affine_symm_diff (P : Mat) (h : P.det ≠ 0) (c : Plane) :
    Differentiable ℝ (P.affine h c).symm :=
  P.inv.linear.differentiable.comp (differentiable_id.sub_const c)

end Mat

def basis (e : Plane) (M : Mat) : Mat :=
  ⟨e.1*M.a + e.2*M.c, e.1*M.b + e.2*M.d, e.1, e.2⟩

/-- The linear form and its pullback are independent. -/
theorem basis_nz {e : Plane} {M : Mat} (he : e ≠ 0) (hd : M.disc < 0) :
    (basis e M).det ≠ 0 := by
  let F : Field := ⟨⟨0,0,0,M.a,M.b,0⟩, ⟨0,0,0,M.c,M.d,0⟩⟩
  let v : Plane := (e.2, -e.1)
  have hg : (0 : Plane) ∈ F.good := by
    refine ⟨by simp [F, Field.eval, Poly.eval], ?_⟩
    simpa [F, Field.trace, Field.det, Poly.dx, Poly.dy, Mat.trace, Mat.det, Mat.disc] using hd
  have hv : v ≠ 0 := by
    intro h
    apply he
    exact Prod.ext (neg_eq_zero.mp (congrArg Prod.snd h)) (congrArg Prod.fst h)
  have h := good_rotation hg hv
  have hr : F.rotation 0 v = (basis e M).det := by
    dsimp [F, v, Field.rotation, Poly.tangent, Poly.dx, Poly.dy, Mat.det, basis]
    ring
  rw [hr] at h
  exact right_ne_zero_of_mul h.ne'

theorem basis_quad {F : Field} {e : Plane} {M : Mat} (h : Factors F e M) (z : Plane) :
    let P := basis e M
    let u := P.apply z
    P.apply (F.quad.eval z) =
      (M.trace*u.1*u.2 - M.det*u.2^2, u.1*u.2) := by
  rw [h]
  apply Prod.ext <;> dsimp [basis, Mat.apply, form, Mat.trace, Mat.det] <;> ring

def lin (F : Field) : Mat := ⟨F.X.x, F.X.y, F.Y.x, F.Y.y⟩
def const (F : Field) : Plane := (F.X.c, F.Y.c)

theorem expansion (F : Field) (z : Plane) :
    F.eval z = F.quad.eval z + (lin F).apply z + const F := by
  apply Prod.ext <;> dsimp [Field.eval, Poly.eval, Field.quad, Poly.quad, Mat.apply, lin, const] <;> ring

/-- Coefficients of the chart (2.2), unrestricted before perturbation. -/
structure Chart where
  q : ℝ
  B : ℝ
  C : ℝ
  d : ℝ
  e : ℝ
  j : ℝ
  g : ℝ

def Chart.field (c : Chart) : Field :=
  ⟨⟨c.q, c.B, c.C, c.d, c.e, c.j⟩, ⟨0,1,0,0,0,c.g⟩⟩

def translate (M L : Mat) (c : Plane) : Chart :=
  ⟨0, M.trace, -M.det,
    L.a - M.trace*L.c, L.b - M.trace*L.d + 2*M.det*L.c,
    M.trace*L.c*L.d - M.det*L.c^2 - L.a*L.d - L.b*L.c + c.1, c.2 - L.c*L.d⟩

def offset (L : Mat) : Plane := (L.d, L.c)

theorem translated (M L : Mat) (c z : Plane) :
    (translate M L c).field.eval (z + offset L) =
      (M.trace*z.1*z.2 - M.det*z.2^2, z.1*z.2) + L.apply z + c := by
  apply Prod.ext <;>
    dsimp [Chart.field, Field.eval, Poly.eval, translate, Mat.apply, offset] <;> ring

def conjugated (F : Field) (P : Mat) : Mat := (P.mul (lin F)).mul P.inv

theorem chart_velocity {F : Field} {e : Plane} {M : Mat} (he : e ≠ 0)
    (hd : M.disc < 0) (hm : Factors F e M) (z : Plane) :
    let P := basis e M
    let L := conjugated F P
    (translate M L (P.apply (const F))).field.eval (P.apply z + offset L) =
      P.apply (F.eval z) := by
  dsimp only
  let P := basis e M
  have ha (x y : Plane) : P.apply (x + y) = P.apply x + P.apply y := P.linear.map_add x y
  have hz : (conjugated F P).apply (P.apply z) = P.apply ((lin F).apply z) := by
    rw [conjugated, Mat.mul_apply, Mat.mul_apply, Mat.inv_apply P (basis_nz he hd)]
  rw [translated, hz, expansion, ha, ha, basis_quad hm z]

end
end FourCycles.Perko
