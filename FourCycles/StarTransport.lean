module

public import FourCycles.StarFields
public import FourCycles.Transport

@[expose] public section

/-! # Physical interpretation of the auxiliary barrier fields -/

namespace FourCycles.Barriers

noncomputable section

def Data.field (A : Data) (s : ℝ) : Field :=
  let k := s / A.D
  ⟨⟨k*A.U₀, k*A.U₁, k*A.U₂, k*A.nu, k*A.k, 0⟩,
   ⟨k*A.V₀, k*A.V₁, k*A.V₂, -k*A.B, k*A.nu, 0⟩⟩

theorem Data.field_eval (A : Data) (s : ℝ) (z : Plane) :
    (A.field s).eval z =
      (s * (A.toJet.velU z.1 z.2 / A.D), s * (A.toJet.velW z.1 z.2 / A.D)) := by
  simp only [field, Field.eval, Poly.eval, Jet.velU, Jet.velW, Jet.U, Jet.V]
  apply Prod.ext <;> dsimp only <;> ring

namespace Mark
variable (M : Mark)

def homeo (hT : M.T ≠ 0) : Plane ≃ₜ Plane where
  toFun v := M.point v.1 v.2
  invFun z := (z.2 - M.m, (z.1 - M.x - M.d * (z.2 - M.m)) / M.T)
  left_inv z := by
    apply Prod.ext <;> dsimp [point]
    · ring
    · field_simp; ring
  right_inv z := by
    apply Prod.ext <;> dsimp [point]
    · field_simp; ring
    · ring
  continuous_toFun := by unfold point; fun_prop
  continuous_invFun := by fun_prop

theorem fderiv_homeo (hT : M.T ≠ 0) (z v : Plane) :
    fderiv ℝ (M.homeo hT) z v = (M.d * v.1 + M.T * v.2, v.1) := by
  have f := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have g := hasFDerivAt_snd (𝕜 := ℝ) (p := z)
  have hp := (((f.const_mul M.d).const_add M.x).add (g.const_mul M.T)).prodMk
    (f.const_add M.m)
  change fderiv ℝ (fun a : Plane => (M.x + M.d * a.1 + M.T * a.2, M.m + a.1)) z v = _
  exact congrArg (fun l : Plane →L[ℝ] Plane => l v) hp.fderiv

/-- The time rescaling undoes the orientation chosen for the trapping argument. -/
def conjugacy (A : Data) (h : M.Realizes A.toJet) (s : ℝ) (hs : s ≠ 0) :
    Conjugacy (A.field s) M.params.field where
  map := M.homeo (div_pos h.2.1 h.1).ne'
  scale := s⁻¹
  nz := inv_ne_zero hs
  df := by
    change Differentiable ℝ (fun z : Plane => M.point z.1 z.2)
    unfold point
    fun_prop
  db := by
    change Differentiable ℝ (fun z : Plane => (z.2 - M.m, (z.1-M.x-M.d*(z.2-M.m))/M.T))
    fun_prop
  velocity z := by
    erw [M.fderiv_homeo, Data.field_eval]
    change M.params.field.eval (M.point z.1 z.2) = _
    rw [M.velocities _ h]
    apply Prod.ext <;> dsimp <;> field_simp

@[simp] theorem conjugacy_apply (A : Data) (h : M.Realizes A.toJet) (s : ℝ) (hs : s ≠ 0)
    (z : Plane) : (M.conjugacy A h s hs).map z = M.point z.1 z.2 := rfl

end Mark
end
end FourCycles.Barriers
