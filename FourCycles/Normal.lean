module

public import FourCycles.Orbits
public import FourCycles.Parameters

@[expose] public section

/-!
# The common field (16.3), (5.1)
All returns in this chart use forward time, even if the reduction reverses time.
-/

namespace FourCycles

noncomputable section
open Set

/-- The physical system (5.1). -/
def Params.field (p : Params) : Field :=
  ⟨⟨p.q, 1, p.C, 1 - p.A, p.e, p.j⟩, ⟨0, 1, 0, 0, 0, p.A / (1 + 2 * p.q)⟩⟩

theorem Params.field_eval (p : Params) (z : Plane) :
    p.field.eval z =
      (p.q * z.1^2 + (1 - p.A + z.2) * z.1 + p.C * z.2^2 + p.e * z.2 + p.j,
       z.1 * z.2 + p.A / (1 + 2 * p.q)) := by
  ext <;> simp [field, Field.eval, Poly.eval]
  ring

theorem Params.field_nullcline (p : Params) {y : ℝ} (hy : y ≠ 0) :
    p.field.eval (p.xNull y, y) = (p.R y, 0) := by
  rw [p.field_eval]
  refine Prod.ext rfl ?_
  dsimp only
  rw [p.xNull_eq, div_mul_cancel₀ _ hy]
  simp [t, div_eq_mul_inv]

theorem Params.field_H (p : Params) (z : Plane) :
    p.field.H z = 2 * (p.q * z.1^2 - p.C * z.2^2) := by
  simp only [Field.H, Field.det, Field.quad, Poly.quad, Poly.dx, Poly.dy, field]
  ring

theorem Params.field_T (p : Params) (z : Plane) :
    p.field.T z = z.2 * ((1 - p.q) * z.1^2 - z.1 * z.2 - p.C * z.2^2) := by
  simp only [Field.T, Field.quad, Poly.quad, Poly.eval, field]
  ring

/-- The linear trace on the upper nullcline is the damping coefficient. -/
theorem Params.trace_nullcline (p : Params) {y : ℝ} (hy : y ≠ 0) (hq : 1 + 2 * p.q ≠ 0) :
    p.field.trace (p.xNull y, y) = p.h y := by
  simp only [Field.trace, field, Poly.dx, Poly.dy, xNull, h]
  field_simp
  ring

theorem Params.focus_ordinate (p : Params) (h : p.admissible) {a : Plane}
    (hf : p.field.attractingFocus a) (hy : 0 < a.2) : a.2 < p.A := by
  have hq : 1 + 2 * p.q ≠ 0 := by linarith [h.2.1.1]
  have he := congrArg Prod.snd hf.1.1
  rw [p.field_eval] at he
  change a.1 * a.2 + p.A / (1 + 2 * p.q) = 0 at he
  have hx : a.1 = p.xNull a.2 := by
    rw [p.xNull_eq, eq_div_iff hy.ne']
    simp only [t, div_eq_mul_inv] at *
    linarith
  have ha : a = (p.xNull a.2, a.2) := Prod.ext hx rfl
  have htr := hf.2
  rw [ha, p.trace_nullcline hy.ne' hq] at htr
  by_contra! hge
  exact htr.not_ge (div_nonneg (mul_nonneg (sub_nonneg.mpr hge) (by linarith)) hy.le)

def Field.hyperbolicNest (F : Field) (a : Plane) : Set Orbit :=
  {Γ | Γ ∈ F.nest a ∧ F.hyperbolic Γ}

def Field.cyclesIn (F : Field) (a : Plane) (U : Set Plane) : Set Orbit :=
  {Γ | Γ ∈ F.hyperbolicNest a ∧ Γ ⊆ U}

/-- Hypothesis of Theorem 5.16. -/
def Params.four (p : Params) : Prop :=
  ∃ a, 0 < a.2 ∧ p.field.attractingFocus a ∧
    4 ≤ (p.field.cyclesIn a upperHalfPlane).encard

/-- A regular physical return at a contact about the upper strong sink. -/
def Params.contactAt (p : Params) (P : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ (a : Plane) (Γ : Orbit), 0 < a.2 ∧ p.field.attractingFocus a ∧ Γ ⊆ upperHalfPlane ∧
    Surrounds Γ a ∧ ReturnAt p.field Γ P r ∧ Contact P r

def Params.adverse (p : Params) : Prop :=
  ∃ P r, p.contactAt P r ∧ iteratedDeriv 3 P r ≤ 0

/-- Consequence of the selection theorem used in the upper bound. -/
def Selection : Prop :=
  ∀ p : Params, p.admissible → p.four → ∃ p' : Params,
    p'.q = p.q ∧ p'.C = p.C ∧ p'.admissible ∧ p'.adverse

/-- Theorem 16.1 as a proposition on physical return germs. -/
def SingleOrbitTest : Prop :=
  ∀ p : Params, p.admissible → p.nonexceptional →
    ∀ P r, p.contactAt P r → 0 < iteratedDeriv 3 P r

/-- No perturbation is made after selecting the orbit. -/
theorem exclude_normal_four (selectOrbit : Selection) (test : SingleOrbitTest)
    (p : Params) (ha : p.admissible) (hne : p.nonexceptional) : ¬ p.four := by
  intro hf
  obtain ⟨p', hq, hC, ha', P, r, hc, hbad⟩ := selectOrbit p ha hf
  have hne' : p'.nonexceptional := by
    simpa only [Params.nonexceptional, hq, hC] using hne
  exact hbad.not_gt (test p' ha' hne' P r hc)

end
end FourCycles
