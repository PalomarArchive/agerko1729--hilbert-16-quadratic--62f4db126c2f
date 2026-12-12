module

public import FourCycles.PoleKernel
public import FourCycles.PerkoChart
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section

/-!
# A solution with a pole (the auxiliary Perko bound)

Normalize the direction so that `Q(v) = v`. Write `A = ε exp(-s)`,
`r = A^n` and seek `z = (v + A w(s))/r` with remaining physical time
`r`. The linearized equation for the bounded correction has triangular
coefficient `(n-1)I - n DQ(v)`. Taking `n = 2` or `n = 3` avoids
resonance. We extend the forcing boundedly to negative log time, then
use the implicit function theorem on bounded continuous functions.
-/

namespace FourCycles.Perko.Pole

open Filter Set
open scoped Topology

noncomputable section

abbrev Curve := Line × Line

def atTime (u : Curve) (s : ℝ) : Plane := (u.1 s, u.2 s)

def jac (F : Field) (v : Plane) : Mat :=
  ⟨F.quad.X.dx v, F.quad.X.dy v, F.quad.Y.dx v, F.quad.Y.dy v⟩

theorem quadratic (F : Field) (v w : Plane) (r : ℝ) :
    F.quad.eval (v + r • w) =
      F.quad.eval v + r • (jac F v).apply w + r^2 • F.quad.eval w := by
  apply Prod.ext <;>
    dsimp [Field.eval, Field.quad, Poly.eval, Poly.quad, jac, Mat.apply, Poly.dx, Poly.dy] <;> ring

theorem euler (F : Field) (v : Plane) :
    (jac F v).apply v = (2 : ℝ) • F.quad.eval v := by
  apply Prod.ext <;>
    dsimp [Field.eval, Field.quad, Poly.eval, Poly.quad, jac, Mat.apply, Poly.dx, Poly.dy] <;> ring

/-- Data fixing the direction and a nonresonant power. -/
structure Data (F : Field) where
  B : Frame
  unit : F.quad.eval B.v = B.v
  n : ℕ
  power : n = 2 ∨ n = 3
  nz : (n : ℝ) - 1 - n * B.y ((jac F B.v).apply B.w) ≠ 0

theorem chooseData {F : Field} (B : Frame) (h : F.quad.eval B.v = B.v) : Nonempty (Data F) := by
  by_cases hn : (2 : ℝ) - 1 - 2 * B.y ((jac F B.v).apply B.w) = 0
  · exact ⟨⟨B, h, 3, Or.inr rfl, by norm_num; linarith⟩⟩
  · exact ⟨⟨B, h, 2, Or.inl rfl, hn⟩⟩

variable {F : Field} (D : Data F)

def k (D : Data F) : ℝ := D.n - 1 - D.n * D.B.y ((jac F D.B.v).apply D.B.w)
def a (D : Data F) : ℝ := -(D.n : ℝ) - 1
def b (D : Data F) : ℝ := D.n * D.B.x ((jac F D.B.v).apply D.B.w)

theorem anz : a D ≠ 0 := by
  unfold a
  have h : 0 ≤ (D.n : ℝ) := Nat.cast_nonneg _
  linarith

def fst (B : Frame) (g : Curve) : Line := B.w.2 • g.1 - B.w.1 • g.2
def snd (B : Frame) (g : Curve) : Line := B.v.1 • g.2 - B.v.2 • g.1

def remY (g : Curve) : Line := solve (k D) D.nz (snd D.B g)
def remX (g : Curve) : Line := solve (a D) (anz D) (fst D.B g + b D • remY D g)
def rem (g : Curve) : Curve :=
  (D.B.v.1 • remX D g + D.B.w.1 • remY D g, D.B.v.2 • remX D g + D.B.w.2 • remY D g)

theorem rem_smooth : ContDiff ℝ 1 (rem D) := by
  unfold rem remX remY fst snd
  fun_prop

theorem rem_eq (g : Curve) (s : ℝ) :
    atTime (rem D g) s = D.B.point (remX D g s) (remY D g s) := by
  simp [atTime, rem, Frame.point, mul_comm]

private theorem triangular (x y : ℝ) (g : Plane) :
    D.B.point (D.B.x g + b D*y - a D*x) (D.B.y g - k D*y) =
      g - ((D.n : ℝ) - 1) • D.B.point x y + (D.n : ℝ) • (jac F D.B.v).apply (D.B.point x y) := by
  let J := jac F D.B.v
  have hj : J.apply D.B.v = (2 : ℝ) • D.B.v := by rw [euler, D.unit]
  have hv : J.apply (D.B.point x y) = x • J.apply D.B.v + y • J.apply D.B.w := by
    apply Prod.ext <;> dsimp [Mat.apply, Frame.point] <;> ring
  rw [hv, hj, ← D.B.point_xy (J.apply D.B.w)]
  calc
    _ = D.B.point (D.B.x g) (D.B.y g) - ((D.n : ℝ) - 1) • D.B.point x y +
        (D.n : ℝ) • (x • (2 : ℝ) • D.B.v +
          y • D.B.point (D.B.x (J.apply D.B.w)) (D.B.y (J.apply D.B.w))) := by
      apply Prod.ext <;> dsimp [Frame.point, a, b, k, J] <;> ring
    _ = _ := by rw [D.B.point_xy g]

theorem rem_deriv (g : Curve) (s : ℝ) :
    let w := atTime (rem D g)
    HasDerivAt w (atTime g s - ((D.n : ℝ) - 1) • w s +
      (D.n : ℝ) • (jac F D.B.v).apply (w s)) s := by
  have hx : HasDerivAt (remX D g) (D.B.x (atTime g s) + b D * remY D g s - a D * remX D g s) s := by
    refine (solve_deriv (a D) (anz D) _ s).congr_deriv ?_
    simp [fst, atTime, Frame.x, wedge, remX, mul_comm]
  have hy : HasDerivAt (remY D g) (D.B.y (atTime g s) - k D * remY D g s) s :=
    solve_deriv (k D) D.nz _ s
  dsimp only
  rw [rem_eq, ← triangular]
  have he := ((hx.mul_const D.B.v.1).add (hy.mul_const D.B.w.1)).prodMk
    ((hx.mul_const D.B.v.2).add (hy.mul_const D.B.w.2))
  exact he.congr_of_eventuallyEq (Eventually.of_forall (rem_eq D g))

def decay : Line :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => Real.exp (-max s 0))
    (by fun_prop) 1 (by
      intro s
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (le_max_right _ _))

def amplitude (ε : ℝ) : Line := ε • decay

abbrev constLine (r : ℝ) : Line := BoundedContinuousFunction.const ℝ r

private def force (P : Poly) (A : Line) (w : Curve) : Line :=
  (D.n : ℝ) • (A * (P.xx • w.1^2 + P.xy • (w.1*w.2) + P.yy • w.2^2) +
    A^(D.n-1) * (P.x • (constLine D.B.v.1 + A*w.1) + P.y • (constLine D.B.v.2 + A*w.2)) +
    P.c • A^(2*D.n-1))

private def residual (p : ℝ × Curve) : Curve :=
  let A := amplitude p.1
  let w := rem D p.2
  p.2 - (force D F.X A w, force D F.Y A w)

private theorem residual_smooth : ContDiff ℝ 1 (residual D) := by
  have hw := rem_smooth D
  unfold residual amplitude force
  fun_prop

private theorem residual_zero (g : Curve) : residual D (0, g) = g := by
  rcases D.power with h | h <;> simp [residual, amplitude, force, h]

private theorem solve_residual :
    ∃ (ε : ℝ) (g : Curve), 0 < ε ∧ residual D (ε, g) = 0 := by
  have hf := (residual_smooth D).contDiffAt (x := (0, 0))
  have hin : HasFDerivAt (fun g : Curve => ((0 : ℝ), g)) (.inr ℝ ℝ Curve) 0 :=
    (hasFDerivAt_const (0 : ℝ) (0 : Curve)).prodMk (hasFDerivAt_id _)
  have hh := (hf.differentiableAt one_ne_zero).hasFDerivAt.comp _ hin
  have he : residual D ∘ (fun g => ((0 : ℝ), g)) = id := funext (residual_zero D)
  rw [he] at hh
  have hi : (fderiv ℝ (residual D) (0,0) ∘L .inr ℝ ℝ Curve).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ Curve, (hasFDerivAt_id _).unique hh⟩
  have h := hf.eventually_apply_implicitFunction one_ne_zero hi
  obtain ⟨ε, hp, hc⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, _, hp, hc.trans (residual_zero D 0)⟩

def rhs (r : ℝ) (w : Plane) : Plane :=
  (D.n : ℝ) • (r • F.quad.eval w + r^(D.n-1) • (lin F).apply (D.B.v + r • w) +
    r^(2*D.n-1) • const F)

theorem correction :
    ∃ (ε : ℝ) (w : Curve), 0 < ε ∧ ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (atTime w) (rhs D (ε*Real.exp (-s)) (atTime w s) -
        ((D.n : ℝ) - 1) • atTime w s + (D.n : ℝ) • (jac F D.B.v).apply (atTime w s)) s := by
  obtain ⟨ε, g, hp, hg⟩ := solve_residual D
  refine ⟨ε, rem D g, hp, fun s hs => ?_⟩
  have he : atTime g s = rhs D (ε*Real.exp (-s)) (atTime (rem D g) s) := by
    have ht := congrArg (fun u => atTime u s) (sub_eq_zero.mp hg)
    dsimp only at ht
    rw [ht]
    have ha : amplitude ε s = ε * Real.exp (-s) := by
      change ε * Real.exp (-max s 0) = _
      rw [max_eq_left hs]
    apply Prod.ext <;>
      simp [atTime, force, rhs, Field.quad, Field.eval, Poly.quad, Poly.eval, lin, Mat.apply,
        const, ha] <;> ring
  rw [← he]
  exact rem_deriv D g s

end
end FourCycles.Perko.Pole
