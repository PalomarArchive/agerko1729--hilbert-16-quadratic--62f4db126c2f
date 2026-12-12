module

public import FourCycles.MechanicalArcs
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# Curvature of a quadratic periodic trajectory (Lemma 2.1)

A tangent line at a flat point has normal velocity of one sign along
the entire line. An integrating factor makes the signed displacement
from the line monotone. Recurrence then confines the trajectory to
the line, which is impossible.
-/

namespace FourCycles

noncomputable section
open Set Filter
open scoped Topology

variable {F : Field}

def Field.curvature (F : Field) (z : Plane) := F.rotation z (F.eval z)

theorem Field.curvature_cont (F : Field) : Continuous F.curvature := by
  unfold curvature rotation eval Poly.eval Poly.tangent Poly.dx Poly.dy
  fun_prop

private theorem vertical_secant (B : Frame) (F : Field) (c : ℝ) :
    ∃ K : Plane → ℝ, Continuous K ∧ ∀ z,
      B.y (F.eval z) = B.y (F.eval (B.point (B.x z) c)) + K z * (B.y z - c) := by
  let k (p : Poly) (z : Plane) :=
    (p.tangent z B.w + p.tangent (B.point (B.x z) c) B.w) / 2
  have hk (p : Poly) (z : Plane) :
      p.eval z = p.eval (B.point (B.x z) c) + k p z * (B.y z - c) := by
    have he := p.secant z (B.point (B.x z) c)
    have hz : z - B.point (B.x z) c = (B.y z - c) • B.w := by
      conv_lhs => lhs; rw [← B.point_xy z]
      ext <;> dsimp [Frame.point] <;> ring
    rw [hz] at he
    dsimp [k, Poly.tangent] at he ⊢
    linear_combination -he / 2
  refine ⟨fun z => B.v.1 * k F.Y z - B.v.2 * k F.X z, ?_, fun z => ?_⟩
  · unfold k Poly.tangent Poly.dx Poly.dy Frame.point Frame.x wedge
    fun_prop
  change B.v.1 * F.Y.eval z - B.v.2 * F.X.eval z = _
  rw [hk F.Y z, hk F.X z]
  dsimp [Frame.y, wedge, Field.eval]
  ring

theorem Loop.curvature_ne (L : Loop F) (u : ℝ) : F.curvature (L.z u) ≠ 0 := by
  intro h
  obtain ⟨B,hB⟩ := Frame.exists_frame _ (L.regular u)
  let c := B.y (L.z u)
  obtain ⟨K,hK,eK⟩ := vertical_secant B F c
  have he : F.rotation (L.z u) B.v = 0 := hB ▸ h
  have hv : B.y (F.eval (L.z u)) = 0 := by rw [← hB]; unfold Frame.y wedge; ring
  let g := fun t => Real.exp (-(∫ s in u..t, K (L.z s)))
  let f := fun t => g t * (B.y (L.z t) - c)
  have hd (t : ℝ) : HasDerivAt f (g t * F.T B.v * (B.x (L.z t) - B.x (L.z u))^2) t := by
    have hg := ((hK.comp L.continuous).integral_hasStrictDerivAt u t).hasDerivAt.neg.exp
    have hy := (B.y_deriv L t).sub_const c
    refine (hg.mul hy).congr_deriv ?_
    rw [eK (L.z t), B.normal_eq F (B.y_point (B.x (L.z t)) c), he, hv, B.x_point]
    dsimp [g]
    ring
  have hf : Monotone f ∨ Antitone f := by
    rcases le_total 0 (F.T B.v) with hp | hn
    · left
      exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
        (fun t => by rw [(hd t).deriv]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hp) (sq_nonneg _))
    · right
      exact antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
        (fun t => by
          rw [(hd t).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hn) (sq_nonneg _))
  have hu : f u = 0 := by simp [f,c]
  have ht : f (u+L.T) = 0 := by simp [f,c,L.per u]
  apply B.nonconstant L c
  intro t
  obtain ⟨s,hs,he⟩ := L.per.exists_mem_Ioc L.pos t u
  rw [he]
  have hz : f s = 0 := by
    rcases hf with hm | hm <;> linarith only [hm hs.1.le,hm hs.2,hu,ht]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _))

theorem Poly.loop_deriv (p : Poly) (L : Loop F) (t : ℝ) :
    HasDerivAt (fun s => p.eval (L.z s)) (p.tangent (L.z t) (F.eval (L.z t))) t := by
  have hx : HasDerivAt (fun s => (L.z s).1) (F.eval (L.z t)).1 t := (L.ode t).fst
  have hy : HasDerivAt (fun s => (L.z s).2) (F.eval (L.z t)).2 t := (L.ode t).snd
  have hd := (((((((hx.pow 2).const_mul p.xx).add ((hx.const_mul p.xy).mul hy)).add
    ((hy.pow 2).const_mul p.yy)).add (hx.const_mul p.x)).add (hy.const_mul p.y)).add_const p.c)
  refine hd.congr_deriv ?_
  dsimp [tangent, dx, dy]
  ring

theorem Loop.slope_deriv (L : Loop F) (t : ℝ) (hn : F.Y.eval (L.z t) ≠ 0) :
    HasDerivAt (fun s => F.X.eval (L.z s) / F.Y.eval (L.z s))
      (-F.curvature (L.z t) / F.Y.eval (L.z t)^2) t := by
  refine ((F.X.loop_deriv L t).div (F.Y.loop_deriv L t) hn).congr_deriv ?_
  dsimp [Field.curvature, Field.rotation, Field.eval]
  ring

theorem Perko.Chart.curvature_pos {p : Perko.Chart} (L : Loop p.field)
    (hy : ∀ t, 0 < (L.z t).2) (t : ℝ) : 0 < p.field.curvature (L.z t) := by
  obtain ⟨s,hs⟩ := Frame.Loop_min L Prod.snd continuous_snd
  have hm : IsLocalMin (fun t => (L.z t).2) s := Eventually.of_forall hs
  have hv : (p.field.eval (L.z s)).2 = 0 := hm.hasDerivAt_eq_zero (L.ode s).snd
  have hx : (p.field.eval (L.z s)).1 ≠ 0 := fun he => L.regular s (Prod.ext he hv)
  have he : p.field.curvature (L.z s) = (p.field.eval (L.z s)).1^2 * (L.z s).2 := by
    unfold Field.curvature Field.rotation Poly.tangent
    rw [hv]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    dsimp [Perko.Chart.field, Poly.dx]
    ring
  have hp : 0 < p.field.curvature (L.z s) := he.symm ▸ mul_pos (sq_pos_of_ne_zero hx) (hy s)
  by_contra! hn
  obtain ⟨u,hu⟩ := intermediate_value_univ t s (p.field.curvature_cont.comp L.continuous) ⟨hn,hp.le⟩
  exact L.curvature_ne u hu

end
end FourCycles
