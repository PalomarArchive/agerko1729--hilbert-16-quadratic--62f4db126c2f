module

public import FourCycles.Projection
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Divergence and the polynomial first integral (Lemma 2.3)

The divergence is affine and a periodic orbit lies on no line.
When the divergence vanishes, the cubic first integral changes along
a path by the determinant of path velocity and field velocity.
-/

namespace FourCycles

open Set Filter
open scoped Topology

variable {F : Field}

theorem divergence_all {Γ : Orbit} (hp : F.PeriodicOrbit Γ) (hz : ∀ x ∈ Γ, F.trace x = 0) :
    ∀ x, F.trace x = 0 := by
  obtain ⟨z, he, hm, ⟨T, hT, ht⟩, rfl⟩ := hp
  let L : Loop F := ⟨z, he, hm, T, hT, ht⟩
  let v := (F.X.xy + 2*F.Y.yy, -(2*F.X.xx + F.Y.xy))
  have hd (p : Plane) : F.trace p = wedge v p + F.trace 0 := by
    dsimp [Field.trace, Poly.dx, Poly.dy, v, wedge]
    ring
  have hv : v = 0 := by
    by_contra hn
    obtain ⟨B, hB⟩ := Frame.exists_frame v hn
    apply B.nonconstant L (-F.trace 0)
    intro s
    have h : F.trace (L.z s) = 0 := hz _ (mem_range_self s)
    rw [hd] at h
    rw [Frame.y, hB]
    exact eq_neg_of_add_eq_zero_left h
  intro p
  have h : F.trace (z 0) = 0 := hz _ (mem_range_self 0)
  rw [hd, hv] at h ⊢
  simpa [wedge] using h

/-- The convention is `Hₓ = Y` and `Hᵧ = -X`. -/
noncomputable def Field.Hamiltonian (F : Field) (z : Plane) : ℝ :=
  F.Y.xx/3*z.1^3 + F.Y.xy/2*z.1^2*z.2 + F.Y.yy*z.1*z.2^2 +
    F.Y.x/2*z.1^2 + F.Y.y*z.1*z.2 + F.Y.c*z.1 -
    F.X.yy/3*z.2^3 - F.X.y/2*z.2^2 - F.X.c*z.2

theorem hamiltonian_path (h : ∀ p, F.trace p = 0) {z : ℝ → Plane} {v : Plane} {t : ℝ}
    (hd : HasDerivAt z v t) :
    HasDerivAt (F.Hamiltonian ∘ z) (wedge v (F.eval (z t))) t := by
  have h₁ := h (1,0)
  have h₂ := h (0,1)
  have h₀ := h (0,0)
  norm_num [Field.trace, Poly.dx, Poly.dy] at h₁ h₂ h₀
  have ha : F.X.xx = -F.Y.xy / 2 := by linarith
  have hb : F.X.xy = -2*F.Y.yy := by linarith
  have hc : F.X.x = -F.Y.y := by linarith
  have x : HasDerivAt (fun s => (z s).1) v.1 t := hd.fst
  have y : HasDerivAt (fun s => (z s).2) v.2 t := hd.snd
  have h₁ := ((x.pow 3).const_mul (F.Y.xx/3)).add (((x.pow 2).const_mul (F.Y.xy/2)).mul y)
  have h₂ := (h₁.add ((x.const_mul F.Y.yy).mul (y.pow 2))).add ((x.pow 2).const_mul (F.Y.x/2))
  have h₃ := (h₂.add ((x.const_mul F.Y.y).mul y)).add (x.const_mul F.Y.c)
  have h₄ := (h₃.sub ((y.pow 3).const_mul (F.X.yy/3))).sub ((y.pow 2).const_mul (F.X.y/2))
  refine (h₄.sub (y.const_mul F.X.c)).congr_deriv ?_
  dsimp [wedge, Field.eval, Poly.eval]
  rw [ha, hb, hc]
  ring

theorem hamiltonian_const (h : ∀ p, F.trace p = 0) {z : ℝ → Plane} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt z (F.eval (z t)) t) :
    F.Hamiltonian (z a) = F.Hamiltonian (z b) := by
  have he (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (F.Hamiltonian ∘ z) 0 t := by
    refine (hamiltonian_path h (hd t ht)).congr_deriv ?_
    unfold wedge
    ring
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  obtain ⟨t, ht, he'⟩ := exists_hasDerivAt_eq_slope (F.Hamiltonian ∘ z) (fun _ => 0) hab
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Ioo_subset_Icc_self ht))
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he'.symm).resolve_right (sub_ne_zero.mpr hab.ne'))).symm

end FourCycles
