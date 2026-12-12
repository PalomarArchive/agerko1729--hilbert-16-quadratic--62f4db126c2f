module

public import FourCycles.InverseTurn
public import FourCycles.SwingTrial
public import FourCycles.Transfer

@[expose] public section

/-! At a neutral contact the reversed swing transfers strict log-slope
variation to positive curvature of the displacement. -/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Shooting.Swing

noncomputable section

theorem inverse_neutral {M N a b : ℝ → ℝ} {E : ℝ} (z : Swing a b (M E) (N E))
    (ha : ∀ x ∈ Icc 0 z.h, ContDiffAt ℝ ω a x)
    (hb : ∀ x ∈ Icc 0 z.h, ContDiffAt ℝ ω b x)
    (hm : ContDiffAt ℝ ω M E) (hn : ContDiffAt ℝ ω N E)
    (hp : 0 < deriv M E) (hq : 0 < deriv N E)
    (hd : deriv (Shooting.output (-a) b ∘ N - M) E = 0) :
    Shooting.clock a b (M E) = Real.log (deriv M E / deriv N E) ∧
    (iteratedDeriv 2 M E / deriv M E - iteratedDeriv 2 N E / deriv N E <
      deriv (Shooting.clock a b) (M E) * deriv M E →
      0 < deriv (deriv (Shooting.output (-a) b ∘ N - M)) E) := by
  let L := Shooting.output (-a) b ∘ N
  let S := Shooting.output a b
  have h₀ : L E = M E := z.flip.output
  have hL : ContDiffAt ℝ ω L E :=
    (z.flip.regular (fun x hx => (ha x hx).neg) hb).1.comp E hn
  have hS : ContDiffAt ℝ ω S (M E) := (z.regular ha hb).1
  have hs : ContDiffAt ℝ ω S (L E) := h₀.symm ▸ hS
  have he : N =ᶠ[𝓝 E] S ∘ L := by
    filter_upwards [(z.inverse_near (f := fun _ => b) (Smooth.const ha hb)
      (hn.differentiableAt (by simp))).2] with x hx
    exact hx.choose.output.symm
  change deriv (L - M) E = 0 at hd
  rw [deriv_sub (hL.differentiableAt (by simp)) (hm.differentiableAt (by simp)),
    sub_eq_zero] at hd
  have h₁ : deriv N E = deriv S (M E) * deriv M E := by
    rw [he.deriv_eq, deriv_comp E (hs.differentiableAt (by simp))
      (hL.differentiableAt (by simp)), h₀, hd]
  have h₂ : iteratedDeriv 2 N E = iteratedDeriv 2 S (M E) * deriv M E ^ 2 +
      deriv S (M E) * iteratedDeriv 2 L E := by
    rw [he.iteratedDeriv_eq 2, iteratedDeriv_comp_two (hs.of_le le_top)
      (hL.of_le le_top), h₀, hd]
  have hpos : 0 < deriv S (M E) := pos_of_mul_pos_left (h₁ ▸ hq) hp.le
  have hc : deriv (Shooting.clock a b) (M E) =
      -(iteratedDeriv 2 S (M E) / deriv S (M E)) := by
    have hds : ContDiffAt ℝ ω (deriv S) (M E) := hS.derivWithin le_top
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact ((hds.differentiableAt (by simp)).hasDerivAt.log hpos.ne').neg.deriv
  have hr : deriv M E / deriv N E = (deriv S (M E))⁻¹ := by
    rw [h₁]
    field_simp
  refine ⟨?_, fun hu => ?_⟩
  · rw [hr, Real.log_inv]
    rfl
  · have hi : iteratedDeriv 2 N E / deriv N E + deriv (Shooting.clock a b) (M E) *
        deriv M E = iteratedDeriv 2 L E / deriv M E := by
      rw [hc, h₂, h₁]
      field_simp
      ring
    have ht : iteratedDeriv 2 M E < iteratedDeriv 2 L E :=
      (div_lt_div_iff_of_pos_right hp).mp (by linarith only [hi, hu])
    have hv : 0 < iteratedDeriv 2 (L - M) E := by
      rw [iteratedDeriv_sub (hL.of_le le_top) (hm.of_le le_top)]
      exact sub_pos.mpr ht
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hv
    exact hv
end
end FourCycles.Shooting.Swing
