module

public import FourCycles.ShotProgress

@[expose] public section

/-! # Restoring force bounds imply finite passage time -/
namespace FourCycles.Slide
open Set
noncomputable section

variable {X V W : ℝ → ℝ} {ε H B T : ℝ}

structure Run (X V W : ℝ → ℝ) (ε H B T : ℝ) : Prop where
  time : 0 ≤ T
  low : 0 < ε
  high : 0 < H
  position : ∀ t ∈ Icc 0 T, HasDerivAt X (V t) t
  velocity : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ W t
  start : W 0=0
  bound : ∀ t ∈ Icc 0 T, 0 ≤ X t-X 0 ∧ X t-X 0 ≤ B
  speed : ∀ t ∈ Icc 0 T, 0 ≤ W t ∧ W t ≤ H*V t
  drive : ∀ t ∈ Icc 0 T, ε-H*V t ≤ deriv W t ∧ deriv W t ≤ H+H*V t

namespace Run
variable (h : Run X V W ε H B T)
include h

theorem bounds {t : ℝ} (ht : t ∈ Icc 0 T) : ε*t-H*B ≤ W t ∧ W t ≤ H*(T+B) := by
  let f := fun t => W t+H*X t-ε*t
  let g := fun t => H*t+H*X t-W t
  have hf (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f (deriv W t+H*V t-ε*1) t :=
    (((h.velocity t ht).hasDerivAt.add ((h.position t ht).const_mul H)).sub
      ((hasDerivAt_id t).const_mul ε))
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt g (H*1+H*V t-deriv W t) t :=
    (((hasDerivAt_id t).const_mul H).add ((h.position t ht).const_mul H)).sub
      (h.velocity t ht).hasDerivAt
  have hm (j : ℝ → ℝ) (hd : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ j t)
      (hp : ∀ t ∈ Icc 0 T, 0 ≤ deriv j t) : j 0 ≤ j t := by
    have hinc : MonotoneOn j (Icc 0 T) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
      (fun x hx => hp x (interior_subset hx))
    exact hinc ⟨le_rfl,h.time⟩ ht ht.1
  have h₁ := hm f (fun t ht => (hf t ht).differentiableAt)
    (fun t ht => by rw [(hf t ht).deriv]; linarith only [(h.drive t ht).1])
  have h₂ := hm g (fun t ht => (hg t ht).differentiableAt)
    (fun t ht => by rw [(hg t ht).deriv]; linarith only [(h.drive t ht).2])
  dsimp [f,g] at h₁ h₂
  have hu := mul_le_mul_of_nonneg_left (h.bound t ht).2 h.high.le
  have hv := mul_le_mul_of_nonneg_left ht.2 h.high.le
  constructor <;> linarith only [hu,hv,h₁,h₂,h.start]

/-- A quadratic time estimate, useful also when the length B shrinks to zero. -/
theorem duration : ε*T^2 ≤ 2*H*B*(1+T) := by
  let f := fun t => H*X t+H*B*t-ε*t^2/2
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt f (H*V t+H*B-ε*t) t := by
    apply ((((h.position t ht).const_mul H).add ((hasDerivAt_id t).const_mul (H*B))).sub
      ((((hasDerivAt_id t).pow 2).const_mul ε).div_const 2)).congr_deriv
    dsimp; ring
  have hm : MonotoneOn f (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have ht := interior_subset hx
    rw [(hd x ht).deriv]
    linarith only [(h.bounds ht).1,(h.speed x ht).2]
  have hv := hm ⟨le_rfl,h.time⟩ ⟨h.time,le_rfl⟩ h.time
  have hu := mul_le_mul_of_nonneg_left (h.bound T ⟨h.time,le_rfl⟩).2 h.high.le
  dsimp [f] at hv
  linarith

theorem bounded : T ≤ 1+4*H*B/ε := by
  have hb : 0 ≤ B := le_trans (h.bound T ⟨h.time,le_rfl⟩).1 (h.bound T ⟨h.time,le_rfl⟩).2
  have hp := h.high
  have hn := h.low
  by_cases ht : T ≤ 1
  · exact ht.trans (le_add_of_nonneg_right (by positivity))
  have he : ε*T ≤ 4*H*B := by
    apply (mul_le_mul_iff_left₀ (by linarith : 0 < T)).mp
    linarith only [h.duration,mul_le_mul_of_nonneg_left (show 1+T ≤ 2*T by linarith)
      (show 0 ≤ 2*H*B by positivity)]
  have hu : T ≤ 4*H*B/ε := (le_div_iff₀ hn).mpr (by linarith)
  linarith

end Run
end
end FourCycles.Slide
