module

public import FourCycles.BelowBoost

@[expose] public section

/-!
# Comparison of energies and their derivatives at equal height (§6.3)

Dividing the energy difference by the derivative of one of
the two energies gives a nonnegative square of a velocity
difference in addition to the ordered force difference.
-/
namespace FourCycles.DoubleParams.Below
open Set Shooting
noncomputable section
variable {p : DoubleParams} {x y l k h σ : ℝ} {F G : ℝ → ℝ}

structure Balance (σ : ℝ) (F : ℝ → ℝ) (h : ℝ) where
  u : ℝ → ℝ
  lab : ℝ → ℝ
  uc : ContinuousOn u (Icc 0 h)
  lc : ContinuousOn lab (Icc 0 h)
  up : ∀ x ∈ Ioo 0 h, 0 < u x
  lp : ∀ x ∈ Icc 0 h, 0 < lab x
  ud : ∀ x ∈ Ioo 0 h, HasDerivAt u (σ*speed (u x)-F x) x
  ld : ∀ x ∈ Ioo 0 h, HasDerivAt lab (σ*lab x/speed (u x)) x

namespace Balance

private theorem kinetic {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (x-y)/speed x ≤ speed x-speed y := by
  rw [div_le_iff₀ (speed_pos hx)]
  nlinarith only [speed_sq hx.le,speed_sq hy.le,sq_nonneg (speed x-speed y)]

private theorem derivative_pos {f g : ℝ → ℝ} {u a : ℝ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g (a*g x) x) (hp : 0<g x)
    (hu : a*f x < u) : 0 < deriv (f/g) x := by
  rw [(hf.div hg hp.ne').deriv]
  exact div_pos (by linarith only [mul_lt_mul_of_pos_right hu hp]) (sq_pos_of_pos hp)

variable (e : Balance σ F h) (i : Balance σ G k)
variable (hσ : σ=1 ∨ σ= -1) (he : e.u 0=i.u 0)
    (hg : ∀ x ∈ Ioo 0 (min h k), F x<G x)
include hσ he hg

theorem ahead (hx : x ∈ Ioc 0 (min h k)) : i.u x<e.u x := by
  have h₁ : Icc 0 (min h k) ⊆ Icc 0 h := Icc_subset_Icc_right (min_le_left _ _)
  have h₂ : Icc 0 (min h k) ⊆ Icc 0 k := Icc_subset_Icc_right (min_le_right _ _)
  have hr : ContinuousOn (e.u-i.u) (Icc 0 (min h k)) := (e.uc.mono h₁).sub (i.uc.mono h₂)
  suffices H : ∃ f : ℝ → ℝ, 0<f x ∧ StrictMonoOn ((e.u-i.u)/f) (Icc 0 (min h k)) by
    obtain ⟨f,hf,hh⟩ := H
    have ht := hh ⟨le_rfl,hx.1.le.trans hx.2⟩ (Ioc_subset_Icc_self hx) hx.1
    simp only [Pi.div_apply,Pi.sub_apply,he,sub_self,zero_div] at ht
    exact sub_pos.mp ((div_pos_iff_of_pos_right hf).mp ht)
  rcases hσ with rfl | rfl
  · refine ⟨e.lab,e.lp _ (h₁ (Ioc_subset_Icc_self hx)),?_⟩
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hr.div (e.lc.mono h₁) (fun _ hu => (e.lp _ (h₁ hu)).ne'))
    rw [interior_Icc]
    intro u hu
    have hh := Ioo_subset_Ioo_right (min_le_left h k) hu
    have hi := Ioo_subset_Ioo_right (min_le_right h k) hu
    have hd := (e.ud _ hh).sub (i.ud _ hi)
    apply derivative_pos hd ((e.ld _ hh).congr_deriv (show _=(1/speed (e.u u))*e.lab u by ring))
      (e.lp _ (Ioo_subset_Icc_self hh))
    have ht := kinetic (e.up _ hh) (i.up _ hi)
    simp only [Pi.sub_apply,div_eq_mul_inv] at ht ⊢
    linarith only [ht,hg _ hu]
  refine ⟨i.lab,i.lp _ (h₂ (Ioc_subset_Icc_self hx)),?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hr.div (i.lc.mono h₂) (fun _ hu => (i.lp _ (h₂ hu)).ne'))
  rw [interior_Icc]
  intro u hu
  have hh := Ioo_subset_Ioo_right (min_le_left h k) hu
  have hi := Ioo_subset_Ioo_right (min_le_right h k) hu
  have hd := (e.ud _ hh).sub (i.ud _ hi)
  apply derivative_pos hd ((i.ld _ hi).congr_deriv (show _=(-1/speed (i.u u))*i.lab u by ring))
    (i.lp _ (Ioo_subset_Icc_self hi))
  have ht := kinetic (i.up _ hi) (e.up _ hh)
  simp only [Pi.sub_apply,div_eq_mul_inv] at ht ⊢
  linarith only [ht,hg _ hu]

theorem past (hh : 0<h) (hz : e.u h=0) (hi : ∀ x ∈ Icc 0 k, 0≤ i.u x) : k<h := by
  by_contra! hn
  have ht := e.ahead i hσ he hg ⟨hh,le_min le_rfl hn⟩
  rw [hz] at ht
  exact ht.not_ge (hi _ ⟨hh.le,hn⟩)

theorem weights (hx : x ∈ Ioc 0 (min h k)) :
    σ*(i.lab 0/i.lab x) < σ*(e.lab 0/e.lab x) := by
  let f := fun x => σ*i.lab x/e.lab x
  have h₁ : Icc 0 (min h k) ⊆ Icc 0 h := Icc_subset_Icc_right (min_le_left _ _)
  have h₂ : Icc 0 (min h k) ⊆ Icc 0 k := Icc_subset_Icc_right (min_le_right _ _)
  have hh : StrictMonoOn f (Icc 0 (min h k)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) ((continuousOn_const.mul (i.lc.mono h₂)).div
      (e.lc.mono h₁) (fun _ hu => (e.lp _ (h₁ hu)).ne'))
    rw [interior_Icc]
    intro u hu
    have hh := Ioo_subset_Ioo_right (min_le_left h k) hu
    have hi := Ioo_subset_Ioo_right (min_le_right h k) hu
    have hp := e.lp _ (Ioo_subset_Icc_self hh)
    have hq := i.lp _ (Ioo_subset_Icc_self hi)
    have hv := speed_lt (i.up _ hi).le (e.ahead i hσ he hg (Ioo_subset_Ioc_self hu))
    have ht := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt (speed_pos (i.up _ hi)) hv) hq
    apply derivative_pos ((i.ld _ hi).const_mul σ)
      ((e.ld _ hh).congr_deriv (show _=(σ/speed (e.u u))*e.lab u by ring)) hp
    rcases hσ with rfl|rfl <;> simp only [div_eq_mul_inv] at ht ⊢ <;> linarith only [ht]
  have h₀ : (0:ℝ) ∈ Icc 0 (min h k) := ⟨le_rfl,hx.1.le.trans hx.2⟩
  have hx' := Ioc_subset_Icc_self hx
  have ht := hh h₀ hx' hx.1
  rw [←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ (i.lp _ (h₂ hx')) (e.lp _ (h₁ hx'))]
  unfold f at ht
  rw [div_lt_div_iff₀ (e.lp _ (h₁ h₀)) (e.lp _ (h₁ hx'))] at ht
  linarith only [ht]

end Balance
end
end FourCycles.DoubleParams.Below
