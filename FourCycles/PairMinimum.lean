module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Minimum principle for two real functions with a singular initial point -/

namespace FourCycles.Response.Order

open Set Filter Real
open scoped Topology
noncomputable section
variable {f g : ℝ → ℝ} {l r t d C : ℝ}

theorem left_lower (hf : HasDerivAt f d t) (hd : 0 < d) (ht : l < t) :
    ∃ s ∈ Ioo l t, f s < f t := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun s => f s-f t)
    ((hf.sub_const (f t)).deriv.symm ▸ hd) (by simp)
  obtain ⟨s,hs,h⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht)
    (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_neg (sub_neg.mpr hs.2),sign_eq_neg_one_iff] at h
  exact ⟨s,hs,sub_neg.mp h⟩

def inward (l r C : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioc l r, f t < 0 → f t ≤ g t → ∃ d, HasDerivAt f d t ∧ C*f t ≤ d

def weighted (C : ℝ) (f : ℝ → ℝ) (t : ℝ) := exp (-(C+1)*t)*f t

theorem inward.better (h : inward l r C f g) (ht : t ∈ Ioc l r)
    (hn : weighted C f t < 0) (hm : weighted C f t ≤ weighted C g t) :
    ∃ s ∈ Icc l r, weighted C f s < weighted C f t := by
  have hp := exp_pos (-(C+1)*t)
  have hf := neg_of_mul_neg_right hn hp.le
  obtain ⟨d,hd,hd'⟩ := h t ht hf ((mul_le_mul_iff_right₀ hp).mp hm)
  have hw : HasDerivAt (weighted C f) (exp (-(C+1)*t)*(d-(C+1)*f t)) t := by
    convert! (((hasDerivAt_id t).const_mul (-(C+1))).exp.mul hd) using 1
    dsimp
    ring
  have hu : 0 < d-(C+1)*f t := by linarith
  obtain ⟨s,hs,hs'⟩ := left_lower hw (mul_pos hp hu) ht.1
  exact ⟨s,⟨hs.1.le,hs.2.le.trans ht.2⟩,hs'⟩

theorem pair_nonneg (hl : l ≤ r) (hc : ContinuousOn f (Icc l r))
    (hg : ContinuousOn g (Icc l r)) (hf₀ : 0 ≤ f l) (hg₀ : 0 ≤ g l)
    (h₁ : inward l r C f g) (h₂ : inward l r C g f) : 0 ≤ f r ∧ 0 ≤ g r := by
  let m := fun s => min (weighted C f s) (weighted C g s)
  have hd : ContinuousOn (fun s => exp (-(C+1)*s)) (Icc l r) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hm : ContinuousOn m (Icc l r) := (hd.mul hc).inf' (hd.mul hg)
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) hm
  have h₀ : 0 ≤ m l := le_min (mul_nonneg (exp_pos _).le hf₀) (mul_nonneg (exp_pos _).le hg₀)
  have h : 0 ≤ m x := by
    by_contra! hn
    have ht : x ∈ Ioc l r := ⟨lt_of_le_of_ne hx.1 (fun he => (he ▸ h₀).not_gt hn),hx.2⟩
    rcases le_total (weighted C f x) (weighted C g x) with h | h
    · have he : m x = weighted C f x := min_eq_left h
      obtain ⟨s,hs,hlt⟩ := h₁.better ht (he ▸ hn) h
      exact (hmin hs).not_gt ((min_le_left _ _).trans_lt (hlt.trans_eq he.symm))
    have he : m x = weighted C g x := min_eq_right h
    obtain ⟨s,hs,hlt⟩ := h₂.better ht (he ▸ hn) h
    exact (hmin hs).not_gt ((min_le_right _ _).trans_lt (hlt.trans_eq he.symm))
  have h' := h.trans (hmin (right_mem_Icc.mpr hl))
  have hp := exp_pos (-(C+1)*r)
  exact ⟨nonneg_of_mul_nonneg_right (h'.trans (min_le_left _ _)) hp,
    nonneg_of_mul_nonneg_right (h'.trans (min_le_right _ _)) hp⟩

end
end FourCycles.Response.Order
