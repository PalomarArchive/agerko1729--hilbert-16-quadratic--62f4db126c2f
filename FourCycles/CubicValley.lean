module

public import FourCycles.CubicShape
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Locating the minimum of a truncated slope

Testing only the sublevel with nonnegative derivative is enough.
This handles turns before the minimum or before the first crossing.
-/
namespace FourCycles.Cubic.Ordinary
open Set Response.Order
noncomputable section

variable {r γ : ℝ} {p : Wave r}

theorem interior_of_rising (h₀ : 0 < p.U 0)
    (hd : ∀ x ∈ Ioc 0 (p.U 0), DifferentiableAt ℝ p.S x)
    (hs : ∃ s ∈ Ioc 0 (p.U 0), ∀ x ∈ Ioc 0 s, γ ≤ p.S x)
    (rise : ∀ x ∈ Ioc 0 (p.U 0), p.S x ≤ γ → 0 ≤ deriv p.S x →
      ∀ y ∈ Ioc x (p.U 0), 0 < deriv p.S y ∧
        (y < p.U 0 → p.S y < 2/9 → 0 < iteratedDeriv 2 (power p.W) y)) :
    ∃ K d, Interior p γ K d := by
  have hc : ContinuousOn p.S (Ioc 0 (p.U 0)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have anti {x y : ℝ} (hx : 0 < x) (hy : y ≤ p.U 0)
      (h : ∀ t ∈ Ioo x y, deriv p.S t < 0) : StrictAntiOn p.S (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (fun _ ht => ⟨hx.trans_le ht.1,ht.2.trans hy⟩))
    rwa [interior_Icc]
  have mono {x : ℝ} (hx : 0 < x) (h : ∀ t ∈ Ioo x (p.U 0), 0 < deriv p.S t) :
      StrictMonoOn p.S (Icc x (p.U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono (fun _ ht => ⟨hx.trans_le ht.1,ht.2⟩))
    rwa [interior_Icc]
  by_cases hh : ∀ x ∈ Ioc 0 (p.U 0), γ ≤ p.S x
  · refine ⟨p.U 0,p.U 0,h₀,le_rfl,fun x hx _ => hh x hx,
      fun h => h.false.elim,hc,?_,?_,?_⟩
    · rw [min_self]; exact anti h₀ le_rfl (by simp)
    · exact mono h₀ (by simp)
    · simp
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  obtain ⟨s,hs,hfirst⟩ := hs
  have hsub : Icc s (p.U 0) ⊆ Ioc 0 (p.U 0) := fun _ ht => ⟨hs.1.trans_le ht.1,ht.2⟩
  have hsx : s < x := by
    by_contra! hn
    exact hx'.not_ge (hfirst x ⟨hx.1,hn⟩)
  obtain ⟨d,hd₀,hm⟩ := isCompact_Icc.exists_isMinOn ⟨s,le_rfl,hs.2⟩ (hc.mono hsub)
  have hmin : p.S d < γ := (hm ⟨hsx.le,hx.2⟩).trans_lt hx'
  have hstart := hfirst s ⟨hs.1,le_rfl⟩
  have hsd : s < d := hd₀.1.lt_of_ne (fun he => (hmin.trans_le hstart).ne' (congrArg p.S he))
  have down (t : ℝ) (ht : t ∈ Ico s d) (he : p.S t ≤ γ) : deriv p.S t < 0 := by
    by_contra! hn
    have ht' : t ∈ Icc s (p.U 0) := ⟨ht.1,ht.2.le.trans hd₀.2⟩
    have hr := rise t (hsub ht') he hn
    have hu := mono (hsub ht').1 (fun u hu => (hr u ⟨hu.1,hu.2.le⟩).1)
    exact (hu ⟨le_rfl,ht'.2⟩ ⟨ht.2.le,hd₀.2⟩ ht.2).not_ge (hm ht')
  have after {u v : ℝ} (hsu : s ≤ u) (huv : u < v) (hvd : v < d) (hu : p.S u ≤ γ) :
      p.S v < γ := by
    have hsub' : Icc u v ⊆ Icc s (p.U 0) :=
      Icc_subset_Icc hsu (hvd.le.trans hd₀.2)
    apply sub_pos.mp
    apply Excursion.upcross (f := fun t => γ-p.S t) huv
      (fun t ht => (hd t (hsub (hsub' ht))).const_sub γ) _ (sub_nonneg.mpr hu)
    intro t ht he
    rw [((hd t (hsub (hsub' ht))).hasDerivAt.const_sub γ).deriv]
    exact neg_pos.mpr (down t ⟨hsu.trans ht.1,ht.2.trans_lt hvd⟩ (sub_eq_zero.mp he).symm.le)
  obtain ⟨K,hK,he⟩ := intermediate_value_Icc' hsd.le
    (hc.mono (fun _ ht => hsub ⟨ht.1,ht.2.trans hd₀.2⟩)) ⟨hmin.le,hstart⟩
  have hKd : K < d := hK.2.lt_of_ne (fun ht => hmin.ne (ht ▸ he))
  have hk := hs.1.trans_le hK.1
  have hr (t : ℝ) (ht : t ∈ Ioo d (p.U 0)) :
      0 < deriv p.S t ∧ (p.S t < 2/9 → 0 < iteratedDeriv 2 (power p.W) t) := by
    have ht' := (hm.isLocalMin (Icc_mem_nhds hsd (ht.1.trans ht.2))).deriv_eq_zero
    have hv := rise d (hsub hd₀) hmin.le ht'.ge t ⟨ht.1,ht.2.le⟩
    exact ⟨hv.1,hv.2 ht.2⟩
  refine ⟨K,d,hk,hKd.le,?_,fun _ => he,hc,?_,
    mono (hsub hd₀).1 (fun t ht => (hr t ht).1),fun t ht => (hr t ht).2⟩
  · intro u hu hle
    rcases le_or_gt u s with h | h
    · exact hfirst u ⟨hu.1,h⟩
    rcases hle.lt_or_eq with h' | rfl
    · by_contra! hn
      exact (after h.le h' hKd hn.le).ne he
    exact he.ge
  · rw [min_eq_left hd₀.2]
    exact anti hk hd₀.2 (fun t ht => down t ⟨hK.1.trans ht.1.le,ht.2⟩
      (after hK.1 ht.1 ht.2 he.le).le)

end
end FourCycles.Cubic.Ordinary
