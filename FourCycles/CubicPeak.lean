module

public import FourCycles.CubicMirrorShape
public import FourCycles.FlightSlope

@[expose] public section

/-! # Locating the peak in the reflected comparison -/
namespace FourCycles.Cubic.Reflected
open Set Response.Order
noncomputable section

variable {r γ : ℝ} {p : Wave r}

theorem right_of_falling (h₀ : 0 < p.U 0)
    (hw : ∀ x ∈ Ioo 0 (p.U 0), 0 < p.W x)
    (hf : ∀ x ∈ Ioc 0 (p.U 0), ContDiffAt ℝ 2 p.S x)
    (hs : ∃ s ∈ Ioc 0 (p.U 0), ∀ x ∈ Ioc 0 s, p.S x ≤ γ)
    (fall : ∀ x ∈ Ioc 0 (p.U 0), γ ≤ p.S x → deriv p.S x ≤ 0 →
      ∀ y ∈ Ioc x (p.U 0), deriv p.S y < 0 ∧
        (2/9 < p.S y → 0 < iteratedDeriv 2 (power ∘ p.S) y)) :
    ∃ K d, Right p γ K d := by
  have hd (x : ℝ) (hx : x ∈ Ioc 0 (p.U 0)) := (hf x hx).differentiableAt (by norm_num)
  have hc : ContinuousOn p.S (Ioc 0 (p.U 0)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have mono {x y : ℝ} (hx : 0 < x) (hy : y ≤ p.U 0)
      (h : ∀ t ∈ Ioo x y, 0 < deriv p.S t) : StrictMonoOn p.S (Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono (fun _ ht => ⟨hx.trans_le ht.1,ht.2.trans hy⟩))
    rwa [interior_Icc]
  have anti {x : ℝ} (hx : 0 < x) (h : ∀ t ∈ Ioo x (p.U 0), deriv p.S t < 0) :
      StrictAntiOn p.S (Icc x (p.U 0)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (fun _ ht => ⟨hx.trans_le ht.1,ht.2⟩))
    rwa [interior_Icc]
  by_cases hh : ∀ x ∈ Ioc 0 (p.U 0), p.S x ≤ γ
  · refine ⟨p.U 0,p.U 0,h₀,le_rfl,hw,fun x hx _ => hh x hx,hf,?_,by simp,by simp⟩
    rw [min_self]; exact mono h₀ le_rfl (by simp)
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  obtain ⟨s,hs,hfirst⟩ := hs
  have hsub : Icc s (p.U 0) ⊆ Ioc 0 (p.U 0) := fun _ ht => ⟨hs.1.trans_le ht.1,ht.2⟩
  have hsx : s < x := by
    by_contra! hn
    exact hx'.not_ge (hfirst x ⟨hx.1,hn⟩)
  obtain ⟨d,hd₀,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨s,le_rfl,hs.2⟩ (hc.mono hsub)
  have hmax : γ < p.S d := hx'.trans_le (hm ⟨hsx.le,hx.2⟩)
  have hstart := hfirst s ⟨hs.1,le_rfl⟩
  have hsd : s < d := hd₀.1.lt_of_ne (fun he => (hstart.trans_lt hmax).ne (congrArg p.S he))
  have up (t : ℝ) (ht : t ∈ Ico s d) (he : γ ≤ p.S t) : 0 < deriv p.S t := by
    by_contra! hn
    have ht' : t ∈ Icc s (p.U 0) := ⟨ht.1,ht.2.le.trans hd₀.2⟩
    have hr := fall t (hsub ht') he hn
    have hu := anti (hsub ht').1 (fun u hu => (hr u ⟨hu.1,hu.2.le⟩).1)
    exact (hu ⟨le_rfl,ht'.2⟩ ⟨ht.2.le,hd₀.2⟩ ht.2).not_ge (hm ht')
  have after {u v : ℝ} (hsu : s ≤ u) (huv : u < v) (hvd : v < d) (hu : γ ≤ p.S u) :
      γ < p.S v := by
    have hsub' : Icc u v ⊆ Icc s (p.U 0) :=
      Icc_subset_Icc hsu (hvd.le.trans hd₀.2)
    apply sub_pos.mp
    apply Excursion.upcross (f := fun t => p.S t-γ) huv
      (fun t ht => (hd t (hsub (hsub' ht))).sub_const γ) _ (sub_nonneg.mpr hu)
    intro t ht he
    rw [((hd t (hsub (hsub' ht))).hasDerivAt.sub_const γ).deriv]
    exact up t ⟨hsu.trans ht.1,ht.2.trans_lt hvd⟩ (sub_eq_zero.mp he).symm.le
  obtain ⟨K,hK,he⟩ := intermediate_value_Icc hsd.le
    (hc.mono (fun _ ht => hsub ⟨ht.1,ht.2.trans hd₀.2⟩)) ⟨hstart,hmax.le⟩
  have hKd : K < d := hK.2.lt_of_ne (fun ht => hmax.ne' (ht ▸ he))
  have hk := hs.1.trans_le hK.1
  have hr (t : ℝ) (ht : t ∈ Ioc d (p.U 0)) :
      deriv p.S t < 0 ∧ (2/9 < p.S t → 0 < iteratedDeriv 2 (power ∘ p.S) t) := by
    have ht' := (hm.isLocalMax (Icc_mem_nhds hsd (ht.1.trans_le ht.2))).deriv_eq_zero
    exact fall d (hsub hd₀) hmax.le ht'.le t ht
  refine ⟨K,d,hk,hKd.le,hw,?_,hf,?_,fun t ht => (hr t ht).1,fun t ht => (hr t ht).2⟩
  · intro u hu hle
    rcases le_or_gt u s with h | h
    · exact hfirst u ⟨hu.1,h⟩
    rcases hle.lt_or_eq with h' | rfl
    · by_contra! hn
      exact (after h.le h' hKd hn.le).ne' he
    exact he.le
  · rw [min_eq_left hd₀.2]
    exact mono hk hd₀.2 (fun t ht => up t ⟨hK.1.trans ht.1.le,ht.2⟩
      (after hK.1 ht.1 ht.2 he.ge).le)

end
end FourCycles.Cubic.Reflected
