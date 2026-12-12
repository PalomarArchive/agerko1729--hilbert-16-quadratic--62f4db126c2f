module

public import FourCycles.HyperbolicSection

@[expose] public section

/-!
# What isolation of a periodic orbit means (`intro:main`)

An open set excluding other entire periodic images can be shrunk
to exclude every point of all other nonconstant periodic images.
On a short section the forward return is increasing. An orbit
passing through the section has a closest intersection to the
given fixed point. If that intersection moves under the return,
either the forward or the backward passage gives a closer one.
-/

namespace FourCycles
open Set Filter
open scoped Topology

namespace Field

theorem FirstHit.mem_iff {F : Field} {S Γ : Orbit} {x y : Plane}
    (h : F.FirstHit S x y) (hΓ : F.PeriodicOrbit Γ) : x ∈ Γ ↔ y ∈ Γ := by
  refine ⟨h.mem_orbit hΓ,?_⟩
  obtain ⟨f,hf,_,_,rfl⟩ := hΓ
  rintro ⟨s,hs⟩
  obtain ⟨T,hT,g,h₀,h₁,hg,_⟩ := h
  have he := segment_unique_left hg (fun t _ => hf.shift (s-T) t)
    (by rw [h₁,show T+(s-T)=s by ring,hs])
  exact ⟨s-T,by simpa [h₀] using (he (left_mem_Icc.mpr hT.le)).symm⟩

/-- No other periodic image meets the open neighborhood. -/
def pointIsolated (F : Field) (Γ : Orbit) : Prop :=
  F.PeriodicOrbit Γ ∧ ∃ U : Set Plane, IsOpen U ∧ Γ ⊆ U ∧
    ∀ Γ', F.PeriodicOrbit Γ' → (Γ' ∩ U).Nonempty → Γ' = Γ

end Field

namespace Retention

private theorem closest {C : Set ℝ} {P : ℝ → ℝ} {a b : ℝ} (hc : IsClosed C)
    (h₀ : (0:ℝ) ∈ Icc a b) (hne : (Icc a b ∩ C).Nonempty)
    (hP : ContinuousOn P (Icc a b)) (hm : StrictMonoOn P (Icc a b))
    (he : P 0 = 0) (hu : ∀ x ∈ Icc a b, P x = x → x = 0)
    (hi : ∀ x ∈ Icc a b, x ∈ C ↔ P x ∈ C) : 0 ∈ C := by
  obtain ⟨x,⟨hx,hx'⟩,hmin⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn hne
    (continuous_abs.continuousOn)
  have hv : P x ∈ C := (hi x hx).mp hx'
  have e : P x = x := by
    rcases lt_trichotomy x 0 with hn|rfl|hp
    · have hn' : P x < 0 := by rw [← he]; exact hm hx h₀ hn
      apply le_antisymm
      · by_contra! h
        have ht := hmin (show P x ∈ Icc a b ∩ C from ⟨⟨hx.1.trans h.le,hn'.le.trans h₀.2⟩,hv⟩)
        change |x| ≤ |P x| at ht
        rw [abs_of_neg hn,abs_of_neg hn'] at ht
        linarith
      by_contra! h
      have hs : Icc x 0 ⊆ Icc a b := Icc_subset_Icc hx.1 h₀.2
      obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hn.le (hP.mono hs)
        (show x ∈ Icc (P x) (P 0) by rw [he]; exact ⟨h.le,hn.le⟩)
      have hcy := (hi y (hs hy)).mpr (hy'.symm ▸ hx')
      have ht : |x| ≤ |y| := hmin ⟨hs hy,hcy⟩
      rw [abs_of_neg hn,abs_of_nonpos hy.2] at ht
      have : y = x := by linarith [hy.1]
      subst y
      exact h.ne hy'
    · exact he
    have hp' : 0 < P x := by rw [← he]; exact hm h₀ hx hp
    apply le_antisymm
    · by_contra! h
      have hs : Icc 0 x ⊆ Icc a b := Icc_subset_Icc h₀.1 hx.2
      obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc hp.le (hP.mono hs)
        (show x ∈ Icc (P 0) (P x) by rw [he]; exact ⟨hp.le,h.le⟩)
      have hcy := (hi y (hs hy)).mpr (hy'.symm ▸ hx')
      have ht : |x| ≤ |y| := hmin ⟨hs hy,hcy⟩
      rw [abs_of_pos hp,abs_of_nonneg hy.1] at ht
      have : y = x := by linarith [hy.2]
      subst y
      exact h.ne' hy'
    by_contra! h
    have ht := hmin (show P x ∈ Icc a b ∩ C from ⟨⟨h₀.1.trans hp'.le,h.le.trans hx.2⟩,hv⟩)
    change |x| ≤ |P x| at ht
    rw [abs_of_pos hp,abs_of_pos hp'] at ht
    linarith
  exact hu x hx e ▸ hx'

theorem Section.point_isolated {F : Field} {Γ : Orbit} (s : Section F Γ)
    (hp : F.PeriodicOrbit Γ) (h : ∀ᶠ x in 𝓝[≠] (0:ℝ), s.disp (Flow.coefficients F,x) ≠ 0) :
    F.pointIsolated Γ := by
  let c := Flow.coefficients F
  let P := s.P c
  have hf := s.return_at hp
  have h₀ : P 0 = 0 := hf.fixed
  have hpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < deriv P x :=
    (hf.smooth.derivWithin (m := 0) (by norm_num)).continuousAt.eventually_const_lt hf.deriv_pos
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), P x = x → x = 0 := by
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with x hx he
    by_contra hn
    exact hx hn (sub_eq_zero.mpr he)
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), F.FirstHit (s.B.sectionSet s.d)
      (s.B.point x) (s.B.point (P x)) :=
    ((show ContinuousAt (fun x : ℝ => (c,x)) 0 by fun_prop).eventually s.near_first).mono
      fun x hx => hx.2.2
  obtain ⟨l,u,hl,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hh.and (hu.and hpos))
  obtain ⟨a,ha,ha'⟩ := exists_between hl.1
  obtain ⟨b,hb',hb⟩ := exists_between hl.2
  have hk (x : ℝ) (hx : x ∈ Icc a b) := hh ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hcont : ContinuousOn P (Icc a b) := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (hk x hx).2.2.ne').continuousAt.continuousWithinAt
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    (fun x hx => (hk x (interior_subset hx)).2.2)
  have ht : wedge (F.eval (s.B.point 0)) s.B.dir ≠ 0 := by
    rw [s.B.point_zero,← s.vel,s.B.normal]
    exact s.B.norm_pos.ne'
  have hs := s.B.point_zero.symm ▸ s.pt_mem
  obtain ⟨U,ho,hi,hU⟩ := crossing_open hp hs ⟨ha',hb'⟩ ht
  refine ⟨hp,U,ho,hi,?_⟩
  intro Γ' hp' hv
  obtain ⟨_,hx,y,hy,rfl⟩ := hU Γ' hp' hv
  have hc : IsClosed (s.B.point ⁻¹' Γ') :=
    (Rotation.compact_orbit hp').isClosed.preimage s.B.smooth_point.continuous
  have he := closest hc ⟨ha'.le,hb'.le⟩ ⟨y,Ioo_subset_Icc_self hy,hx⟩ hcont hmono h₀
    (fun x hx => (hk x hx).2.1) (fun x hx => (hk x hx).1.mem_iff hp')
  exact hp'.eq_of_mem hp he hs

end Retention

/-- The definition in Theorem 1.1 agrees with exclusion of other
periodic points from an open neighborhood of the orbit. -/
theorem Field.mem_cycles_iff_pointIsolated (F : Field) (Γ : Orbit) :
    Γ ∈ F.cycles ↔ F.pointIsolated Γ := by
  constructor
  · intro h
    obtain ⟨s⟩ := Retention.section_exists h.1
    exact s.point_isolated h.1 (s.isolated h)
  rintro ⟨hp,U,ho,hi,hu⟩
  refine ⟨hp,U,ho,hi,?_⟩
  intro Γ' hp' hh
  have he : Γ'.Nonempty := by obtain ⟨f,_,_,_,rfl⟩ := hp'; exact range_nonempty f
  obtain ⟨x,hx⟩ := he
  exact hu Γ' hp' ⟨x,hx,hh hx⟩

/-- Equivalence with isolation of a fixed point in a transverse
return germ, for each straight section constructed through the orbit. -/
theorem Retention.Section.cycle_iff_isolated {F : Field} {Γ : Orbit}
    (s : Retention.Section F Γ) (hp : F.PeriodicOrbit Γ) :
    Γ ∈ F.cycles ↔ ∀ᶠ x in 𝓝[≠] (0:ℝ), s.disp (Flow.coefficients F,x) ≠ 0 :=
  ⟨s.isolated, fun h => (F.mem_cycles_iff_pointIsolated Γ).mpr (s.point_isolated hp h)⟩

end FourCycles
