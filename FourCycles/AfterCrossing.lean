module

public import FourCycles.FlightSlope
public import FourCycles.Motion

@[expose] public section

/-! # Dilation after a simple downward crossing (§10) -/

namespace FourCycles.Excursion
open Set Filter
open scoped Topology

structure Crossings {E I : ℝ → ℝ} (e : Flight E) (i : Flight I) : Prop where
  e_diff : ∀ t ∈ Ioc 0 e.h, DifferentiableAt ℝ E t
  i_diff : ∀ t ∈ Ioc 0 i.h, DifferentiableAt ℝ I t
  crossing : ∀ x ∈ Ioc 0 (min e.h i.h), E x = I x → deriv E x < deriv I x

structure AfterCrossing {E I : ℝ → ℝ} (e : Flight E) (i : Flight I) : Prop extends Crossings e i where
  exterior : ∀ t ∈ Ioc 0 e.h, 0 < E t
  later : ∀ x ∈ Ioo 0 (min e.h i.h), E x = I x →
    AntitoneOn E (Icc x e.h) ∨
      (∀ s ∈ Icc x i.h, ∀ t ∈ Icc x e.h, s ≤ t → 0 < I s → deriv E t < deriv I s)

namespace Crossings

variable {E I : ℝ → ℝ} {e : Flight E} {i : Flight I} (z : Crossings e i)

include z

theorem single_switch (hm : e.Match i) :
    ∃ s : e.Switch i, E s.c = I s.c := by
  let f := I - E
  have hpos {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ min e.h i.h)
      (hz : 0 ≤ f s) : 0 < f t := by
    have hi (x : ℝ) (hx : x ∈ Icc s t) : x ∈ Ioc 0 i.h :=
      ⟨hs.trans_le hx.1, hx.2.trans (ht.trans (min_le_right _ _))⟩
    have he (x : ℝ) (hx : x ∈ Icc s t) : x ∈ Ioc 0 e.h :=
      ⟨hs.trans_le hx.1, hx.2.trans (ht.trans (min_le_left _ _))⟩
    have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt f (deriv I x - deriv E x) x :=
      (z.i_diff _ (hi x hx)).hasDerivAt.sub (z.e_diff _ (he x hx)).hasDerivAt
    refine upcross hst (fun x hx => (hd x hx).differentiableAt) ?_ hz
    intro x hx hf
    rw [(hd x hx).deriv, sub_pos]
    exact z.crossing x ⟨hs.trans_le hx.1,hx.2.trans ht⟩ (sub_eq_zero.mp hf).symm
  obtain ⟨c, hc, hc'⟩ := hm.equal_force
  have hfc : f c = 0 := sub_eq_zero.mpr hc'.symm
  refine ⟨⟨c, hc.1, hc.2.trans_le (min_le_left _ _), hc.2.trans_le (min_le_right _ _),
    ?_, ?_⟩, hc'⟩
  · intro x hx
    by_contra! he
    have hh := hpos hx.1 hx.2 hc.2.le (sub_nonneg.mpr he)
    rw [hfc] at hh
    exact lt_irrefl _ hh
  · intro x hx
    exact sub_pos.mp (hpos hc.1 hx.1 hx.2 hfc.ge)

/-- If the exterior slope is bounded above by 1/4 beyond the switch,
the damped maximum principle orders the two durations. -/
theorem duration (hm : e.Match i)
    (he : ∀ x ∈ Ioo 0 (min e.h i.h), E x = I x → ∀ y ∈ Ioc x e.h, deriv E y ≤ 1/4) :
    i.duration < e.duration := by
  obtain ⟨s,hs⟩ := z.single_switch hm
  obtain ⟨X⟩ := e.has_motion
  obtain ⟨Y⟩ := i.has_motion
  apply s.secant hm X Y
  intro a b ha hab hb
  have hd (u : ℝ) (hu : u ∈ Icc a b) : DifferentiableAt ℝ E u :=
    z.e_diff u ⟨(s.pos.trans ha).trans_le hu.1,hu.2.trans hb⟩
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope E (deriv E) hab
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).hasDerivAt)
  have hh := he _ ⟨s.pos,lt_min s.left s.right⟩ hs u ⟨ha.trans hu.1, hu.2.le.trans hb⟩
  rw [h,div_le_iff₀ (sub_pos.mpr hab)] at hh
  linarith only [hh]

end Crossings

namespace AfterCrossing
variable {E I : ℝ → ℝ} {e : Flight E} {i : Flight I} (z : AfterCrossing e i)
include z

/-- Compare the forces above their equality after stretching the exterior
height. Positivity of the interior force is needed only at a contact. -/
theorem stretched (s : e.Switch i) (hs : E s.c = I s.c)
    (k : ℝ) (hk : 1 < k) (hend : stretch s.c k i.h = e.h) {x : ℝ} (hx : x ∈ Ioo s.c i.h) :
    E (stretch s.c k x) / k < I x := by
  have hk' : 0 < k := by linarith
  have hmono := (stretch_mono (c := s.c) hk').monotone
  let f := fun t => I t - E (stretch s.c k t) / k
  have hi (t : ℝ) (ht : t ∈ Icc s.c x) : t ∈ Ioc 0 i.h :=
    ⟨s.pos.trans_le ht.1, ht.2.trans hx.2.le⟩
  have he (t : ℝ) (ht : t ∈ Icc s.c x) : stretch s.c k t ∈ Ioc 0 e.h := by
    refine ⟨s.pos.trans_le ?_, ?_⟩
    · simpa using hmono ht.1
    · simpa only [hend] using hmono (ht.2.trans hx.2.le)
  have hst (t : ℝ) (ht : s.c ≤ t) : t ≤ stretch s.c k t := by
    unfold stretch
    nlinarith
  rcases z.later s.c ⟨s.pos,lt_min s.left s.right⟩ hs with ha | ho
  · have hh := he x ⟨hx.1.le,le_rfl⟩
    have hl := hst x hx.1.le
    have hu := hl.trans hh.2
    exact ((div_le_self (z.exterior _ hh).le hk.le).trans
      (ha ⟨hx.1.le,hu⟩ ⟨hx.1.le.trans hl,hh.2⟩ hl)).trans_lt
        (s.after _ ⟨hx.1,le_min hu hx.2.le⟩)
  have hd (t : ℝ) (ht : t ∈ Icc s.c x) :
      HasDerivAt f (deriv I t - deriv E (stretch s.c k t)) t := by
    have hd' := (z.i_diff _ (hi t ht)).hasDerivAt.sub
      (((z.e_diff _ (he t ht)).hasDerivAt.comp t (stretch_deriv s.c k t)).div_const k)
    rwa [mul_div_cancel_right₀ _ hk'.ne'] at hd'
  have hcross (t : ℝ) (ht : t ∈ Icc s.c x) (hf : f t = 0) : 0 < deriv f t := by
    rw [(hd t ht).deriv, sub_pos]
    apply ho _ ⟨ht.1,(hi t ht).2⟩ _ ⟨ht.1.trans (hst _ ht.1),(he t ht).2⟩ (hst _ ht.1)
    change I t - E (stretch s.c k t) / k = 0 at hf
    rw [sub_eq_zero.mp hf]
    exact div_pos (z.exterior _ (he t ht)) hk'
  have h₀ : 0 ≤ f s.c := by
    simp only [f, stretch_self, ← hs, sub_nonneg]
    exact div_le_self (z.exterior _ ⟨s.pos, s.left.le⟩).le hk.le
  have hh := upcross (f := f) hx.1 (fun t ht => (hd t ht).differentiableAt) hcross h₀
  exact sub_pos.mp hh

/-- The exterior excursion has strictly greater duration. -/
theorem duration_order (hm : e.Match i) :
    i.duration < e.duration := by
  obtain ⟨s, hs⟩ := z.toCrossings.single_switch hm
  have hl := s.higher hm
  let k := (e.h - s.c) / (i.h - s.c)
  have hh := sub_pos.mpr s.right
  have hk : 1 < k := (lt_div_iff₀ hh).mpr (by linarith)
  have he : stretch s.c k i.h = e.h := by
    unfold stretch k
    rw [div_mul_cancel₀ _ hh.ne']
    ring
  have hf (x : ℝ) (hx : x ∈ Ioo s.c i.h) := z.stretched s hs k hk he hx
  have h₁ := (e.p.restrict s.pos.le le_rfl).dilated_longer (i.p.restrict s.pos.le le_rfl)
    s.right (by positivity) he le_rfl e.p_rest hf
  have h₂ := (e.n.restrict s.pos.le le_rfl).dilated_longer (i.n.restrict s.pos.le le_rfl)
    s.right (by positivity) he (by norm_num) e.n_rest hf
  dsimp only [Leg.restrict] at h₁ h₂
  obtain ⟨ht₁, ht₂⟩ := s.initial_times hm
  unfold Flight.duration
  linarith

end AfterCrossing
end FourCycles.Excursion
