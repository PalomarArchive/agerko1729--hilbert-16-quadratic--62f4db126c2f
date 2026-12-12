module

public import FourCycles.Duration

@[expose] public section

/-!
# Comparing ordinary flights by force slopes

A downward crossing and the dilation test of Lemma 3.2 follow if the
slopes at positive forces on the two sides are strictly ordered. The
test compares only heights s ≤ t, where t is on the side with positive
force throughout. It applies in both physical time orientations.
-/

namespace FourCycles.Excursion
open Set Filter
open scoped Topology

/-- The closed right endpoint is included. A zero there also has an
upward derivative and so cannot follow a nonnegative value. -/
theorem upcross {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (cross : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x) (h₀ : 0 ≤ f a) : 0 < f b := by
  have hh : ∀ t ∈ Icc a b, 0 ≤ f t := by
    intro t ht
    exact image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun _ => 0) (f' := fun _ => 0) continuousOn_const
      (fun x _ => (hasDerivAt_const x 0).hasDerivWithinAt) h₀
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivAt.hasDerivWithinAt)
      (fun x hx he => cross x ⟨hx.1, hx.2.le⟩ he.symm) ht
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases (hh b hb).eq_or_lt with he | he
  · have hi := eventually_nhdsWithin_sign_eq_of_deriv_pos (cross b hb he.symm) he.symm
    have hl : ∀ᶠ x : ℝ in 𝓝[<] b, x ∈ Ioo a b := Ioo_mem_nhdsLT hab
    obtain ⟨x, hx, hx'⟩ := (hl.and (hi.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hx.2), sign_eq_neg_one_iff] at hx'
    exact ((hh x ⟨hx.1.le, hx.2.le⟩).not_gt hx').elim
  · exact he

/-- Exterior and interior refer here to the roles in the speed comparison. -/
structure Slopes {E I : ℝ → ℝ} (e : Flight E) (i : Flight I) : Prop where
  exterior : ∀ t ∈ Ioc 0 e.h, 0 < E t
  e_diff : ∀ t ∈ Ioc 0 e.h, DifferentiableAt ℝ E t
  i_diff : ∀ t ∈ Ioc 0 i.h, DifferentiableAt ℝ I t
  order : ∀ s ∈ Ioc 0 i.h, ∀ t ∈ Ioc 0 e.h, s ≤ t → 0 < I s → deriv E t < deriv I s

namespace Slopes

variable {E I : ℝ → ℝ} {e : Flight E} {i : Flight I} (z : Slopes e i)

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
    apply z.order _ (hi x hx) _ (he x hx) le_rfl
    change I x - E x = 0 at hf
    rw [sub_eq_zero.mp hf]
    exact z.exterior x (he x hx)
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
  have hd (t : ℝ) (ht : t ∈ Icc s.c x) :
      HasDerivAt f (deriv I t - deriv E (stretch s.c k t)) t := by
    have hd' := (z.i_diff _ (hi t ht)).hasDerivAt.sub
      (((z.e_diff _ (he t ht)).hasDerivAt.comp t (stretch_deriv s.c k t)).div_const k)
    rwa [mul_div_cancel_right₀ _ hk'.ne'] at hd'
  have hcross (t : ℝ) (ht : t ∈ Icc s.c x) (hf : f t = 0) : 0 < deriv f t := by
    rw [(hd t ht).deriv, sub_pos]
    apply z.order _ (hi t ht) _ (he t ht) (by unfold stretch; nlinarith [ht.1])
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
  obtain ⟨s, hs⟩ := z.single_switch hm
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

end Slopes
end FourCycles.Excursion
