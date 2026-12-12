module

public import FourCycles.DoubleInactive

@[expose] public section

/-!
# The exterior mark at a positive index (§6.2)

With two negative residues the height-force contacts are all
ordered in the same direction. The middle slope stays below
one quarter from each contact onward. The common physical
return therefore has positive displacement derivative at every zero.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

namespace Inactive.Case

variable {p : DoubleParams} {m x y x' y' : ℝ} {g : Graph p m} (P : Inactive.Case p)

private theorem slope_bounds {u : ℝ} (hq : 0 < p.q) (hQ : p.q < 1) (ha : P.a ≤ 0)
    (hu : 0 < u) :
    (P.Inner u → p.slope u ≤ p.γ + P.P.Q (P.Z u)) ∧
    (P.Outer u → p.γ + P.P.Q (P.Z u) ≤ p.slope u) := by
  rcases ha.lt_or_eq with h | h
  · exact ⟨fun hi => (P.inner_slope hq hQ h hu hi).le,fun he => (P.outer_slope hq hQ h hu he).le⟩
  constructor <;> intro hv <;> simp [P.slope_eq,h,hv.eq]

theorem repels (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1) (ha : P.a ≤ 0)
    (e : g.Track P.ε P.r x y) (i : g.Track P.ε P.r x' y')
    (hu : g.u.v (i.u i.h) = 0) (hd : g.d.v (i.u i.h) = 0)
    (he : ∀ t ∈ Ioo x y, P.Outer t) (hi : ∀ t ∈ Ioo x' y', P.Inner t)
    (hm : StrictAntiOn (P.Z ∘ e.u) (Ioo 0 e.h))
    (hn : StrictMonoOn (P.Z ∘ i.u) (Ioo 0 i.h)) :
    P.ε*g.τ (e.u e.h) < P.ε*g.τ (i.u i.h) := by
  apply i.dominates_after e hp P.hs hu hd
  intro c hc hD
  have hc₁ : c < i.h := hc.2.trans_le (min_le_left _ _)
  have hc₂ : c < e.h := hc.2.trans_le (min_le_right _ _)
  have hE {t : ℝ} (ht : t ∈ Ioo 0 e.h) := he _ (e.in_pair ht)
  have hI {t : ℝ} (ht : t ∈ Ioo 0 i.h) := hi _ (i.in_pair ht)
  let E := e.rem P.s P.b
  let I := i.rem P.s P.b
  have h₀ : I 0 = E 0 := by simp only [I,E,Graph.Track.rem,i.initial,e.initial]
  have hcp := g.lp.trans (e.interior ⟨hc.1,hc₂⟩).1
  have hcp' := g.lp.trans (i.interior ⟨hc.1,hc₁⟩).1
  have h₁ : I c ≤ E c := by
    obtain ⟨t,ht,ht'⟩ := P.rem_gap hcp hcp' (hE ⟨hc.1,hc₂⟩) (hI ⟨hc.1,hc₁⟩)
      (i.match_F e P.hs (Ioo_subset_Icc_self hc)) hD
    exact sub_nonpos.mp (ht'.trans_le (mul_nonpos_of_nonneg_of_nonpos ht.le ha))
  have hh : ∀ t ∈ Ico c i.h, P.P.Q (P.Z (i.u t)) < P.P.Q (P.Z (e.u c)) ∧
      P.P.Q (P.Z (i.u t)) < 0 := by
    refine P.P.after (e := P.Z ∘ e.u) (i := P.Z ∘ i.u) P.pp hc.1 hc₁ ?_
      (fun t ht => (hI ht).order) (hm.mono (fun t ht => ⟨ht.1,ht.2.trans_lt hc₂⟩)) hn
      (e.rem_cont P.hr (fun s hs => (he s hs).away) hc₂)
      (i.rem_cont P.hr (fun s hs => (hi s hs).away) hc₁) ?_ ?_ h₀ h₁
    · exact fun t ht => (hE ⟨ht.1,ht.2.trans_lt hc₂⟩).order
    · intro t ht
      have h : t ∈ Ioo 0 e.h := ⟨ht.1,ht.2.trans hc₂⟩
      exact (e.rem_deriv hp P.hs h (hE h).away).congr_deriv (hE h).eq
    · intro t ht
      have h : t ∈ Ioo 0 i.h := ⟨ht.1,ht.2.trans hc₁⟩
      exact (i.rem_deriv hp P.hs h (hI h).away).congr_deriv (hI h).eq
  have h₂ := (P.slope_bounds hq hQ ha hcp).2 (hE ⟨hc.1,hc₂⟩)
  have h₃ := (P.slope_bounds hq hQ ha hcp').1 (hI ⟨hc.1,hc₁⟩)
  refine ⟨by linarith only [h₂,h₃,(hh c ⟨le_rfl,hc₁⟩).1],?_⟩
  intro t ht
  have h : t ∈ Ioo 0 i.h := ⟨hc.1.trans ht.1,ht.2⟩
  have h₄ := (P.slope_bounds hq hQ ha (g.lp.trans (i.interior h).1)).1 (hI h)
  linarith only [h₄,(hh t ⟨ht.1.le,ht.2⟩).2,p.gamma_lt hp]

/-- At a positive active residue the smooth term must have a
strictly positive singular coefficient. -/
theorem necessary (hp : p.regular) (ha : 0 < P.a)
    (e : g.Track P.ε P.r x y) (i : g.Track P.ε P.r x' y')
    (h₁ : g.W (e.u e.h) = 0) (h₂ : g.W (i.u i.h) = 0)
    (he : ∀ t ∈ Ioo x y, P.Outer t) (hi : ∀ t ∈ Ioo x' y', P.Inner t) : 0 < P.P.d := by
  by_contra! hd
  obtain ⟨c,hc,hD⟩ := i.equal_force e hp P.hs h₂ h₁
  have hci := hc.2.trans_le (min_le_left _ _)
  have hce := hc.2.trans_le (min_le_right _ _)
  obtain ⟨t,ht,ht'⟩ := P.rem_gap (g.lp.trans (e.interior ⟨hc.1,hce⟩).1)
    (g.lp.trans (i.interior ⟨hc.1,hci⟩).1) (he _ (e.in_pair ⟨hc.1,hce⟩))
    (hi _ (i.in_pair ⟨hc.1,hci⟩)) (i.match_F e P.hs (Ioo_subset_Icc_self hc)) hD
  let E := e.rem P.s P.b
  let I := i.rem P.s P.b
  have h₀ : I 0 = E 0 := by simp only [I,E,Graph.Track.rem,i.initial,e.initial]
  have h₃ : E c < I c := sub_pos.mp (ht'.symm ▸ mul_pos ht ha)
  have h₄ : (E-I) 0 < (E-I) c := by
    refine Excursion.rises hc.1
      ((e.rem_cont P.hr (fun s hs => (he s hs).away) hce).sub
        (i.rem_cont P.hr (fun s hs => (hi s hs).away) hci)) ?_
    intro s hs
    have hs₁ : s ∈ Ioo 0 e.h := ⟨hs.1,hs.2.trans hce⟩
    have hs₂ : s ∈ Ioo 0 i.h := ⟨hs.1,hs.2.trans hci⟩
    have hE := he _ (e.in_pair hs₁)
    have hI := hi _ (i.in_pair hs₂)
    have hh : HasDerivAt (E-I) (p.Td P.s P.b (e.u s)-p.Td P.s P.b (i.u s)) s :=
      (e.rem_deriv hp P.hs hs₁ hE.away).sub (i.rem_deriv hp P.hs hs₂ hI.away)
    rw [hh.deriv,hE.eq,hI.eq,sub_pos]
    exact (P.P.below P.pp hd hE.order.1 hE.order.2.1 hE.order.2.2 hI.order).1
  simp only [Pi.sub_apply,h₀,sub_self,sub_pos] at h₄
  exact h₃.not_gt h₄

end Inactive.Case

open Inactive.Case
variable {p : DoubleParams} {m : ℝ}

theorem Graph.low_negative_repels (g : Graph p m) (hp : p.regular) (hq : 0 < p.q)
    (hQ : p.q < 1) (hm : m < p.K) (hu : p.U ≤ 0) (hv : p.V < 0) : 0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.low_only hp hm hv.le
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hE := e.decr (fun y hy => by rw [one_mul]; exact p.A_low hp.1 hy.2)
  have hI := i.incr (fun y hy => by rw [one_mul]; exact p.A_middle ⟨hy.1,hy.2.trans h'⟩)
  let P := low hp hv
  have ha : StrictAntiOn (P.Z ∘ e.u) (Ioo 0 e.h) := by
    intro x hx y hy hxy
    exact p.ZL_incr hp.1 ((e.in_pair hy).2.trans hp.1) ((e.in_pair hx).2.trans hp.1)
      (hE (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
  have hb : StrictMonoOn (P.Z ∘ i.u) (Ioo 0 i.h) := by
    intro x hx y hy hxy
    exact p.ZL_incr hp.1 ((i.in_pair hx).2.trans h') ((i.in_pair hy).2.trans h')
      (hI (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
  have hd := P.repels hp hq hQ hu e i (by change g.u.v (i.u i.h) = 0; rw [hi,g.uh])
    (by change g.d.v (i.u i.h) = 0; rw [hi,g.dh])
    (fun t ht => low_outer hp hv hq hQ ⟨g.lp.trans ht.1,ht.2⟩)
    (fun t ht => low_inner hp hv ⟨ht.1,ht.2.trans h'⟩) ha hb
  change (1 : ℝ)*g.τ (e.u e.h) < 1*g.τ (i.u i.h) at hd
  rw [one_mul,one_mul,he,hi] at hd
  exact sub_pos.mpr hd

theorem Graph.low_repels (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    (hm : m < 1) : 0 < g.exponent := by
  obtain ⟨hu,hv,_⟩ := g.low_obstruction hp hq hQ hm
  exact g.low_negative_repels hp hq hQ (hm.trans hp.1) hu.le hv

theorem Graph.high_negative_repels (g : Graph p m) (hp : p.regular) (hq : 0 < p.q)
    (hQ : p.q < 1) (hm : 1 < m) (hu : p.U < 0) (hv : p.V ≤ 0) : 0 < g.exponent := by
  obtain ⟨h,h'⟩ := g.high_only hp hm hu.le
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hE := e.incr (fun y hy => by rw [neg_one_mul,neg_lt_zero]; exact p.A_high hp.1 hy.1)
  have hI := i.decr (fun y hy => by rw [neg_one_mul,neg_pos]; exact p.A_middle ⟨h'.trans hy.1,hy.2⟩)
  let P := high hp hu
  have ha : StrictAntiOn (P.Z ∘ e.u) (Ioo 0 e.h) := by
    intro x hx y hy hxy
    exact ZH_decr (hp.1.trans (e.in_pair hx).1) (hp.1.trans (e.in_pair hy).1)
      (hE (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
  have hb : StrictMonoOn (P.Z ∘ i.u) (Ioo 0 i.h) := by
    intro x hx y hy hxy
    exact ZH_decr (h'.trans (i.in_pair hy).1) (h'.trans (i.in_pair hx).1)
      (hI (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)
  have hd := P.repels hp hq hQ hv e i (by change g.u.v (i.u i.h) = 0; rw [hi,g.ul])
    (by change g.d.v (i.u i.h) = 0; rw [hi,g.dl])
    (fun t ht => high_outer hp hu hq hQ ht.1)
    (fun t ht => high_inner hp hu ⟨h'.trans ht.1,ht.2⟩) ha hb
  change (-1 : ℝ)*g.τ (e.u e.h) < -1*g.τ (i.u i.h) at hd
  rw [neg_one_mul,neg_one_mul,he,hi,neg_lt_neg_iff] at hd
  exact sub_pos.mpr hd

theorem Graph.high_repels_of_nonneg (g : Graph p m) (hp : p.regular) (hq : 0 < p.q)
    (hQ : p.q < 1) (hm : p.K < m) (hl : 0 ≤ p.L) : 0 < g.exponent := by
  obtain ⟨hv,hu⟩ := g.high_obstruction hp hq hQ hm hl
  exact g.high_negative_repels hp hq hQ (hp.1.trans hm) hu hv.le

theorem exterior_unique (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    {a : Plane} (hm : 0 < a.2)
    (h : a.2 < 1 ∨ (p.K < a.2 ∧ (0 ≤ p.L ∨ p.U ≤ 0))) :
    (p.field.nest a).Subsingleton := by
  apply p.unique_of_sign hp hm 1
  intro g _
  rw [one_mul]
  rcases h with h | ⟨h,hl | hu⟩
  · exact g.low_repels hp hq hQ h
  · exact g.high_repels_of_nonneg hp hq hQ h hl
  rcases le_total p.L 0 with hl | hl
  · exact g.high_repels hp hq hQ h hu hl
  · exact g.high_repels_of_nonneg hp hq hQ h hl

theorem Graph.low_requires (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    (hm : m ∈ Ioo 1 p.K) (hv : p.V < 0) : 0 < p.U ∧ 0 < p.PL.d := by
  obtain ⟨h,h'⟩ := g.low_only hp hm.2 hv.le
  have hu := g.U_pos hp.1 h.start.le hm.1
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have h₁ : g.W (e.u e.h) = 0 := by rw [he,g.Wl]
  have h₂ : g.W (i.u i.h) = 0 := by rw [hi,g.Wh]
  exact ⟨hu,(low hp hv).necessary hp hu e i h₁ h₂
    (fun t ht => low_outer hp hv hq hQ ⟨g.lp.trans ht.1,ht.2⟩)
    (fun t ht => low_inner hp hv ⟨ht.1,ht.2.trans h'⟩)⟩

theorem Graph.high_requires (g : Graph p m) (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    (hm : m ∈ Ioo 1 p.K) (hu : p.U < 0) : 0 < p.V ∧ 0 < p.PH.d := by
  obtain ⟨h,h'⟩ := g.high_only hp hm.1 hu.le
  have hv := g.V_pos hp.1 hm.2 h.stop.le
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have h₁ : g.W (e.u e.h) = 0 := by rw [he,g.Wh]
  have h₂ : g.W (i.u i.h) = 0 := by rw [hi,g.Wl]
  exact ⟨hv,(high hp hu).necessary hp hv e i h₁ h₂
    (fun t ht => high_outer hp hu hq hQ ht.1)
    (fun t ht => high_inner hp hu ⟨h'.trans ht.1,ht.2⟩)⟩

/-- At positive indices these are the only configurations still
requiring a multiple-cycle comparison. -/
def remaining (p : DoubleParams) (m : ℝ) : Prop :=
  (p.K < m ∧ p.L < 0 ∧ 0 < p.U ∧ p.V < 0 ∧ p.Ψ₁ p.s p.K < 0) ∨
  (m ∈ Ioo 1 p.K ∧ 0 < p.L ∧
    ((0 < p.U ∧ p.V < 0 ∧ 0 < p.PL.d) ∨ (p.U < 0 ∧ 0 < p.V ∧ 0 < p.PH.d)))

theorem positive_residual (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    {a : Plane} (ha : 0 < a.2) (h₁ : a.2 ≠ 1) (hK : a.2 ≠ p.K)
    (hn : ¬(p.field.nest a).Subsingleton) : p.remaining a.2 := by
  have hc : (p.field.nest a).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hn
    exact hn Set.subsingleton_empty
  obtain ⟨Γ,hΓ⟩ := hc
  obtain ⟨g,hg⟩ := p.graph_of_nest hp ha hΓ
  rcases lt_or_gt_of_ne h₁ with h | h
  · exact (hn (exterior_unique hp hq hQ ha (Or.inl h))).elim
  rcases lt_or_gt_of_ne hK with h' | h'
  · have hm : a.2 ∈ Ioo 1 p.K := ⟨h,h'⟩
    have hl : 0 < p.L := lt_of_not_ge (fun hl => hn (p.straddle_unique hp hq hQ hm (Or.inr hl)))
    refine Or.inr ⟨hm,hl,?_⟩
    rcases lt_or_ge p.U 0 with hu | hu
    · exact Or.inr ⟨hu,g.high_requires hp hq hQ hm hu⟩
    have hv : p.V < 0 := lt_of_not_ge (fun hv =>
      hn (p.straddle_unique hp hq hQ hm (Or.inl ⟨hu,hv⟩)))
    obtain ⟨hu,hd⟩ := g.low_requires hp hq hQ hm hv
    exact Or.inl ⟨hu,hv,hd⟩
  · have hl : p.L < 0 := lt_of_not_ge (fun hl =>
      hn (exterior_unique hp hq hQ ha (Or.inr ⟨h',Or.inl hl⟩)))
    have hu : 0 < p.U := lt_of_not_ge (fun hu =>
      hn (exterior_unique hp hq hQ ha (Or.inr ⟨h',Or.inr hu⟩)))
    obtain ⟨c,hc⟩ := g.high_active hp.1 h'
    exact Or.inl ⟨h',hl,hu,g.V_neg hp.1 (hc.bot.trans_lt hc.start).le h',
      g.exterior_threshold hp (by linarith) hQ hu hl.le h'⟩

theorem mark_away (hp : p.regular) {a : Plane} (he : p.field.eval a = 0)
    (ha : 0 < a.2) (ht : p.field.trace a ≠ 0) : a.2 ≠ 1 ∧ a.2 ≠ p.K := by
  have hv : a.1*a.2 + p.chart.g = 0 := by
    have h := congrArg Prod.snd he
    simpa [field,Perko.Chart.field,Field.eval,Poly.eval] using h
  have hx : a.1 = -p.chart.g / a.2 := (eq_div_iff ha.ne').mpr (by linarith)
  have hd : p.field.trace a = p.chart.damping a.2 := by
    dsimp only [field,Perko.Chart.field,Field.trace,Poly.dx,Poly.dy,Perko.Chart.damping]
    rw [hx]
    ring
  rw [hd,p.damping_eq hp ha.ne'] at ht
  apply p.away
  intro h
  simp only [h,neg_zero,zero_div,ne_eq,not_true_eq_false] at ht

theorem strong_positive_residual (hp : p.regular) (hq : 0 < p.q) (hQ : p.q < 1)
    {a : Plane} (he : p.field.eval a = 0) (ha : 0 < a.2) (ht : p.field.trace a ≠ 0)
    (hn : ¬(p.field.nest a).Subsingleton) : p.remaining a.2 := by
  obtain ⟨h₁,hK⟩ := mark_away hp he ha ht
  exact positive_residual hp hq hQ ha h₁ hK hn

end FourCycles.DoubleParams
