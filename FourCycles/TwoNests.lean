module

public import FourCycles.Counting
public import FourCycles.Disk
public import FourCycles.Normal
public import FourCycles.SignaturePerturbation

@[expose] public section

/-!
# The two tests in Proposition 11.14

The obstructions are (2,2) for arbitrary H and (2,1) when H is not positive
definite. The lower counts throughout the perturbation argument refer to
distinct orbits.
-/

namespace FourCycles

open Set Filter
open scoped Topology

def Field.strongPair (F : Field) (k : ℕ) : Prop :=
  ∃ a b : Plane, a ≠ b ∧ F.trace a ≠ 0 ∧ F.trace b ≠ 0 ∧
    2 ≤ (F.hyperbolicNest a).encard ∧ (k : ℕ∞) ≤ (F.hyperbolicNest b).encard

def PairRetention : Prop :=
  ∀ (F : Field) (a b : Plane) (k : ℕ), a ≠ b → 0 < k →
    2 ≤ (F.nest a).encard → (k : ℕ∞) ≤ (F.nest b).encard →
    ∃ G : Field, G.quad = F.quad ∧ G.strongPair k

structure PairPersistence : Prop where
  squares : ∀ (F : Field) (k : ℕ), 0 < k → F.strongPair k →
    ∀ᶠ t in 𝓝 (0 : ℝ), (F.toSquares t).strongPair k
  quadratic : ∀ (F U : Field) (k : ℕ), 0 < k → F.strongPair k →
    ∀ᶠ t in 𝓝 (0 : ℝ), (F.addQuad U t).strongPair k

theorem Field.hyperbolic_count (F : Field) (a : Plane) :
    (F.hyperbolicNest a).encard ≤ (F.nest a).encard :=
  encard_mono fun _ h => h.1

theorem Field.strongPair.marks {F : Field} {k : ℕ} (h : F.strongPair k) (hk : 0 < k) :
    ∃ a ∈ F.marks, ∃ b ∈ F.marks, a ≠ b ∧ F.trace a ≠ 0 ∧ F.trace b ≠ 0 ∧
      2 ≤ (F.nest a).encard ∧ (k : ℕ∞) ≤ (F.nest b).encard := by
  obtain ⟨a, b, hab, ha, hb, h₁, h₂⟩ := h
  have ha' := h₁.trans (F.hyperbolic_count a)
  have hb' := h₂.trans (F.hyperbolic_count b)
  have hk' : 0 < (k : ℕ∞) := by exact_mod_cast hk
  exact ⟨a, encard_pos.mp (lt_of_lt_of_le (by norm_num) ha'), b, encard_pos.mp (hk'.trans_le hb'),
    hab, ha, hb, ha', hb'⟩

theorem Field.strongPair.H_pos {F : Field} {k : ℕ} (h : F.strongPair k) (hk : 0 < k) :
    ∃ v, 0 < F.H v := by
  obtain ⟨a, ha, b, hb, hab, _⟩ := h.marks hk
  exact ⟨_, good_H_pos ((disk_marks F).subset_good ha) ((disk_marks F).subset_good hb) hab⟩

theorem PairPersistence.generic (p : PairPersistence) {F : Field} {k : ℕ}
    (hk : 0 < k) (h : F.strongPair k) :
    ∃ G : Field, G.discT ≠ 0 ∧ G.discH ≠ 0 ∧ G.strongPair k := by
  obtain ⟨t, ⟨ht, hh⟩, hp⟩ := (F.generic_frequently.and_eventually (p.squares F k hk h)).exists
  exact ⟨_, ht, hh, hp⟩

/-- A nonpositive value at a nonzero direction can be made strictly
negative. Positivity in another direction follows just from the pair. -/
theorem PairPersistence.indefinite (p : PairPersistence) {F : Field} {k : ℕ}
    (hk : 0 < k) (h : F.strongPair k) (hn : ¬ F.positiveDefinite) :
    ∃ G : Field, G.discT ≠ 0 ∧ G.indefinite ∧ G.strongPair k := by
  simp only [Field.positiveDefinite, not_forall, not_lt] at hn
  obtain ⟨v, hv, hn⟩ := hn
  obtain ⟨G, hp, hv'⟩ : ∃ G : Field, G.strongPair k ∧ G.H v < 0 := by
    rcases hn.lt_or_eq with hneg | hz
    · exact ⟨F, h, hneg⟩
    obtain ⟨U, hu⟩ := F.make_negative hv hz
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hpos, hs⟩ :=
      (ht.and ((p.quadratic F U k hk h).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨_, hs, hu t hpos⟩
  obtain ⟨t, ⟨ht, _⟩, hs, hneg⟩ := (G.generic_frequently.and_eventually
    ((p.squares G k hk hp).and (G.negative_near v hv'))).exists
  exact ⟨G.toSquares t, ht, ⟨hs.H_pos hk, v, hneg⟩, hs⟩

/-- The reduced exclusions in Proposition 11.14. The first two apply
already to a selection of two plus one. -/
structure GenericDistribution : Prop where
  indefinite_one : ∀ F : Field, F.discT < 0 → F.indefinite → ¬ F.strongPair 1
  indefinite_three : ∀ F : Field, 0 < F.discT → F.indefinite → ¬ F.strongPair 1
  positive : ∀ F : Field, F.discT ≠ 0 → F.positiveDefinite → ¬ F.strongPair 2

theorem GenericDistribution.no_indefinite (g : GenericDistribution) {F : Field}
    (h : F.discT ≠ 0) (hH : F.indefinite) : ¬ F.strongPair 1 :=
  (lt_or_gt_of_ne h).elim (fun ht => g.indefinite_one F ht hH)
    (fun ht => g.indefinite_three F ht hH)

theorem GenericDistribution.no_pair (g : GenericDistribution) {F : Field}
    (h : F.discT ≠ 0) (hH : F.discH ≠ 0) : ¬ F.strongPair 2 := by
  intro hp
  rcases F.signatures hH with h₁ | h₂ | h₃
  · exact g.positive F h h₁ hp
  · obtain ⟨v, hv⟩ := hp.H_pos (by decide)
    have hn : v ≠ 0 := by rintro rfl; simp [Field.H_apply] at hv
    exact (h₂ v hn).not_ge hv.le
  · apply g.no_indefinite h h₃
    obtain ⟨a,b,hab,ha,hb,hx,hy⟩ := hp
    exact ⟨a,b,hab,ha,hb,hx,le_trans (by norm_num) hy⟩

private theorem two_of_not_singleton {F : Field} {a : Plane}
    (ha : a ∈ F.marks) (hne : (F.nest a).encard ≠ 1) :
    2 ≤ (F.nest a).encard := by
  by_contra! hlt
  have hle : (F.nest a).encard ≤ 1 :=
    (ENat.lt_add_one_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mp hlt
  exact hne (le_antisymm hle (one_le_encard_iff_nonempty.mpr ha))

/-- Proposition 11.14 for unrestricted coefficients from simultaneous
retention, hyperbolic persistence and the three generic chart exclusions. -/
theorem distribution_of_generic (r : PairRetention) (s : PairPersistence)
    (g : GenericDistribution) (F : Field) : Distribution F := by
  constructor
  · intro a ha b hb hab
    by_contra! hn
    obtain ⟨G, _, hp⟩ := r F a b 2 hab (by decide)
      (two_of_not_singleton ha hn.1) (two_of_not_singleton hb hn.2)
    obtain ⟨M, ht, hh, hf⟩ := s.generic (by decide) hp
    exact g.no_pair ht hh hf
  · intro hH a ha b hb hab
    by_contra hn
    obtain ⟨G, he, hp⟩ := r F a b 1 hab (by decide)
      (two_of_not_singleton ha hn) (one_le_encard_iff_nonempty.mpr hb)
    have hnG : ¬ G.positiveDefinite := by
      simpa only [Field.positiveDefinite, Field.H, he] using hH
    obtain ⟨M, ht, hi, hf⟩ := s.indefinite (by decide) hp hnG
    exact g.no_indefinite ht hi hf

end FourCycles
