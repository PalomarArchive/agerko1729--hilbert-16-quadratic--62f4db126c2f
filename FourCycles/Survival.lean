module

public import FourCycles.Multiplicity
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Survival of return multiplicities (§5, Lemma 5.11)

Four separate zeros can coalesce. Rolle's theorem is applied to the *approximating*
functions in each cluster, then the derivatives are passed to the limit. This does
not impose any sign on the third derivative of a triple.
-/

namespace FourCycles.Restoration

open Set Filter
open scoped Topology

/-- Continuous convergence of the jets on a compact interval. -/
structure JetLimit (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (L R : ℝ) : Prop where
  cont : ∀ n k, k < 3 → ContinuousOn (iteratedDeriv k (g n)) (Icc L R)
  lim : ∀ k, k ≤ 3 → ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (s : ℕ → ℝ) x,
    (∀ n, s n ∈ Icc L R) → Tendsto s atTop (𝓝 x) →
    Tendsto (fun n => iteratedDeriv k (g (φ n)) (s n)) atTop (𝓝 (iteratedDeriv k f x))

namespace JetLimit

variable {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {L R : ℝ}

/-- One sufficient condition for the jet hypothesis, applicable to families of returns. -/
theorem of_continuous {T : Type*} [TopologicalSpace T] (D : T → ℝ → ℝ)
    {u : ℕ → T} {a : T} (hu : Tendsto u atTop (𝓝 a))
    (hc : ∀ n k, k < 3 → ContinuousOn (iteratedDeriv k (D (u n))) (Icc L R))
    (hj : ∀ x ∈ Icc L R, ∀ k ≤ 3,
      ContinuousAt (fun z : T × ℝ => iteratedDeriv k (D z.1) z.2) (a, x)) :
    JetLimit (fun n => D (u n)) (D a) L R := by
  refine ⟨hc, ?_⟩
  intro k hk φ hφ s x hs ht
  have hx := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hs)
  exact (hj x hx k hk).tendsto.comp ((hu.comp hφ.tendsto_atTop).prodMk_nhds ht)

private structure Cluster (g : ℕ → ℝ → ℝ) (L R : ℝ) (φ : ℕ → ℕ)
    (k : ℕ) (s : ℕ → ℝ) (x : ℝ) : Prop where
  mem : ∀ n, s n ∈ Icc L R
  zero : ∀ n, iteratedDeriv k (g (φ n)) (s n) = 0
  lim : Tendsto s atTop (𝓝 x)

variable (h : JetLimit g f L R) {φ : ℕ → ℕ} {k : ℕ} {a b c d : ℕ → ℝ} {x : ℝ}

include h

private theorem pass (hφ : StrictMono φ) (hk : k ≤ 3) (ha : Cluster g L R φ k a x) :
    iteratedDeriv k f x = 0 := by
  have ht := h.lim k hk φ hφ a x ha.mem ha.lim
  simp only [ha.zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem between (hk : k < 3)
    (ha : Cluster g L R φ k a x) (hb : Cluster g L R φ k b x)
    (hab : ∀ n, a n < b n) :
    ∃ s, Cluster g L R φ (k + 1) s x ∧ ∀ n, a n < s n ∧ s n < b n := by
  have hex (n : ℕ) : ∃ y ∈ Ioo (a n) (b n), iteratedDeriv (k + 1) (g (φ n)) y = 0 := by
    rw [iteratedDeriv_succ]
    exact exists_deriv_eq_zero (hab n)
      ((h.cont (φ n) k hk).mono (Icc_subset_Icc (ha.mem n).1 (hb.mem n).2))
      ((ha.zero n).trans (hb.zero n).symm)
  choose s hs hz using hex
  have hl : a ≤ s := fun n => (hs n).1.le
  have hr : s ≤ b := fun n => (hs n).2.le
  exact ⟨s, ⟨fun n => ⟨(ha.mem n).1.trans (hl n), (hr n).trans (hb.mem n).2⟩, hz,
    tendsto_of_tendsto_of_tendsto_of_le_of_le ha.lim hb.lim hl hr⟩, hs⟩

private theorem double (hφ : StrictMono φ) (hk : k < 3)
    (ha : Cluster g L R φ k a x) (hb : Cluster g L R φ k b x)
    (hab : ∀ n, a n < b n) : iteratedDeriv (k + 1) f x = 0 := by
  obtain ⟨s, hs, _⟩ := h.between hk ha hb hab
  exact h.pass hφ hk hs

private theorem triple (hφ : StrictMono φ) (hk : k < 2)
    (ha : Cluster g L R φ k a x) (hb : Cluster g L R φ k b x)
    (hc : Cluster g L R φ k c x) (hab : ∀ n, a n < b n) (hbc : ∀ n, b n < c n) :
    iteratedDeriv (k + 2) f x = 0 := by
  obtain ⟨s, hs, hs'⟩ := h.between (by omega) ha hb hab
  obtain ⟨t, ht, ht'⟩ := h.between (by omega) hb hc hbc
  exact h.double hφ (by omega) hs ht (fun n => (hs' n).2.trans (ht' n).1)

private theorem quadruple (hφ : StrictMono φ)
    (ha : Cluster g L R φ 0 a x) (hb : Cluster g L R φ 0 b x)
    (hc : Cluster g L R φ 0 c x) (hd : Cluster g L R φ 0 d x)
    (hab : ∀ n, a n < b n) (hbc : ∀ n, b n < c n) (hcd : ∀ n, c n < d n) :
    iteratedDeriv 3 f x = 0 := by
  obtain ⟨s, hs, hs'⟩ := h.between (by decide) ha hb hab
  obtain ⟨t, ht, ht'⟩ := h.between (by decide) hb hc hbc
  obtain ⟨u, hu, hu'⟩ := h.between (by decide) hc hd hcd
  exact h.triple hφ (by decide) hs ht hu
    (fun n => (hs' n).2.trans (ht' n).1) (fun n => (ht' n).2.trans (hu' n).1)

private theorem simple_limit (hφ : StrictMono φ)
    (hL : f L ≠ 0) (hR : f R ≠ 0) (ha : Cluster g L R φ 0 a x) : ZeroAt f L R x := by
  have hx := isClosed_Icc.mem_of_tendsto ha.lim (Eventually.of_forall ha.mem)
  have hz : f x = 0 := by simpa using h.pass hφ (by decide) ha
  exact ⟨⟨lt_of_le_of_ne hx.1 (fun he => hL (he ▸ hz)),
    lt_of_le_of_ne hx.2 (fun he => hR (he ▸ hz))⟩, hz⟩

private theorem neutral_limit (hφ : StrictMono φ)
    (ha : Cluster g L R φ 0 a x) (hb : Cluster g L R φ 0 b x) (hab : ∀ n, a n < b n) :
    deriv f x = 0 := by
  simpa [iteratedDeriv_one] using h.double hφ (by decide) ha hb hab

private theorem classify (hφ : StrictMono φ) (hL : f L ≠ 0) (hR : f R ≠ 0)
    {y z w : ℝ} (ha : Cluster g L R φ 0 a x) (hb : Cluster g L R φ 0 b y)
    (hc : Cluster g L R φ 0 c z) (hd : Cluster g L R φ 0 d w)
    (hab : ∀ n, a n < b n) (hbc : ∀ n, b n < c n) (hcd : ∀ n, c n < d n) :
    FourCountingMultiplicity f L R := by
  have hx := h.simple_limit hφ hL hR ha
  have hy := h.simple_limit hφ hL hR hb
  have hz := h.simple_limit hφ hL hR hc
  have hw := h.simple_limit hφ hL hR hd
  have hxy := le_of_tendsto_of_tendsto' ha.lim hb.lim fun n => (hab n).le
  have hyz := le_of_tendsto_of_tendsto' hb.lim hc.lim fun n => (hbc n).le
  have hzw := le_of_tendsto_of_tendsto' hc.lim hd.lim fun n => (hcd n).le
  rcases hxy.lt_or_eq with hxy | rfl <;>
    rcases hyz.lt_or_eq with hyz | rfl <;>
    rcases hzw.lt_or_eq with hzw | rfl
  · exact .inl ⟨_, _, _, _, hxy, hyz, hzw, hx, hy, hz, hw⟩
  · exact .inr (.inl ⟨_, _, _, hxy, hyz, hx, hy, hz,
      .inr (.inr (h.neutral_limit hφ hc hd hcd))⟩)
  · exact .inr (.inl ⟨_, _, _, hxy, hzw, hx, hy, hw,
      .inr (.inl (h.neutral_limit hφ hb hc hbc))⟩)
  · exact .inr (.inr (.inr (.inl ⟨_, _, hxy.ne',
      ⟨⟨hy, h.neutral_limit hφ hb hc hbc⟩, h.triple hφ (by decide) hb hc hd hbc hcd⟩, hx⟩)))
  · exact .inr (.inl ⟨_, _, _, hyz, hzw, hx, hz, hw,
      .inl (h.neutral_limit hφ ha hb hab)⟩)
  · exact .inr (.inr (.inl ⟨_, _, hyz, ⟨hx, h.neutral_limit hφ ha hb hab⟩,
      ⟨hz, h.neutral_limit hφ hc hd hcd⟩⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, _, hzw.ne,
      ⟨⟨hx, h.neutral_limit hφ ha hb hab⟩, h.triple hφ (by decide) ha hb hc hab hbc⟩, hw⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_,
      ⟨⟨hx, h.neutral_limit hφ ha hb hab⟩, h.triple hφ (by decide) ha hb hc hab hbc⟩,
      h.quadruple hφ ha hb hc hd hab hbc hcd⟩)))

/-- Four distinct zeros per approximant suffice, without a simplicity condition. -/
theorem survives (hL : f L ≠ 0) (hR : f R ≠ 0)
    (hfour : ∀ n, ∃ a b c d, a < b ∧ b < c ∧ c < d ∧
      ZeroAt (g n) L R a ∧ ZeroAt (g n) L R b ∧ ZeroAt (g n) L R c ∧ ZeroAt (g n) L R d) :
    FourCountingMultiplicity f L R := by
  choose a b c d hab hbc hcd ha hb hc hd using hfour
  let I := Icc L R
  let s := fun n => ((a n, b n), (c n, d n))
  have hi : IsCompact I := isCompact_Icc
  have hs (n) : s n ∈ (I ×ˢ I) ×ˢ (I ×ˢ I) :=
    ⟨⟨Ioo_subset_Icc_self (ha n).1, Ioo_subset_Icc_self (hb n).1⟩,
      ⟨Ioo_subset_Icc_self (hc n).1, Ioo_subset_Icc_self (hd n).1⟩⟩
  obtain ⟨⟨⟨x,y⟩,⟨z,w⟩⟩, _, φ, hφ, ht⟩ := ((hi.prod hi).prod (hi.prod hi)).tendsto_subseq hs
  have cluster (v : ℕ → ℝ) (p : ℝ) (hv : ∀ n, ZeroAt (g n) L R (v n))
      (htv : Tendsto (v ∘ φ) atTop (𝓝 p)) : Cluster g L R φ 0 (v ∘ φ) p :=
    ⟨fun n => Ioo_subset_Icc_self (hv (φ n)).1, fun n => by simpa using (hv (φ n)).2, htv⟩
  exact h.classify hφ hL hR (cluster a x ha ((continuous_fst.comp continuous_fst).continuousAt.tendsto.comp ht)) (cluster b y hb ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp ht))
    (cluster c z hc ((continuous_fst.comp continuous_snd).continuousAt.tendsto.comp ht)) (cluster d w hd ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp ht))
    (fun n => hab (φ n)) (fun n => hbc (φ n)) (fun n => hcd (φ n))

/-- The three regular radii remaining after at most one orbit shrinks. -/
theorem survives_three (hL : f L ≠ 0) (hR : f R ≠ 0)
    (hthree : ∀ n, ∃ a b c, a < b ∧ b < c ∧ ZeroAt (g n) L R a ∧
      ZeroAt (g n) L R b ∧ ZeroAt (g n) L R c) :
    (∃ x y z, x < y ∧ y < z ∧ ZeroAt f L R x ∧ ZeroAt f L R y ∧ ZeroAt f L R z) ∨
    (∃ x y, x ≠ y ∧ Neutral f L R x ∧ ZeroAt f L R y) ∨
    (∃ x, Triple f L R x) := by
  choose a b c hab hbc ha hb hc using hthree
  let I := Icc L R
  let s := fun n => (a n,b n,c n)
  have hi : IsCompact I := isCompact_Icc
  have hs (n) : s n ∈ I ×ˢ (I ×ˢ I) :=
    ⟨Ioo_subset_Icc_self (ha n).1,Ioo_subset_Icc_self (hb n).1,Ioo_subset_Icc_self (hc n).1⟩
  obtain ⟨⟨x,y,z⟩,_,φ,hφ,ht⟩ := (hi.prod (hi.prod hi)).tendsto_subseq hs
  have cluster (v : ℕ → ℝ) (p : ℝ) (hv : ∀ n, ZeroAt (g n) L R (v n))
      (htv : Tendsto (v ∘ φ) atTop (𝓝 p)) : Cluster g L R φ 0 (v ∘ φ) p :=
    ⟨fun n => Ioo_subset_Icc_self (hv (φ n)).1,fun n => by simpa using (hv (φ n)).2,htv⟩
  have ax := cluster a x ha ht.fst_nhds
  have by' := cluster b y hb ht.snd_nhds.fst_nhds
  have cz := cluster c z hc ht.snd_nhds.snd_nhds
  have hx := h.simple_limit hφ hL hR ax
  have hy := h.simple_limit hφ hL hR by'
  have hz := h.simple_limit hφ hL hR cz
  have hab' (n) := hab (φ n)
  have hbc' (n) := hbc (φ n)
  have hxy := le_of_tendsto_of_tendsto' ax.lim by'.lim fun n => (hab' n).le
  have hyz := le_of_tendsto_of_tendsto' by'.lim cz.lim fun n => (hbc' n).le
  rcases hxy.lt_or_eq with hxy | rfl <;> rcases hyz.lt_or_eq with hyz | rfl
  · exact .inl ⟨_,_,_,hxy,hyz,hx,hy,hz⟩
  · exact .inr (.inl ⟨_,_,hxy.ne',⟨hy,h.neutral_limit hφ by' cz hbc'⟩,hx⟩)
  · exact .inr (.inl ⟨_,_,hyz.ne,⟨hx,h.neutral_limit hφ ax by' hab'⟩,hz⟩)
  · exact .inr (.inr ⟨_,⟨hx,h.neutral_limit hφ ax by' hab'⟩,
      h.triple hφ (by decide) ax by' cz hab' hbc'⟩)

end JetLimit
end FourCycles.Restoration
