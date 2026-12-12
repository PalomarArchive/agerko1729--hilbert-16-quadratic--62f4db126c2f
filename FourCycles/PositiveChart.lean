module

public import FourCycles.PositiveSides
public import FourCycles.Motion
public import FourCycles.IndefiniteSides

@[expose] public section

/-!
# Distribution in a positive definite chart (Proposition 11.14)

The geometry is expressed in the common five-parameter chart, before
the roots of the corrected polynomial are known. Force equality gives
one root in each side directly. This also treats the limiting case θ=0
with strong opposite marks.
-/

noncomputable section

open Set

namespace FourCycles

open Excursion

namespace Positive

/-- The unnormalized correction polynomial in the common chart. -/
def correction (p : Params) (x : ℝ) : ℝ :=
  -p.θ * (x - p.A) * (1 + x) + p.β * (x - p.A) + p.α * (1 + x)

lemma gamma_eq (p : Params) : γ p.q = p.γ := by
  unfold γ Params.γ Params.t
  rw [inv_pow, div_eq_mul_inv]

theorem correction_force (p : Params) (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) :
    Saddle.W p x = -p.γ * Saddle.F p x +
      Saddle.S p x * correction p x / ((x - p.A) * (1 + x)) := by
  rw [Saddle.force_regular p hA (sub_pos.mpr hQ).ne' hq.ne' (by linarith)
    (by linarith) hx hne]
  unfold correction Saddle.J Saddle.pole
  field_simp
  ring

theorem correction_flip (p : Params) (hA : 0 < p.A) (x : ℝ) :
    correction p.flipped x = correction p (-p.A * x) / p.A ^ 2 := by
  rw [correction, correction, (p.flipped_residues hA).1, (p.flipped_residues hA).2]
  change -p.θ * (x - 1 / p.A) * (1 + x) + -p.α / p.A * (x - 1 / p.A) +
    -p.β / p.A * (1 + x) = _
  field_simp
  ring

/-- A match gives a positive corrected root even in the lower-degree case. -/
theorem root_of_equal_force (p : Params) (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A)
    {l n : ℝ} (hl : 0 < l) (hl' : l < p.A) (hn : p.A < n)
    (hh : Saddle.height p l = Saddle.height p n) (hw : Saddle.W p l = Saddle.W p n) :
    ∃ x > 0, correction p x = 0 := by
  have hn' := hA.trans hn
  rw [Saddle.height_eq p (by linarith)] at hh
  have hF : Saddle.F p l = Saddle.F p n := by linarith only [hh]
  rw [correction_force p hq hQ hA hl hl'.ne, correction_force p hq hQ hA hn' hn.ne', hF] at hw
  let a := Saddle.S p l / ((l - p.A) * (1 + l))
  let b := Saddle.S p n / ((n - p.A) * (1 + n))
  have ha : a < 0 := div_neg_of_pos_of_neg (Saddle.S_pos p hl)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hl') (by positivity))
  have hb : 0 < b := div_pos (Saddle.S_pos p hn') (by positivity)
  have he : a * correction p l = b * correction p n := by
    dsimp only [a, b]
    linear_combination hw
  have hc : Continuous (correction p) := by unfold correction; fun_prop
  have hln := (hl'.trans hn).le
  rcases le_total 0 (correction p l) with h | h
  · have hk := mul_nonpos_of_nonpos_of_nonneg ha.le h
    rw [he] at hk
    obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' hln hc.continuousOn
      ⟨nonpos_of_mul_nonpos_right hk hb, h⟩
    exact ⟨x, hl.trans_le hx.1, hz⟩
  · have hk := mul_nonneg_of_nonpos_of_nonpos ha.le h
    rw [he] at hk
    obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hln hc.continuousOn
      ⟨h, nonneg_of_mul_nonneg_right hk hb⟩
    exact ⟨x, hl.trans_le hx.1, hz⟩

theorem correction_factor (p : Params) {ρ S : ℝ} (hr : 0 < ρ) (hs : 0 < S)
    (hr' : correction p ρ = 0) (hs' : correction p (-S) = 0) (x : ℝ) :
    correction p x = -p.θ * (x - ρ) * (x + S) := by
  have he : (ρ + S) * (correction p x + p.θ * (x - ρ) * (x + S)) = 0 := by
    unfold correction at *
    linear_combination (x + S) * hr' + (ρ - x) * hs'
  have h := (mul_eq_zero.mp he).resolve_left (add_pos hr hs).ne'
  linarith only [h]

/-- All three vanishing correction coefficients are impossible on the
larger-damping-root side at an equilibrium of nonzero trace. -/
lemma nontrivial_large (p : Params) (hq : 0 < p.q) (hQ : p.q < 1) (hA : 1 ≤ p.A)
    {y : ℝ} (hy : 0 < y) (hR : p.R y = 0) (hne : y ≠ p.A) (hθ : p.θ = 0) :
    p.α ≠ 0 ∨ p.β ≠ 0 := by
  by_contra! hh
  have hk : 0 < p.k := sub_pos.mpr hQ
  have hγ := (gamma_bounds hq).1
  rw [gamma_eq p] at hγ
  have hF : Saddle.F p y < 0 := by
    apply mul_neg_of_pos_of_neg (Saddle.S_pos p hy)
    unfold Saddle.K
    have hp : (1 - p.A) / (p.q * y) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA) (by positivity)
    have hn : -1 / p.k < 0 := div_neg_of_neg_of_pos (by norm_num) hk
    have ha : 0 < p.A / ((1 + p.q) * y ^ 2) := by positivity
    linarith
  have hw := correction_force p hq hQ (zero_lt_one.trans_le hA) hy hne
  simp only [Saddle.W, hR, correction, hh.1, hh.2, hθ, neg_zero, zero_mul, mul_zero,
    zero_div, add_zero] at hw
  exact (mul_pos_of_neg_of_neg (neg_neg_of_pos hγ) hF).ne hw

lemma strong_ordinate (p : Params) (hq : 0 < p.q) {a : Plane}
    (ha : a ∈ p.field.marks) (ht : p.field.trace a ≠ 0) (hy : a.2 ≠ 0) :
    p.R a.2 = 0 ∧ a.2 ≠ p.A ∧ a.2 ≠ -1 := by
  obtain ⟨_, _, he, _⟩ := ha
  have he' := congrArg Prod.snd he
  rw [p.field_eval] at he'
  have hx : a.1 = p.xNull a.2 := by
    rw [p.xNull_eq, eq_div_iff hy]
    change a.1 * a.2 + p.A / (1 + 2 * p.q) = 0 at he'
    simp only [Params.t, div_eq_mul_inv] at *
    linarith
  have hz : a = (p.xNull a.2, a.2) := Prod.ext hx rfl
  rw [hz, p.field_nullcline hy] at he
  rw [hz, p.trace_nullcline hy (by linarith)] at ht
  refine ⟨congrArg Prod.fst he, ?_, ?_⟩ <;> intro h <;> simp [Params.h, h] at ht

theorem nontrivial_of_strong (p : Params) (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A)
    {a b : Plane} (ha : a ∈ p.field.marks) (hb : b ∈ p.field.marks)
    (hy : 0 < a.2) (hy' : b.2 < 0) (hta : p.field.trace a ≠ 0) (htb : p.field.trace b ≠ 0)
    (hθ : p.θ = 0) : p.α ≠ 0 ∨ p.β ≠ 0 := by
  rcases le_total 1 p.A with hp | hp
  · obtain ⟨hR, hn, _⟩ := strong_ordinate p hq ha hta hy.ne'
    exact nontrivial_large p hq hQ hp hy hR hn hθ
  obtain ⟨hR, _, hn⟩ := strong_ordinate p hq hb htb hy'.ne
  have hlarge : 1 ≤ p.flipped.A := (le_div_iff₀ hA).mpr (by linarith)
  have hflip : p.flipped.R (-b.2 / p.A) = 0 := by
    rw [p.flipped_R hA.ne', show -p.A * (-b.2 / p.A) = b.2 by field_simp, hR, zero_div]
  have hne : -b.2 / p.A ≠ p.flipped.A := by
    change -b.2 / p.A ≠ 1 / p.A
    intro h
    apply hn
    field_simp at h
    linarith
  have hh := nontrivial_large p.flipped hq hQ hlarge (div_pos (neg_pos.mpr hy') hA) hflip hne hθ
  rw [(p.flipped_residues hA).1, (p.flipped_residues hA).2] at hh
  by_contra! h
  simp [h.1, h.2] at hh

/-- Identifies the normalized force with the given field's correction. -/
structure Represents (p : Params) (b : Profile) : Prop where
  q : b.q = p.q
  A : b.A = p.A
  correction_eq : ∀ x, correction p x = b.u * (x - b.ρ) * (x + b.S)

lemma Represents.flip {p : Params} {b : Profile} (h : Represents p b) :
    Represents p.flipped b.flip := by
  have hA : 0 < p.A := h.A ▸ b.A_pos
  refine ⟨h.q, congrArg (fun x : ℝ => 1 / x) h.A, ?_⟩
  intro x
  rw [correction_flip p hA, h.correction_eq]
  change _ = b.u * (x - b.S / b.A) * (x + b.ρ / b.A)
  rw [h.A]
  field_simp
  ring

lemma represents_of_roots (p : Params) (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A)
    (hθ : p.θ ≤ 0) (hstrong : p.θ = 0 → p.α ≠ 0 ∨ p.β ≠ 0)
    {ρ S : ℝ} (hr : 0 < ρ) (hs : 0 < S)
    (hr' : correction p ρ = 0) (hs' : correction p (-S) = 0) :
    ∃ b : Profile, Represents p b := by
  have he := correction_factor p hr hs hr' hs'
  have hθ' : p.θ < 0 := hθ.lt_of_ne (by
    intro hz
    have h₁ := he p.A
    have h₂ := he (-1)
    simp [correction, hz] at h₁ h₂
    rcases hstrong hz with h | h
    · exact h (h₁.resolve_right (by linarith))
    · exact h (h₂.resolve_right (by linarith)))
  have hk : 0 < p.k := sub_pos.mpr hQ
  have hγ := (gamma_bounds hq).1
  rw [gamma_eq p] at hγ
  have hC : 0 < -p.C := by
    rw [Saddle.theta_eq] at hθ'
    linarith [div_pos hγ hk]
  let L := 1 / Real.sqrt (-p.C)
  have hL : 0 < L := by unfold L; positivity
  have hu : U p.q L / L ^ 2 = -p.θ := by
    have h₀ : p.C ≠ 0 := (neg_pos.mp hC).ne
    have h₁ : 0 < 1 - p.q := hk
    rw [U, gamma_eq, Saddle.theta_eq, Params.k]
    unfold L
    rw [div_pow, Real.sq_sqrt hC.le]
    field_simp
    ring
  have hU := (div_pos_iff_of_pos_right (sq_pos_of_pos hL)).mp (hu.symm ▸ neg_pos.mpr hθ')
  let b : Profile := ⟨p.q, L, p.A, ρ, S, hq, hQ, hL, hU, hA, hr, hs⟩
  refine ⟨b, rfl, rfl, fun x => ?_⟩
  change correction p x = U p.q L / L ^ 2 * (x - ρ) * (x + S)
  rw [hu, he]

lemma Represents.potential {p : Params} {b : Profile} (h : Represents p b)
    {x : ℝ} (hx : 0 < x) : b.F x = Saddle.F p x := by
  have hk := b.k_pos
  have hq := b.q_pos
  unfold Profile.F Profile.r Saddle.F Saddle.K Saddle.S
  rw [← h.q, ← h.A, show p.k = b.k by simp [Params.k, Profile.k, h.q]]
  field_simp
  ring

lemma Represents.height {p : Params} {b : Profile} (h : Represents p b)
    {x : ℝ} (hx : 0 < x) : b.height x = Saddle.height p x := by
  have hq := h.q ▸ b.q_pos
  rw [Profile.height, h.potential b.A_pos, h.potential hx, h.A, Saddle.height_eq p (by linarith)]

lemma Represents.force {p : Params} {b : Profile} (h : Represents p b)
    {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) : Saddle.W p x = b.W x := by
  rw [correction_force p (h.q ▸ b.q_pos) (h.q ▸ b.q_lt) (h.A ▸ b.A_pos) hx hne,
    h.correction_eq, Profile.W, h.potential hx, h.q, gamma_eq,
    b.H_eq, h.A, Saddle.S, show b.k = p.k by simp [Params.k, Profile.k, h.q]]
  ring

/-- The inverse-height equations are imposed on the positive heights;
the two legs themselves include the singular starting section. -/
structure Flights (p : Params) where
  l : ℝ → ℝ
  n : ℝ → ℝ
  i : Flight (Saddle.W p ∘ l)
  e : Flight (Saddle.W p ∘ n)
  common : i.Match e
  left : ∀ t ∈ Ioc 0 i.h, 0 < l t ∧ l t < p.A ∧ Saddle.height p (l t) = t
  right : ∀ t ∈ Ioc 0 e.h, p.A < n t ∧ Saddle.height p (n t) = t

theorem Flights.root {p : Params} (z : Flights p) (hq : 0 < p.q)
    (hQ : p.q < 1) (hA : 0 < p.A) : ∃ x > 0, correction p x = 0 := by
  obtain ⟨t, ht, he⟩ := z.common.equal_force
  obtain ⟨hl, hlA, hlh⟩ := z.left t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  obtain ⟨hAn, hnh⟩ := z.right t ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
  exact root_of_equal_force p hq hQ hA hl hlA hAn (hlh.trans hnh.symm) he

def Flights.wings {p : Params} (z : Flights p) {b : Profile}
    (h : Represents p b) : Wings b z.i z.e where
  l := z.l
  r := z.n
  left t ht := by rw [h.A]; exact ⟨(z.left t ht).1, (z.left t ht).2.1⟩
  right t ht := by rw [h.A]; exact (z.right t ht).1
  Lheight t ht := (h.height (z.left t ht).1).trans (z.left t ht).2.2
  Rheight t ht := (h.height ((h.A ▸ b.A_pos).trans (z.right t ht).1)).trans (z.right t ht).2
  Lforce t ht := h.force (z.left t ht).1 (z.left t ht).2.1.ne
  Rforce t ht := h.force ((h.A ▸ b.A_pos).trans (z.right t ht).1) (z.right t ht).1.ne'

/-- The chart multiplier is strictly between zero and one on the
preferred side. The flip reverses physical time. -/
theorem Flights.attracts {p : Params} (z : Flights p) {b : Profile}
    (h : Represents p b) (hs : b.s ≤ b.d) :
    0 < Real.exp (z.e.duration - z.i.duration) ∧
      Real.exp (z.e.duration - z.i.duration) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [← Real.exp_zero, Real.exp_lt_exp, sub_neg]
  obtain ⟨Xi⟩ := z.i.has_motion
  obtain ⟨Xe⟩ := z.e.has_motion
  exact (z.wings h).longer_left Xi Xe z.common hs

theorem Flights.attracts_of_criterion {p : Params} (z : Flights p) {b : Profile}
    (h : Represents p b) (hd : 0 < b.d) (hs : b.criterion) :
    Real.exp (z.e.duration - z.i.duration) < 1 := by
  rw [← Real.exp_zero, Real.exp_lt_exp, sub_neg]
  obtain ⟨Xi⟩ := z.i.has_motion
  obtain ⟨Xe⟩ := z.e.has_motion
  exact (z.wings h).longer_left_of_criterion Xi Xe z.common hd hs

/-- Return displacement between two distinct cycles of the same nest,
in the time orientation of the chart. -/
structure Between (p : Params) where
  a : ℝ
  b : ℝ
  D : ℝ → ℝ
  ab : a < b
  Da : D a = 0
  Db : D b = 0
  smooth : ∀ x ∈ Icc a b, DifferentiableAt ℝ D x
  multiplier : ∀ x ∈ Icc a b, D x = 0 →
    ∃ z : Flights p, deriv D x = Real.exp (z.e.duration - z.i.duration) - 1

/-- Geometric inputs associated with one side of the transverse line. -/
structure Side (p : Params) (N : Set Orbit) : Prop where
  flight : ∀ Γ ∈ N, Nonempty (Flights p)
  between : ∀ Γ ∈ N, ∀ Γ' ∈ N, Γ ≠ Γ' → Nonempty (Between p)

theorem Side.unique {p : Params} {N : Set Orbit} (s : Side p N)
    (hattr : ∀ z : Flights p, Real.exp (z.e.duration - z.i.duration) < 1) :
    N.Subsingleton := by
  intro Γ hΓ Γ' hΓ'
  by_contra! he
  obtain ⟨u⟩ := s.between Γ hΓ Γ' hΓ' he
  have hneg (x : ℝ) (hx : x ∈ Icc u.a u.b) (he : (-u.D) x = 0) :
      0 < deriv (-u.D) x := by
    obtain ⟨z, hm⟩ := u.multiplier x hx (neg_eq_zero.mp he)
    rw [(u.smooth x hx).hasDerivAt.neg.deriv, hm]
    linarith only [hattr z]
  have hh := upcross (f := -u.D) u.ab (fun t ht => (u.smooth t ht).neg)
    hneg (by simp [u.Da])
  simp [u.Db] at hh

/-- The more general one-side criterion of Lemma 8.2. -/
theorem Side.unique_of_criterion {p : Params} {N : Set Orbit} (s : Side p N)
    {b : Profile} (h : Represents p b) (hd : 0 < b.d) (hs : b.criterion) :
    N.Subsingleton :=
  s.unique fun z => z.attracts_of_criterion h hd hs

theorem Side.singleton {p : Params} {N : Set Orbit} (s : Side p N)
    (hn : N.Nonempty) {b : Profile} (h : Represents p b) (hs : b.s ≤ b.d) :
    N.encard = 1 := by
  have hu := s.unique fun z => (z.attracts h hs).2
  obtain ⟨x, hx⟩ := hn
  rw [hu.eq_singleton_of_mem hx, encard_singleton]

def Flights.of_saddle {p : Params} (s : Saddle.Flights p) : Flights p :=
  ⟨s.l, s.n, s.i, s.e, s.common.symm, s.left, s.right⟩

def Between.of_saddle {p : Params} (s : Saddle.Between p) : Between p :=
  ⟨s.a, s.b, s.D, s.ab, s.Da, s.Db, s.smooth, fun x hx he => by
    obtain ⟨z, hm⟩ := s.multiplier x hx he
    exact ⟨Flights.of_saddle z, hm⟩⟩

lemma Side.of_regular {p : Params} {a : Plane} (s : Saddle.RegularNest p a) :
    Side p (p.field.nest a) :=
  ⟨fun Γ hΓ => (s.flight Γ hΓ).map Flights.of_saddle,
    fun Γ hΓ Γ' hΓ' h => (s.between Γ hΓ Γ' hΓ' h).map Between.of_saddle⟩

end Positive

/-- The normalized chart and its reversed-time image. In particular no
roots, duration order or signs of return derivatives are specified. -/
structure PositiveChart (p : Params) (N₁ N₂ : Set Orbit) : Prop where
  up : Positive.Side p N₁
  down : Positive.Side p.flipped N₂

/-- The same geometric inputs as the indefinite case suffice. Motion
in elapsed time is reconstructed from the leg clocks. -/
theorem PositiveChart.of_regular {p : Params} {a b : Plane} (hA : 0 < p.A)
    (s : Saddle.RegularNest p a) (t : Saddle.RegularNest p.flipped (p.flipPoint b)) :
    PositiveChart p (p.field.nest a) (p.field.nest b) := by
  let e := p.flipConjugacy hA.ne'
  have ht := Positive.Side.of_regular t
  change Positive.Side p.flipped (p.flipped.field.nest (e.map b)) at ht
  refine ⟨Positive.Side.of_regular s, ?_, ?_⟩
  · exact fun Γ hΓ => ht.flight _ (e.nest hΓ)
  · intro Γ hΓ Γ' hΓ' h
    exact ht.between _ (e.nest hΓ) _ (e.nest hΓ') (e.map.injective.image_injective.ne h)

theorem PositiveChart.singleton {p : Params} {N₁ N₂ : Set Orbit} (s : PositiveChart p N₁ N₂)
    (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0)
    (hstrong : p.θ = 0 → p.α ≠ 0 ∨ p.β ≠ 0)
    (h₁ : N₁.Nonempty) (h₂ : N₂.Nonempty) : N₁.encard = 1 ∨ N₂.encard = 1 := by
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨v⟩ := s.up.flight x hx
  obtain ⟨w⟩ := s.down.flight y hy
  obtain ⟨ρ, hr, hρ⟩ := v.root hq hQ hA
  obtain ⟨z, hz, he⟩ := w.root hq hQ (one_div_pos.mpr hA)
  have hneg : Positive.correction p (-(p.A * z)) = 0 := by
    rw [Positive.correction_flip p hA, div_eq_zero_iff, neg_mul] at he
    exact he.resolve_right (pow_ne_zero _ hA.ne')
  obtain ⟨b, hb⟩ := Positive.represents_of_roots p hq hQ hA hθ hstrong
    hr (mul_pos hA hz) hρ hneg
  rcases le_total b.s b.d with hs | hs
  · exact Or.inl (s.up.singleton ⟨x, hx⟩ hb hs)
  · right
    apply s.down.singleton ⟨y, hy⟩ hb.flip
    rw [b.flip_s, b.flip_d]
    exact div_le_div_of_nonneg_right hs b.A_pos.le

/-- Proposition 11.14, for two strong marks in a common chart. -/
theorem PositiveChart.of_strong {p : Params} {a b : Plane}
    (s : PositiveChart p (p.field.nest a) (p.field.nest b))
    (hq : 0 < p.q) (hQ : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0)
    (ha : a ∈ p.field.marks) (hb : b ∈ p.field.marks)
    (hy : 0 < a.2) (hy' : b.2 < 0)
    (hta : p.field.trace a ≠ 0) (htb : p.field.trace b ≠ 0) :
    (p.field.nest a).encard = 1 ∨ (p.field.nest b).encard = 1 :=
  s.singleton hq hQ hA hθ (Positive.nontrivial_of_strong p hq hQ hA ha hb hy hy' hta htb) ha hb

end FourCycles
