module

public import FourCycles.Indefinite
public import FourCycles.FlightSlope
public import FourCycles.Transport

@[expose] public section

/-!
# Proposition 11.14. Two occupied indefinite saddle nests

The geometry and return-map construction for a regular nest are inputs.
From them we deduce the force equality, residue signs, the single downward
switch, the duration order, and uniqueness on each side.
-/

namespace FourCycles
noncomputable section
open Set Filter Excursion
open scoped Topology

namespace Params

variable (p : Params)

theorem flipPoint_eq (z : Plane) : p.flipPoint z = (-p.A)⁻¹ • z := by
  ext <;> simp [flipPoint, div_eq_mul_inv, mul_comm]

def flipHomeo (hA : p.A ≠ 0) : Plane ≃ₜ Plane where
  toFun := p.flipPoint
  invFun := fun z => -p.A • z
  left_inv z := by
    change -p.A • p.flipPoint z = z
    rw [p.flipPoint_eq, smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr hA), one_smul]
  right_inv z := by rw [p.flipPoint_eq, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hA), one_smul]
  continuous_toFun := by unfold flipPoint; fun_prop
  continuous_invFun := by fun_prop

/-- Time reversal and scale on the second half-plane in Proposition 11.14. -/
def flipConjugacy (hA : p.A ≠ 0) : Conjugacy p.field p.flipped.field where
  map := p.flipHomeo hA
  scale := (-p.A)⁻¹
  nz := inv_ne_zero (neg_ne_zero.mpr hA)
  df := by change Differentiable ℝ p.flipPoint; unfold flipPoint; fun_prop
  db := by change Differentiable ℝ (fun z : Plane => -p.A • z); fun_prop
  velocity := by
    intro x
    change p.flipped.field.eval (p.flipPoint x) = (-p.A)⁻¹ • fderiv ℝ p.flipPoint x (p.field.eval x)
    rw [p.flipped_field hA, show p.flipPoint = fun z => (-p.A)⁻¹ • z from funext p.flipPoint_eq]
    have hd := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul ((-p.A)⁻¹)
    change HasFDerivAt (fun z : Plane => (-p.A)⁻¹ • z) _ x at hd
    rw [hd.fderiv]
    ext <;> simp [div_eq_mul_inv] <;> ring

end Params

namespace Saddle

/-- Ordinary excursions of a match in the chart of Lemma 10.2.
The inverse-height equation and restoring signs here are geometric input.
The right force is positive through the turn at a sink. -/
structure Flights (p : Params) where
  l : ℝ → ℝ
  n : ℝ → ℝ
  i : Flight (W p ∘ l)
  e : Flight (W p ∘ n)
  common : e.Match i
  left : ∀ t ∈ Ioc 0 i.h, 0 < l t ∧ l t < p.A ∧ height p (l t) = t
  right : ∀ t ∈ Ioc 0 e.h, p.A < n t ∧ height p (n t) = t
  l_deriv : ∀ t ∈ Ioc 0 i.h, HasDerivAt l (heightD p (l t))⁻¹ t
  n_deriv : ∀ t ∈ Ioc 0 e.h, HasDerivAt n (heightD p (n t))⁻¹ t
  turn : 0 < W p (n e.h)
  restoring : 0 < p.α → ∀ t ∈ Ioc 0 e.h, 0 < W p (n t)
  restoring_left : p.α ≤ 0 → ∀ t ∈ Ioc 0 i.h, 0 < W p (l t)

namespace Flights

variable {p : Params} (z : Flights p)

include z in
theorem matched : Saddle.matched p := by
  obtain ⟨t, ht, he⟩ := z.common.equal_force
  obtain ⟨hl, hlA, hlh⟩ := z.left t ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn, hnh⟩ := z.right t ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  exact ⟨⟨z.l t, z.n t, hl, hlA, hAn, hlh.trans hnh.symm, he.symm⟩,
    z.n z.e.h, (z.right _ ⟨z.e.h_pos, le_rfl⟩).1, z.turn⟩

theorem left_deriv (hp : p.indefinite) {t : ℝ} (ht : t ∈ Ioc 0 z.i.h) :
    HasDerivAt (W p ∘ z.l) (slope p (z.l t)) t := by
  obtain ⟨hy, hA, _⟩ := z.left t ht
  have hd := (W_deriv p hp hy hA.ne).comp t (z.l_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne), mul_one] at hd

theorem right_deriv (hp : p.indefinite) {t : ℝ} (ht : t ∈ Ioc 0 z.e.h) :
    HasDerivAt (W p ∘ z.n) (slope p (z.n t)) t := by
  have hA := (z.right t ht).1
  have hy := hp.1.trans hA
  have hd := (W_deriv p hp hy hA.ne').comp t (z.n_deriv t ht)
  rwa [mul_assoc, mul_inv_cancel₀ (heightD_ne p hy hA.ne'), mul_one] at hd

theorem order (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) {s t : ℝ}
    (hs : s ∈ Ioc 0 z.i.h) (ht : t ∈ Ioc 0 z.e.h) (hw : 0 < W p (z.l s)) :
    slope p (z.n t) < slope p (z.l s) :=
  slope_order p hp hα hβ (z.left s hs).1 (z.left s hs).2.1 (z.right t ht).1 hw
    (z.restoring hα t ht)

theorem slopes (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) : Slopes z.e z.i := by
  refine ⟨z.restoring hα, fun t ht => (z.right_deriv hp ht).differentiableAt,
    fun t ht => (z.left_deriv hp ht).differentiableAt, ?_⟩
  intro s hs t ht _ hw
  rw [(z.right_deriv hp ht).deriv, (z.left_deriv hp hs).deriv]
  exact z.order hp hα hβ hs ht hw

theorem single_switch (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) :
    ∃ s : z.e.Switch z.i, W p (z.n s.c) = W p (z.l s.c) :=
  (z.slopes hp hα hβ).single_switch z.common

/-- Lemma 10.8. Every regular match at a sink with β ≤ θ is repelling. -/
theorem duration_order (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) :
    z.i.duration < z.e.duration :=
  (z.slopes hp hα hβ).duration_order z.common

end Flights

/-- Return-map construction between two distinct cycles in the same nest.
Only its scalar displacement and logarithmic multiplier are needed. -/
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

/-- Geometrical inputs about the specified nest from Lemmas 2.1 and 10.2. -/
structure RegularNest (p : Params) (m : Plane) : Prop where
  flight : ∀ Γ ∈ p.field.nest m, Nonempty (Flights p)
  between : ∀ Γ ∈ p.field.nest m, ∀ Γ' ∈ p.field.nest m, Γ ≠ Γ' → Nonempty (Between p)

theorem RegularNest.matched {p : Params} {m : Plane} (s : RegularNest p m)
    (h : (p.field.nest m).Nonempty) : matched p := by
  obtain ⟨Γ, hΓ⟩ := h
  obtain ⟨z⟩ := s.flight Γ hΓ
  exact z.matched

theorem RegularNest.unique {p : Params} {m : Plane} (s : RegularNest p m)
    (hp : p.indefinite) (hα : 0 < p.α) (hβ : p.β ≤ p.θ) :
    (p.field.nest m).Subsingleton := by
  intro Γ hΓ Γ' hΓ'
  by_contra! hn
  obtain ⟨u⟩ := s.between Γ hΓ Γ' hΓ' hn
  have hc (x : ℝ) (hx : x ∈ Icc u.a u.b) (hz : u.D x = 0) : 0 < deriv u.D x := by
    obtain ⟨z, h⟩ := u.multiplier x hx hz
    rw [h, sub_pos, ← Real.exp_zero, Real.exp_lt_exp, sub_pos]
    exact z.duration_order hp hα hβ
  have hh := upcross u.ab u.smooth hc u.Da.ge
  rw [u.Db] at hh
  exact lt_irrefl _ hh

end Saddle

/-- The common saddle chart and the two regular nest descriptions.
Only the two cardinality equalities are needed from the original
change of coordinates. -/
structure IndefiniteSides (N₁ N₂ : Set Orbit) where
  p : Params
  upper : Plane
  lower : Plane
  hp : p.indefinite
  h₁ : N₁.encard = (p.field.nest upper).encard
  h₂ : N₂.encard = (p.field.nest lower).encard
  up : Saddle.RegularNest p upper
  down : Saddle.RegularNest p.flipped (p.flipPoint lower)

/-- Indefinite case of Proposition 11.14. -/
theorem IndefiniteSides.singleton {N₁ N₂ : Set Orbit} (s : IndefiniteSides N₁ N₂)
    (h₁ : N₁.Nonempty) (h₂ : N₂.Nonempty) : N₁.encard = 1 ∧ N₂.encard = 1 := by
  have he : N₂.encard = (s.p.flipped.field.nest (s.p.flipPoint s.lower)).encard :=
    s.h₂.trans ((s.p.flipConjugacy s.hp.1.ne').nest_count s.lower)
  have hm₁ := encard_pos.mp (s.h₁ ▸ encard_pos.mpr h₁)
  have hm₂ := encard_pos.mp (he ▸ encard_pos.mpr h₂)
  obtain ⟨⟨hα, hβ⟩, hα', hβ'⟩ := Saddle.two_sinks s.p s.hp
    (s.up.matched hm₁) (s.down.matched hm₂)
  have hf := s.p.flipped_indefinite s.hp
  have hs₁ := s.up.unique s.hp hα (hβ.trans (Saddle.theta_pos s.p s.hp)).le
  have hs₂ := s.down.unique hf hα' (hβ'.trans (Saddle.theta_pos s.p.flipped hf)).le
  rw [s.h₁, he]
  obtain ⟨a, ha⟩ := hm₁
  obtain ⟨b, hb⟩ := hm₂
  rw [hs₁.eq_singleton_of_mem ha, hs₂.eq_singleton_of_mem hb]
  simp

end
end FourCycles
