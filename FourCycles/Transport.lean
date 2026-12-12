module

public import FourCycles.Orbits
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Transport of isolated orbits and nests

A differentiable change of coordinates and a nonzero constant time
rescaling preserve orbit counts, even if time is reversed.
-/

namespace FourCycles
open Set

structure Conjugacy (F G : Field) where
  map : Plane ≃ₜ Plane
  scale : ℝ
  nz : scale ≠ 0
  df : Differentiable ℝ map
  db : Differentiable ℝ map.symm
  velocity : ∀ x : Plane, G.eval (map x) = scale • fderiv ℝ map x (F.eval x)

namespace Conjugacy

variable {F G : Field} (e : Conjugacy F G)

theorem cancel_derivative (x v : Plane) :
    fderiv ℝ e.map.symm (e.map x) (fderiv ℝ e.map x v) = v := by
  have he : e.map.symm ∘ e.map = id := funext e.map.symm_apply_apply
  have hd := fderiv_comp x (e.db (e.map x)) (e.df x)
  rw [he, fderiv_id] at hd
  exact congrArg (fun l : Plane →L[ℝ] Plane => l v) hd.symm

noncomputable def symm : Conjugacy G F where
  map := e.map.symm
  scale := e.scale⁻¹
  nz := inv_ne_zero e.nz
  df := e.db
  db := e.df
  velocity := by
    intro y
    obtain ⟨x, rfl⟩ := e.map.surjective y
    rw [e.map.symm_apply_apply, e.velocity, map_smul, e.cancel_derivative, smul_smul,
      inv_mul_cancel₀ e.nz, one_smul]

private theorem cancel_image (m : Plane ≃ₜ Plane) (s : Set Plane) :
    m.symm '' (m '' s) = s := by
  rw [image_image]
  simp

private theorem injective_image (m : Plane ≃ₜ Plane) :
    Function.Injective (fun s : Orbit => m '' s) :=
  Function.LeftInverse.injective (g := fun s => m.symm '' s) (cancel_image m)

theorem equilibrium {a : Plane} (ha : F.eval a = 0) : G.eval (e.map a) = 0 := by
  rw [e.velocity, ha, map_zero, smul_zero]

/-- The bounded-component definition is invariant under a homeomorphism
of the plane because the closure of a bounded set is compact. -/
theorem surrounds_map (m : Plane ≃ₜ Plane) {Γ : Orbit} {a : Plane} (ha : Surrounds Γ a) :
    Surrounds (m '' Γ) (m a) := by
  have hm : m a ∉ m '' Γ := by
    rintro ⟨x, hx, he⟩
    exact ha.1 (m.injective he ▸ hx)
  have hs := m.symm.continuous.image_connectedComponentIn_subset (s := (m '' Γ)ᶜ) hm
  rw [m.symm.image_compl, cancel_image, m.symm_apply_apply] at hs
  refine ⟨hm, (ha.2.isCompact_closure.image m.continuous).isBounded.subset ?_⟩
  intro y hy
  exact ⟨m.symm y, subset_closure (hs ⟨y, hy, rfl⟩), m.apply_symm_apply y⟩

theorem solution {z : ℝ → Plane} (hz : F.Solution z) :
    G.Solution (fun t => e.map (z (e.scale * t))) := by
  intro t
  have ht : HasDerivAt (fun u => e.scale * u) e.scale t := by
    simpa using (hasDerivAt_id t).const_mul e.scale
  have hu := (hz (e.scale * t)).scomp t ht
  have hm := (e.df (z (e.scale * t))).hasFDerivAt.comp_hasDerivAt t hu
  simpa only [Function.comp_def, map_smul, ← e.velocity] using hm

theorem periodic {Γ : Orbit} (h : F.PeriodicOrbit Γ) : G.PeriodicOrbit (e.map '' Γ) := by
  obtain ⟨z, hz, ⟨s,t,hne⟩, ⟨T,hT,hper⟩, rfl⟩ := h
  let w := fun u => e.map (z (e.scale * u))
  have hw (u : ℝ) : w (u / e.scale) = e.map (z u) := by
    dsimp only [w]; rw [mul_div_cancel₀ _ e.nz]
  have hp : Function.Periodic w (T / e.scale) := by
    intro u
    simp only [w, mul_add, mul_div_cancel₀ _ e.nz, hper _]
  refine ⟨w, e.solution hz, ⟨s / e.scale, t / e.scale, ?_⟩, ?_, ?_⟩
  · rw [hw, hw]; exact e.map.injective.ne hne
  · rcases lt_or_gt_of_ne (div_ne_zero hT.ne' e.nz) with hn | hh
    · exact ⟨_, neg_pos.mpr hn, hp.neg⟩
    · exact ⟨_, hh, hp⟩
  · apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩; exact ⟨_, mem_range_self _, rfl⟩
    · rintro _ ⟨_, ⟨u,rfl⟩, rfl⟩; exact ⟨u / e.scale, hw u⟩

theorem cycle {Γ : Orbit} (hΓ : Γ ∈ F.cycles) : e.map '' Γ ∈ G.cycles := by
  obtain ⟨hc, U, ho, hu, hi⟩ := hΓ
  refine ⟨e.periodic hc, e.map '' U, e.map.isOpenMap U ho, image_mono hu, ?_⟩
  intro Γ' hc' hsub
  have hU : e.map.symm '' Γ' ⊆ U := by
    rw [← cancel_image e.map U]
    exact image_mono hsub
  have he : e.map.symm '' Γ' = Γ := hi _ (e.symm.periodic hc') hU
  rw [← he]
  exact (cancel_image e.map.symm Γ').symm

theorem nest {a : Plane} {Γ : Orbit} (h : Γ ∈ F.nest a) :
    e.map '' Γ ∈ G.nest (e.map a) :=
  ⟨e.cycle h.1, e.equilibrium h.2.1, surrounds_map e.map h.2.2⟩

private theorem count_le {s t : Set Orbit} (h : ∀ Γ ∈ s, e.map '' Γ ∈ t) :
    s.encard ≤ t.encard := by
  rw [← (injective_image e.map).encard_image s]
  exact encard_mono (image_subset_iff.mpr h)

include e in
theorem cycle_count : F.cycles.encard = G.cycles.encard :=
  le_antisymm (e.count_le (fun _ h => e.cycle h)) (e.symm.count_le (fun _ h => e.symm.cycle h))

theorem nest_count (a : Plane) : (F.nest a).encard = (G.nest (e.map a)).encard := by
  refine le_antisymm (e.count_le (fun _ h => e.nest h)) ?_
  apply e.symm.count_le
  intro Γ h
  simpa only [symm, Homeomorph.symm_apply_apply] using e.symm.nest h

end Conjugacy
end FourCycles
