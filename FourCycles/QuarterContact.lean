module

public import FourCycles.JointTaylor
public import FourCycles.ExcludeAffine

@[expose] public section

/-!
# Comparison of an ordinary pair below the quarter slope

The analytic input concerns a single family of model flights.
For a tested contact only the folded slope hypotheses, the
reference comparison and regular turning events are needed.
-/

namespace FourCycles.Quarter

open Set Filter Response.Order Taylor.Physical
open scoped Topology

noncomputable section

namespace Models

variable {m : Models} {k : Plane} {u : Data}

/-- A normalized model flight passing through the prescribed cut. -/
structure Realized (m : Models) (u : Data) where
  R : ℝ
  open_time : u.1 < R
  flight : Profile R
  quadratic : flight.Parabola u.2.1 u.2.2
  actual_z : flight.z =ᶠ[𝓝 u.1] fun t => m.z (t,u.2)
  actual_T : flight.T u.1 = m.T u

/-- A model of zero curvature can be continued to any duration. -/
def affine (m : Models) : Prop :=
  ∀ u ∈ m.domain, u.2.2 = 0 → ∀ r, u.1 ≤ r → ∃ p : Profile r,
    p.Parabola u.2.1 0 ∧ p.z u.1 = m.z u ∧ p.T u.1 = m.T u

structure Realization (m : Models) : Prop where
  local_model : ∀ u ∈ m.domain, Nonempty (Realized m u)
  affine_model : affine m
  short : ∀ k : Plane, k.1 ≤ 1/4 → 0 < k.2 → m.Extended k

theorem Realized.speed (p : m.Realized u) (hu : u ∈ m.domain) :
    deriv p.flight.z u.1 = fderiv ℝ m.z u e₀ :=
  ((m.dz hu).congr_of_eventuallyEq p.actual_z).deriv

variable {Mi Me ti te : ℝ → ℝ} {E r : ℝ} (i : Response.Traversal Mi ti E) (e : Response.Traversal Me te E)

/-- The sign and line tests refer to the ordinary physical force
profiles. Both durations can share a terminal section. -/
structure Pair (i : Response.Traversal Mi ti E) (e : Response.Traversal Me te E) (r : ℝ) where
  ti_eq : ti E = r
  te_eq : te E = r
  i_turn : i.Continuation
  e_turn : e.Continuation
  I : Profile r
  O : Profile r
  iz : I.z = i.z
  ez : O.z = e.z
  iT : I.T = i.T
  eT : O.T = e.T
  K : ℝ
  θ : ℝ
  outer : O.Outer
  inner : I.Inner K θ
  guide : Wave.Guide I.toWave K
  i_slope : i.slope i.h ≤ 1/4
  e_slope : e.slope e.h < 1/4
  i_bend : 0 < row i 2 i.h
  e_bend : 0 < row e 2 e.h
  i_third : 0 < row i 3 i.h
  e_third : row e 3 e.h < 0

namespace Pair

variable {i e} (q : Pair i e r)

theorem contact (h₀ : Mi E = Me E) (h₂ : deriv ti E = deriv te E) :
    q.I.z r = q.O.z r ∧ q.I.T r = q.O.T r := by
  have ht := terminal i e h₀ (q.ti_eq.trans q.te_eq.symm) h₂
  rw [q.ti_eq,q.te_eq] at ht
  rw [q.iz,q.ez,q.iT,q.eT]
  exact ⟨congrArg (fun u : Data => u.2.1) ht,congrArg (fun u : Data => u.2.2) ht⟩

include q in
theorem nonaffine (h : m.affine) (h₀ : Mi E = Me E) (h₂ : deriv ti E = deriv te E) :
    m.nonaffine i ∧ m.nonaffine e := by
  obtain ⟨hz,hT⟩ := q.contact h₀ h₂
  have hx (t : ℝ) (ht : t ∈ Ioc 0 r) (u : Data) (hu : u ∈ m.domain) (he : u.1 = t)
      (ha : u.2.2 = 0) :
      (m.z u ≠ e.z t ∨ m.T u ≠ e.T t) ∧ (m.z u ≠ i.z t ∨ m.T u ≠ i.T t) := by
    obtain ⟨p,hp,hpz,hpT⟩ := h u hu ha r (he.trans_le ht.2)
    rw [he] at hpz hpT
    have hh := Profile.not_affine q.outer q.inner q.guide hp hz hT ht
    rwa [hpz,hpT,q.iz,q.iT,q.ez,q.eT] at hh
  constructor
  · intro t ht u hu he ha
    have hh := (hx t (q.ti_eq ▸ ht) u hu (congrArg Prod.fst he) ha).2
    exact hh.elim (fun h => h (congrArg (fun u : Data => u.2.1) he))
      (fun h => h (congrArg (fun u : Data => u.2.2) he))
  · intro t ht u hu he ha
    have hh := (hx t (q.te_eq ▸ ht) u hu (congrArg Prod.fst he) ha).1
    exact hh.elim (fun h => h (congrArg (fun u : Data => u.2.1) he))
      (fun h => h (congrArg (fun u : Data => u.2.2) he))

include q in
theorem direction (h : m.Realization) : m.directionTest i (-1) ∧ m.directionTest e 1 := by
  constructor
  · intro t ht u hu he
    obtain ⟨p⟩ := h.local_model u hu
    have heq : u.1 = t := congrArg Prod.fst he
    subst t
    have hz : p.flight.z u.1 = i.z u.1 :=
      p.actual_z.eq_of_nhds.trans (congrArg (fun u : Data => u.2.1) he)
    have hT : p.flight.T u.1 = i.T u.1 := p.actual_T.trans (congrArg (fun u : Data => u.2.2) he)
    have hd := (Profile.inner_test p.quadratic q.inner q.guide).direction
      ⟨ht.1,p.open_time⟩ (ht.2.trans_eq q.ti_eq) (by rw [q.iz,hz]) (by rw [q.iT,hT])
    rw [p.speed hu,q.iz] at hd
    linarith
  · intro t ht u hu he
    obtain ⟨p⟩ := h.local_model u hu
    have heq : u.1 = t := congrArg Prod.fst he
    subst t
    have hz : p.flight.z u.1 = e.z u.1 :=
      p.actual_z.eq_of_nhds.trans (congrArg (fun u : Data => u.2.1) he)
    have hT : p.flight.T u.1 = e.T u.1 := p.actual_T.trans (congrArg (fun u : Data => u.2.2) he)
    have hd := (Profile.outer_test q.outer p.quadratic).direction
      (q.te_eq ▸ ht) p.open_time (by rw [q.ez,hz]) (by rw [q.eT,hT])
    rw [p.speed hu,q.ez] at hd
    linarith

include q in
theorem short_pair (h : m.Realization) : Nonempty (m.Short i (-1)) ∧ Nonempty (m.Short e 1) := by
  have h₁ := h.short (i.slope i.h,row i 2 i.h) q.i_slope q.i_bend
  have h₂ := h.short (e.slope e.h,row e 2 e.h) q.e_slope.le q.e_bend
  exact ⟨h₁.short i q.i_turn q.i_bend q.i_slope (fun _ => q.i_third) (by linarith [q.i_third]),
    h₂.short e q.e_turn q.e_bend q.e_slope.le (fun he => (q.e_slope.ne he).elim) (by simpa using q.e_third)⟩

end Pair

def green (m : Models) : Prop :=
  ∀ u ∈ m.domain ∩ strict, m.Jz u = 0 →
    Nonempty (ZeroData u.1 (m.z u) (m.T u) (m.G u) (m.JT u / m.J u))

theorem Realization.estimates (h : m.Realization) (hg : m.green) : m.Estimates := by
  refine ⟨?_,hg⟩
  intro u hu
  obtain ⟨q⟩ := (h.short u.2 hu.2.1.le hu.2.2).germs
  exact q.short

/-- This statement concerns only the auxiliary convex quadratic
model. The physical orbit, perturbation and tested forces do
not appear in it. -/
def Comparison : Prop := ∃ m : Models, m.Realization ∧ m.green

theorem Pair.fit {i : Response.Traversal Mi ti E} {e : Response.Traversal Me te E}
    (q : Pair i e r) (h : Comparison) (h₀ : Mi E = Me E) (h₂ : deriv ti E = deriv te E) :
    Nonempty (QuarterFit ti te E) := by
  obtain ⟨m,h,hg⟩ := h
  obtain ⟨⟨si⟩,⟨se⟩⟩ := q.short_pair h
  obtain ⟨ni,ne⟩ := q.nonaffine h.affine_model h₀ h₂
  obtain ⟨di,de⟩ := q.direction h
  exact ⟨m.common i e (h.estimates hg) h₀ (q.ti_eq.trans q.te_eq.symm) h₂ si se ni ne di de⟩

end Models

end
end FourCycles.Quarter
