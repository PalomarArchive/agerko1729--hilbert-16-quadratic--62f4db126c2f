module

public import FourCycles.Normal
public import FourCycles.ObliqueNeutral
public import FourCycles.CubicProfiles
public import FourCycles.SaddleGap
public import FourCycles.Quarter
public import FourCycles.JacobiPositive
public import FourCycles.RegularNests

@[expose] public section

/-!
# The five sign comparisons (§§12.7 and 16)

One pair consists of two passages at the same physical return. The ordinary
and Jacobi comparisons use exterior minus interior. The reflected
comparison uses left minus right.
-/

namespace FourCycles

open Filter
open scoped Topology

/-- A local, oriented passage identity for the very return under consideration. -/
structure Passages (P : ℝ → ℝ) (r : ℝ) where
  χ : ℝ → ℝ
  MI : ℝ → ℝ
  MO : ℝ → ℝ
  smoothI : ContDiffAt ℝ 3 MI (χ r)
  smoothO : ContDiffAt ℝ 3 MO (χ r)
  coordinate : ContDiffAt ℝ 3 χ r
  regular : deriv χ r ≠ 0
  increasing : 0 < deriv MO (χ r)
  identity : MI ∘ χ =ᶠ[𝓝 r] (MO ∘ χ) ∘ P

/-- The direct comparison for rows 2 and 4 and part of row 3 of §12.7. -/
def DirectPair (P : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ s : Passages P r, DirectComparison s.MI s.MO (s.χ r)

theorem DirectPair.sign {P : ℝ → ℝ} {r : ℝ} (h : DirectPair P r)
    (hp : ContDiffAt ℝ 3 P r) (hr : Contact P r) : 0 < iteratedDeriv 3 P r := by
  obtain ⟨s, hc⟩ := h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := return_transfer s.smoothI s.smoothO s.coordinate hp
    s.regular s.increasing s.identity hr.fixed hr.tangent hr.flat
  have hd := direct_positive hc s.smoothI s.smoothO s.increasing h₀ h₁ h₂
  rw [h₃]
  exact div_pos (mul_pos (sq_pos_of_ne_zero s.regular) hd) s.increasing

/-- Rows 1 and 5 of §12.7. The formal proof also uses this comparison
on the upper part of row 3.
The equality case belongs to the fit comparison.
The slope at the interior turn determines which analytic data are needed. -/
structure ResidualPair (P : ℝ → ℝ) (r : ℝ) extends Passages P r where
  Wi : ℝ → ℝ
  hi : ℝ
  force : DifferentiableAt ℝ Wi hi
  ti : ℝ → ℝ
  te : ℝ → ℝ
  smoothTi : ContDiffAt ℝ 2 ti (χ r)
  smoothTe : ContDiffAt ℝ 2 te (χ r)
  durationI : deriv MI =ᶠ[𝓝 (χ r)] fun E => Real.exp (-ti E)
  durationE : deriv MO =ᶠ[𝓝 (χ r)] fun E => Real.exp (-te E)
  fit : deriv Wi hi ≤ 1/4 → Nonempty (QuarterFit ti te (χ r))
  jacobi : 1/4 < deriv Wi hi → Nonempty (Jacobi.FlightComparison (iteratedDeriv 3 (MO - MI) (χ r)))

theorem ResidualPair.sign {P : ℝ → ℝ} {r : ℝ} (s : ResidualPair P r)
    (hp : ContDiffAt ℝ 3 P r) (hr : Contact P r) : 0 < iteratedDeriv 3 P r := by
  rcases le_or_gt (deriv s.Wi s.hi) (1/4) with hq | hq
  · obtain ⟨fit⟩ := s.fit hq
    obtain ⟨ht, ht', he⟩ := return_duration s.smoothI s.smoothO s.coordinate hp
      s.regular s.identity hr.fixed hr.tangent hr.flat s.smoothTi s.smoothTe
      s.durationI s.durationE
    rw [he]
    exact mul_pos (sq_pos_of_ne_zero s.regular) (sub_pos.mpr (fit.duration_second_lt ht ht'))
  · obtain ⟨_, _, _, he⟩ := return_transfer s.smoothI s.smoothO s.coordinate hp
      s.regular s.increasing s.identity hr.fixed hr.tangent hr.flat
    obtain ⟨pair⟩ := s.jacobi hq
    have hd := pair.sign
    have hs : 0 < iteratedDeriv 3 (s.MI - s.MO) (s.χ r) := by
      rw [iteratedDeriv_sub s.smoothO s.smoothI] at hd
      rw [iteratedDeriv_sub s.smoothI s.smoothO]
      exact sub_pos.mpr (sub_neg.mp hd)
    rw [he]
    exact div_pos (mul_pos (sq_pos_of_ne_zero s.regular) hs) s.increasing

/-- The label of the positive oblique direction when it is used. -/
def UpperLabel (p : Params) (b : ℝ) : Prop :=
  Oblique.crit p < p.C → ∃ u : Oblique.Upper, u.p = p ∧
    u.r = Oblique.plus p ∧ b = u.b ∧ Oblique.upperGap u.a u.b

theorem upperLabel_of_contact {p : Params} {P : ℝ → ℝ} {r : ℝ} (ha : p.admissible)
    (hc : p.contactAt P r) : ∃ b, UpperLabel p b := by
  by_cases hu : Oblique.crit p < p.C
  · obtain ⟨u,hp,hr,_,hg⟩ := Oblique.paired_heights_of_contact ha hu hc
    exact ⟨u.b,fun _ => ⟨u,hp,hr,rfl,hg⟩⟩
  exact ⟨0,fun h => (hu h).elim⟩

/-- Remaining analytic data required on each row of the table in §12.7.
No conclusion about the sign of the physical third derivative is an input. -/
structure FlightCases (p : Params) (P : ℝ → ℝ) (r b : ℝ) : Prop where
  lower : p.C < Oblique.crit p → Nonempty (ResidualPair P r)
  ordinary : Oblique.crit p < p.C → Oblique.μ p ≤ 2/9 → DirectPair P r
  shifted : Oblique.crit p < p.C → 2/9 < Oblique.μ p → b ≤ Oblique.P p / 7 →
    DirectPair P r ∨ Nonempty (ResidualPair P r)
  reflected : Oblique.crit p < p.C → 2/9 < Oblique.μ p → Oblique.P p / 7 < b →
    1 - 2*p.q ≤ Oblique.aMinus p * p.q → DirectPair P r
  upper : Oblique.crit p < p.C → Oblique.remaining p b → Nonempty (ResidualPair P r)

/-- The projection, excursion and comparison hypotheses of §§4 and 12–15. -/
def FlightConstruction : Prop :=
  ∀ p : Params, p.admissible → p.nonexceptional →
    ∀ P r, p.contactAt P r → ∀ b, UpperLabel p b → FlightCases p P r b

theorem FlightCases.sign {p : Params} {P : ℝ → ℝ} {r b : ℝ} (h : FlightCases p P r b)
    (ha : p.admissible) (hne : p.nonexceptional) (hp : ContDiffAt ℝ 3 P r)
    (hr : Contact P r) (hg : Saddle.neutral p) (label : UpperLabel p b) : 0 < iteratedDeriv 3 P r := by
  have hb : Oblique.crit p < p.C → Oblique.b₀ p < b ∧ b < Oblique.P p / 5 := by
    intro hu
    obtain ⟨u, rfl, hr', rfl, hu'⟩ := label hu
    exact u.b_bounds hr' hu (Saddle.gap_of_neutral _ ha hu hg) hu'
  rcases Oblique.cases p ha hne b hb with hl | ⟨hu, hc⟩
  · obtain ⟨s⟩ := h.lower hl
    exact s.sign hp hr
  rcases hc with h₂ | ⟨hm, hb⟩ | ⟨hm, hb, ha'⟩ | h₅
  · exact (h.ordinary hu h₂).sign hp hr
  · rcases h.shifted hu hm hb with hd | hq
    · exact hd.sign hp hr
    · obtain ⟨q⟩ := hq
      exact q.sign hp hr
  · exact (h.reflected hu hm hb ha').sign hp hr
  · obtain ⟨s⟩ := h.upper hu h₅
    exact s.sign hp hr

/-- Theorem 16.1, conditional on constructing the specified flight data. -/
theorem single_orbit_of_flights (h : FlightConstruction) : SingleOrbitTest := by
  intro p ha hne P r hc
  obtain ⟨b, label⟩ := upperLabel_of_contact ha hc
  have hb := h p ha hne P r hc b label
  have hq : p.q < 1 := by linarith [ha.2.1.2.1]
  have hg := Saddle.neutral_of_contact (p.saddleRange_of_positive ha.1 ha.2.1.1 hq) hc
  obtain ⟨_, _, _, _, _, _, hs, hr⟩ := hc
  exact hb.sign ha hne hs.smooth hr hg label

end FourCycles
