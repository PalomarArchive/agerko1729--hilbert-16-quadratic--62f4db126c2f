module

public import FourCycles.DirectOblique
public import FourCycles.ObliqueUpperData
public import FourCycles.ObliqueLowerData
public import FourCycles.QuarterComparison
public import FourCycles.QuarterStage
public import FourCycles.CommonWidths
public import FourCycles.JacobiUpper

@[expose] public section

/-!
# The five physical comparisons at a threefold contact

On the shifted row the direct comparison extends through
b=3P/22. Above that value, b≤P/7 implies q<1/5,
so the upper chart supplies the same Jacobi and quadratic
comparisons as in the last row.
-/

namespace FourCycles

open Set Return

noncomputable section

namespace Jacobi

variable {F : Field} {l : EnergyLine F} {P : ℝ → ℝ} {r E H B T : ℝ}

theorem DataPair.residual (s : EnergyPair l P r E H B T)
    (v : DataPair s.i.M s.o.M (EnergyArc.loss s.i) (EnergyArc.loss s.o) E) :
    Nonempty (ResidualPair P r) := by
  have hm : s.i.M E=s.o.M E := s.i.landing.trans s.o.landing.symm
  let I := v.i.folding
  have hd := (I.slope _ (right_mem_Ioc.mpr v.i.leg.fold.pos)).differentiableAt
  refine ⟨s.residual I.W (I.H v.i.v.v.h) hd ?_ ?_⟩
  · intro hl
    obtain ⟨f⟩ := v.i.forces v.e v.regular hm
    exact Quarter.fit v.i.v v.e.v Quarter.models_comparison f hl hm v.i.time v.i.variation
  · intro ht
    rw [v.i.slope_fold] at ht
    exact v.i.valley_flight v.e v.regular hm (v.i.changes v.e v.regular hm) v.restoring ht
      (fun h => (v.upper h).1) (fun h => (v.upper h).2)

end Jacobi

open Oblique

theorem contact_gap {p : Params} (hp : p.admissible) {P : ℝ → ℝ} {r : ℝ}
    (hc : p.contactAt P r) : Paired.gap p := by
  have hq := hp.2.1.1
  have hq' : p.q<1 := by linarith [hp.2.1.2.1]
  have hs := p.saddleRange_of_positive hp.1 hq hq'
  obtain ⟨s,he⟩ := Saddle.neutral_of_contact hs hc
  exact s.gap_of_short hs (by linarith) (sub_pos.mpr hq') hp.2.2.1 he.le

theorem shifted_q {p : Params} (hp : p.admissible) (hu : crit p < p.C) {b : ℝ}
    (hb : b₀ p < b) (h : b ≤ Oblique.P p / 7) : p.q < 1/5 := by
  have hq := hp.2.1.1
  have ha := (upper_exponents p hp.2.1 hu).2.2.2
  have hP : 0<Oblique.P p := by unfold Oblique.P; linarith
  have ht : p.q / (1+2*p.q) < 1/7 := by
    apply lt_of_mul_lt_mul_right _ hP.le
    have he := hb.trans_le h
    unfold b₀ Params.t at he
    convert! he using 1 <;> ring
  linarith only [(div_lt_iff₀ (by positivity : 0<1+2*p.q)).mp ht]

theorem flights : FlightConstruction := by
  intro p hp _ P r hc b hl
  have hg := contact_gap hp hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hu
    obtain ⟨u,rfl,_⟩ := lower_exists hp hu
    obtain ⟨_,_,s,_,⟨v⟩⟩ := u.packet (u.b_pos hg) hg hc
    exact v.residual s
  · intro hu hm
    obtain ⟨u,rfl,hr,_,_⟩ := hl hu
    exact u.ordinary_direct (u.b_pos_of_used hg (.inl hr) hu) hr hu (.inl hm) hc
  · intro hu hm hb
    obtain ⟨u,rfl,hr,rfl,_⟩ := hl hu
    have hj := u.b_pos_of_used hg (.inl hr) hu
    rcases le_or_gt u.b (3*Oblique.P u.p/22) with h|h
    · exact Or.inl (u.ordinary_direct hj hr hu (.inr h) hc)
    have hq := shifted_q hp hu (u.b₀_lt_b hr hu hg) hb
    obtain ⟨_,_,s,_,⟨v⟩⟩ := u.packet hj hr hu hm h (.inr hq) hc
    exact Or.inr (v.residual s)
  · exact fun hu _ _ h => reflected_direct hp hu h hc
  · intro hu h
    obtain ⟨u,rfl,hr,rfl,_⟩ := hl hu
    obtain ⟨hm,hq,hb,_⟩ := h
    have htest := (reflected_test _ hp.2.1 hu).mpr hq
    have hj := u.b_pos_of_used hg (.inl hr) hu
    have hB : 3*Oblique.P u.p/22 < u.b := by linarith only [(max_lt_iff.mp hb).1,hj]
    obtain ⟨_,_,s,_,⟨v⟩⟩ := u.packet hj hr hu hm hB (.inl htest) hc
    exact v.residual s

/-- Theorem 16.1 for the physical return on any regular transverse section. -/
theorem single_orbit : SingleOrbitTest := single_orbit_of_flights flights
end
end FourCycles
