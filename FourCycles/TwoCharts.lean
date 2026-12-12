module

public import FourCycles.Directions
public import FourCycles.OppositeChart
public import FourCycles.Indefinite

@[expose] public section

/-!
# Two strong marks in the common chart

The change of time may reverse stability. The counts here use the
actual isolated orbits on each side in either time orientation.
-/

namespace FourCycles
open Perko
noncomputable section

/-- The marks correspond in the specified order. -/
structure ChartPair (F : Field) (a b : Plane) (p : Params) where
  change : Conjugacy F p.field
  opposite : (change.map a).2 * (change.map b).2 < 0
  strongA : p.field.trace (change.map a) ≠ 0
  strongB : p.field.trace (change.map b) ≠ 0

theorem ChartChange.normalize_pair {F : Field} {c : Chart} (m : ChartChange F c.field)
    {a b : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks) (hne : a ≠ b)
    (hta : F.trace a ≠ 0) (htb : F.trace b ≠ 0) :
    ∃ w : c.Roots, Nonempty (ChartPair F a b w.params) := by
  have ha' := m.toConjugacy.mark ha
  have hb' := m.toConjugacy.mark hb
  have hn := m.map.injective.ne hne
  obtain ⟨w⟩ := Chart.roots_of_strong ha' hb' hn (by rwa [m.trace])
  refine ⟨w, ⟨⟨m.toConjugacy.trans w.change, ?_, ?_, ?_⟩⟩⟩
  · change (w.change.map (m.map a)).2 * (w.change.map (m.map b)).2 < 0
    rw [w.ordinate, w.ordinate, div_mul_div_comm]
    exact div_neg_of_neg_of_pos (Chart.opposite ha' hb' hn) (mul_pos w.hs w.hs)
  · change w.params.field.trace (w.change.map (m.map a)) ≠ 0
    rw [w.trace, m.trace]
    exact div_ne_zero hta (mul_ne_zero w.B_ne w.hs.ne')
  · change w.params.field.trace (w.change.map (m.map b)) ≠ 0
    rw [w.trace, m.trace]
    exact div_ne_zero htb (mul_ne_zero w.B_ne w.hs.ne')

theorem indefinite_three_chart {F : Field} {a b : Plane} (ha : a ∈ F.marks)
    (hb : b ∈ F.marks) (hne : a ≠ b) (hta : F.trace a ≠ 0) (htb : F.trace b ≠ 0)
    (hi : F.indefinite) (hg : 0 < F.discT) :
    ∃ p : Params, p.indefinite ∧ Nonempty (ChartPair F a b p) := by
  obtain ⟨c, ⟨e⟩, hq, hk, hC⟩ := increasing_direction F ha hb hne hi hg
  obtain ⟨w, hw⟩ := e.normalize_pair ha hb hne hta htb
  exact ⟨w.params, ⟨div_pos w.hr w.hs, div_pos hC (sq_pos_of_ne_zero w.B_ne), hq, hk⟩, hw⟩

theorem indefinite_one_chart {F : Field} {a b : Plane} (ha : a ∈ F.marks)
    (hb : b ∈ F.marks) (hne : a ≠ b) (hta : F.trace a ≠ 0) (htb : F.trace b ≠ 0)
    (hi : F.indefinite) (hg : F.discT < 0) :
    ∃ p : Params, p.oneDirection ∧ Nonempty (ChartPair F a b p) := by
  obtain ⟨c, ⟨e⟩⟩ := Horizontal.scalar_exists F ha hb hne
  obtain ⟨w, hw⟩ := e.normalize_pair ha hb hne hta htb
  have ht := e.disc_neg hg
  have hn : c.q ≠ -(1/2) := by intro hh; apply w.P_ne; linarith
  exact ⟨w.params, ⟨div_pos w.hr w.hs, c.one_indefinite ht (e.indefinite hi), hn, w.one_angle ht⟩, hw⟩

end
end FourCycles
