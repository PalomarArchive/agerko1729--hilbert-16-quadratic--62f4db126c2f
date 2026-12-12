module

public import FourCycles.NestAnnulus
public import FourCycles.SaddleFlight
public import FourCycles.SaddleArcs
public import FourCycles.SaddleGap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Two regular passages at each zero of the annular return

Align the unit-damping excursion computation with the actual first-hit
period, even if the two constructions use different starting sections.
-/

namespace FourCycles.Saddle

open Set

noncomputable section

/-- The two-arc traversal has the minimal period. Both turns are distinct
and the height speed never vanishes between them. -/
theorem TwoArcs.period_eq {p : Params} {L : Loop p.field} (d : TwoArcs p L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) : d.c - d.a = L.T := by
  rcases lt_trichotomy (d.c - d.a) L.T with h | h | h
  · have hd : 0 < d.c - d.a := sub_pos.mpr (d.ab.trans d.bc)
    exact (hno _ ⟨hd, h⟩ (by simpa using d.periodic 0)).elim
  · exact h
  · have hlt : d.a + L.T < d.c := by linarith
    have he := L.per d.a
    rcases lt_trichotomy (d.a + L.T) d.b with hb | hb | hb
    · have hh := d.rising _ ⟨lt_add_of_pos_right _ L.pos, hb⟩
      rw [he, d.turn_a] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := d.straddle.1.trans d.straddle.2
      rw [← hb, he] at hh
      exact (lt_irrefl _ hh).elim
    · have hh := d.falling _ ⟨hb, hlt⟩
      rw [he, d.turn_a] at hh
      exact (lt_irrefl _ hh).elim

theorem TwoArcs.integral_eq {p : Params} {L : Loop p.field} (d : TwoArcs p L)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) :
    (∫ t in d.a..d.c, p.field.trace (L.z t)) = ∫ t in 0..L.T, p.field.trace (L.z t) := by
  have hp : Function.Periodic (fun t => p.field.trace (L.z t)) L.T :=
    fun t => congrArg p.field.trace (L.per t)
  have hh := hp.intervalIntegral_add_eq d.a 0
  have he : d.a + L.T = d.c := by linarith [d.period_eq hno]
  simpa only [he, zero_add] using hh

/-- One positive height suffices. A periodic orbit cannot cross the
one-way line at height zero. -/
theorem arcs_of_positive {p : Params} (hp : p.saddleRange) (L : Loop p.field)
    (hpos : ∃ t, 0 < (L.z t).2) : Nonempty (TwoArcs p L) := by
  apply upper_twoArcs L hp.1 hp.2.2.2
  rcases Perko.Chart.half_plane (c := chart p) L with h | h
  · exact h
  obtain ⟨t, ht⟩ := hpos
  exact ((h t).not_gt ht).elim

theorem arcs_of_nest {p : Params} {m : Plane} (hp : p.saddleRange) (hm : 0 < m.2)
    {Γ : Orbit} (hc : Γ ∈ p.field.nest m) :
    ∃ L : Loop p.field, range L.z = Γ ∧ Nonempty (TwoArcs p L) := by
  obtain ⟨z, hz, hmove, ⟨T, hT, hper⟩, heq⟩ := hc.1.1
  let L : Loop p.field := ⟨z, hz, hmove, T, hT, hper⟩
  have hs : Surrounds (range L.z) m := heq.symm ▸ hc.2.2
  obtain ⟨t, ht⟩ := (hor.surrounds_level hs).2
  simp only [Perko.Chart.height] at ht
  exact ⟨L, heq, arcs_of_positive hp L ⟨t, hm.trans ht⟩⟩

/-- At each zero of the *same* analytic displacement, an ordinary
pair of arcs gives the logarithmic derivative of the return. -/
theorem arcs_at_match {p : Params} {m : Plane} (hp : p.saddleRange) (hm : 0 < m.2)
    (A : Annulus p.field m) (heq : p.field.eval m = 0) {x : ℝ}
    (hx : x ∈ Icc A.a A.b) (hfix : rayReturn p.field m x = x) :
    ∃ L : Loop p.field, ∃ d : TwoArcs p L,
      deriv (rayReturn p.field m) x = Real.exp (∫ t in d.a..d.c, p.field.trace (L.z t)) := by
  obtain ⟨L, ⟨t, ht⟩, hno, hd⟩ := A.fixed_loop heq hx hfix
  have hpos : 0 < (L.z t).2 := by rw [ht]; simpa [launch] using hm
  obtain ⟨d⟩ := arcs_of_positive hp L ⟨t, hpos⟩
  exact ⟨L, d, by rw [d.integral_eq hno, hd]⟩

/-- The multiplier of an upper periodic orbit, computed from the
ordinary flights of a loop whose range is that very orbit. -/
theorem flights_of_return {p : Params} (hp : p.saddleRange) {Γ : Orbit}
    (hΓ : Γ ⊆ upperHalfPlane) {P : ℝ → ℝ} {r : ℝ} (hP : ReturnAt p.field Γ P r) :
    ∃ L : Loop p.field, range L.z = Γ ∧ ∃ d : TwoArcs p L,
      deriv P r = Real.exp ((d.paired hp).e.duration - (d.paired hp).i.duration) := by
  obtain ⟨T, hT, z, hz, hper, hΓ', hno, hd⟩ := hP.multiplier
  let L : Loop p.field := ⟨z, hz, ⟨T/2, 0, hno _ ⟨by linarith, by linarith⟩⟩, T, hT, hper⟩
  have hpos : 0 < (L.z 0).2 := hΓ (hΓ' ▸ mem_range_self (f := z) 0)
  obtain ⟨d⟩ := arcs_of_positive hp L ⟨0, hpos⟩
  refine ⟨L, hΓ', d, ?_⟩
  rw [d.paired_duration hp, d.integral_eq hno]
  exact hd

theorem neutral_of_contact {p : Params} (hp : p.saddleRange) {P : ℝ → ℝ} {r : ℝ}
    (hc : p.contactAt P r) : neutral p := by
  obtain ⟨_, Γ, _, _, hΓ, _, hP, hcontact⟩ := hc
  obtain ⟨L, _, d, hd⟩ := flights_of_return hp hΓ hP
  refine ⟨d.paired hp, sub_eq_zero.mp (Real.exp_injective ?_)⟩
  rw [← hd, hcontact.tangent, Real.exp_zero]

/-- The scalar displacement required in §11.6 is the physical forward
return minus the identity on a single section. -/
theorem between_of_annulus {p : Params} {m : Plane} (hp : p.saddleRange) (hm : 0 < m.2)
    (heq : p.field.eval m = 0) (A : Annulus p.field m) : Nonempty (Between p) := by
  let P := rayReturn p.field m
  have hc (x : ℝ) (hx : x ∈ Icc A.a A.b) : DifferentiableAt ℝ P x :=
    (A.regular heq hx).1.differentiableAt
  refine ⟨⟨A.a, A.b, P - id, A.ab, ?_, ?_, fun x hx => (hc x hx).sub differentiableAt_id, ?_⟩⟩
  · exact sub_eq_zero.mpr (A.endpoint (left_mem_Icc.mpr A.ab.le) A.left)
  · exact sub_eq_zero.mpr (A.endpoint (right_mem_Icc.mpr A.ab.le) A.right)
  · intro x hx hfix
    obtain ⟨L, d, hd⟩ := arcs_at_match hp hm A heq hx (sub_eq_zero.mp hfix)
    refine ⟨d.paired hp, ?_⟩
    rw [deriv_sub (hc x hx) differentiableAt_id, deriv_id, d.paired_duration hp, ← hd]

/-- The regular nest data used for counting in the saddle chart. No
isolation or genericity is required of additional matches between the
two selected cycles. -/
theorem regular_nest {p : Params} {m : Plane} (hp : p.saddleRange) (hm : 0 < m.2) :
    RegularNest p m := by
  constructor
  · intro Γ hΓ
    obtain ⟨L, _, ⟨d⟩⟩ := arcs_of_nest hp hm hΓ
    exact ⟨d.paired hp⟩
  · intro Γ hΓ Λ hΛ hn
    obtain ⟨A⟩ := nest_annulus (hor_T p) hΓ hΛ hn
    exact between_of_annulus hp hm hΓ.2.1 A

end
end FourCycles.Saddle
