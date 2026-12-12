module

public import FourCycles.PositiveRotation
public import FourCycles.MiddleFlight

@[expose] public section

/-!
# Completion of the upper primary comparison

Above the larger damping root the ordinary response belongs to
the marked flight. The opposite flight may cross or touch the
lower root. In both cases the comparison gives strictly negative
curvature in outward ray coordinates at every neutral return.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

private theorem first_signed {r b : ℝ} (q : Response.Order.Signed b) (p : Response.Order.Varying r)
    (hr : 0 < r) (h : r = b) (hi : PrimaryInput r p.input q.input) (hz : p.z r = q.z r) :
    q.T r < p.T r := by
  subst b
  exact q.first_variation p hr hi hz

theorem crossed_neutral : CrossedNeutral := by
  intro p m r H hp d hm hK _ hw hs hcurv hn
  let v := d.middle hm hK hs hw hn
  have heq := d.duration hn
  have sub : Ioo 0 d.time ⊆ Ioo 0 (Return.EnergyArc.loss d.s.o d.v.E) := by rw [heq]
  have hdec : StrictAntiOn v.X (Ioo 0 d.time) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun t ht => (v.X_deriv (sub ht)).continuousAt.continuousWithinAt)
    intro t ht
    have hh := sub (interior_subset ht)
    rw [(v.X_deriv hh).deriv]
    exact inv_lt_zero.mpr (v.rate_neg (v.X_interior hh))
  have hinc : StrictMonoOn (fun t => p.K-v.X t) (Ioo 0 d.time) :=
    fun _ hs _ ht hst => sub_lt_sub_left (hdec hs ht hst) _
  have hi : PrimaryInput d.time d.i.curve.input v.curve.input :=
    hcurv.inputs d.marked_decreasing hinc d.marked_input
      (fun t ht => ⟨d.middle_row v (sub ht),d.middle_input v (sub ht)⟩)
  have ht := first_signed v.curve d.i.curve d.i.v.duration_pos heq hi (d.middle_match v hn).symm
  obtain ⟨k,hk,hder⟩ := d.middle_curvature v hn
  rw [hder]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr ht)

theorem primary_neutral : PrimaryNeutral := primary_of_crossed crossed_neutral

theorem small_negative : Perko.SmallNegative :=
  small_negative_of_primary (primary_of_neutral primary_neutral)

/-- The auxiliary Perko bound. Every forward-bounded field has at most two limit cycles. -/
theorem perko_bound : Perko.PerkoBound := perko_of_neutral primary_neutral

/-- The positive index and negative corrected coefficient case of §6. -/
theorem positive_negative {p : DoubleParams} {m : Plane} (hp : p.regular)
    (hq : 0 < p.q) (hQ : p.q < 1) (hl : p.L ≤ 0) (hm : 0 < m.2) (hs : p.field.trace m ≠ 0) :
    (p.field.nest m).encard ≤ 2 :=
  positive_negative_of_crossed crossed_neutral hp hq hQ hl hm hs

end FourCycles.DoubleParams
