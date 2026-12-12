module

public import FourCycles.PerkoRetention
public import FourCycles.UpperChart
public import FourCycles.EqualMean

@[expose] public section

/-!
# The opposite-root half of the bounded-field count (§§7.1–7.2)

The only additional count needed for the bounded-field theorem
concerns two positive damping roots, after reflection.
-/

namespace FourCycles.Perko
open Set
noncomputable section
namespace Chart

theorem restricted_reflect {c : Chart} (hc : c.restricted) : c.reflect.restricted := by
  simpa only [restricted, reflect, neg_sq, neg_ne_zero] using hc

theorem restricted_upper {c : Chart} (hc : c.restricted) (hb : 0 < c.B*c.g)
    {a : Plane} (ha : a ∈ c.field.marks) (hy : 0 < a.2) :
    (c.field.nest a).encard ≤ 1 := by
  obtain ⟨hl,hu,ht,hB,hg⟩ := hc
  have hp : 0 < 1+2*c.q := by linarith
  have hm := mul_pos hp hb
  have hd : c.d^2+4*c.B*(1+2*c.q)*c.g ≠ 0 := by
    nlinarith only [hm,sq_nonneg c.d]
  rcases classify_roots ha hy hB (mul_ne_zero hp.ne' hg) hd with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · have ht' : c.field.discT < 0 := by
      rw [angular]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith)) (by linarith only [ht])
    have hw : w.params.oneDirection :=
      ⟨div_pos w.hr w.hs,.inl hu,by change c.q ≠ -(1/2); linarith,w.one_angle ht'⟩
    have hh : 0 < (w.change.map a).2 := by rw [w.ordinate]; exact div_pos hy w.hs
    rw [w.change.nest_count a]
    exact encard_le_one_iff_subsingleton.mpr
      (One.nest_oneDirection hw (Saddle.regular_nest (w.params.saddleRange_of_cases (.inr hw)) hh))
  have hw := mul_pos (mul_pos (sq_pos_of_ne_zero hB) w.hr) (w.hr.trans w.hrs)
  nlinarith only [hw,hm,congrArg (fun x => c.B*x) w.prod]

theorem restricted_opposite (c : Chart) (hc : c.restricted) (hb : 0 < c.B*c.g) (a : Plane) :
    (c.field.nest a).encard ≤ 1 := by
  rcases eq_empty_or_nonempty (c.field.nest a) with h | h
  · simp [h]
  obtain ⟨t,ht,_⟩ := mark_root h
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul ht.ne') with hn | hp
  · let e := c.reflectionChange
    have hy : 0 < (e.map a).2 := by
      change 0 < (0*a.1 + (-1)*a.2)+0
      linarith
    rw [e.nest_count a]
    apply restricted_upper (restricted_reflect hc) _ (e.mark h) hy
    simpa [reflect] using hb
  exact restricted_upper hc hb h hp

end Chart

theorem perko_bound_of_same
    (same : ∀ c : Chart, c.restricted → c.B*c.g < 0 → ∀ a, (c.field.nest a).encard ≤ 2) :
    PerkoBound :=
  perko_bound_of_counts retention_three ⟨Chart.restricted_opposite,same⟩

end
end FourCycles.Perko
