module

public import FourCycles.SimpleDamping
public import FourCycles.RootCharts
public import FourCycles.DoubleProfiles

@[expose] public section

/-! # Final scalar case for Perko's bounded-field theorem (§7.3) -/

namespace FourCycles.Perko
open Set
noncomputable section

def SmallNegative : Prop :=
  ∀ p : DoubleParams, p.regular → -(1/2) < p.q → p.q < 0 →
    p.L < -1/(4*(1+2*p.q)^2) → ∀ a : Plane, 0 < a.2 → (p.field.nest a).encard ≤ 2

namespace Chart

theorem restricted_same_upper (h : SmallNegative) {c : Chart}
    (hc : c.restricted) (hb : c.B*c.g < 0) {a : Plane} (ha : a ∈ c.field.marks)
    (hy : 0 < a.2) : (c.field.nest a).encard ≤ 2 := by
  obtain ⟨hl,hu,hgap,hB,hg⟩ := hc
  have hp : 0 < 1+2*c.q := by linarith
  have hd := (upper_disc ha hy hB).ne'
  rcases classify_roots ha hy hB (mul_ne_zero hp.ne' hg) hd with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · have h₁ := mul_pos (mul_pos (sq_pos_of_ne_zero hB) w.hs) w.hr
    nlinarith only [h₁,mul_neg_of_pos_of_neg hp hb,congrArg (fun x => c.B*x) w.prod]
  have hr : w.params.regular :=
    ⟨(lt_div_iff₀ w.hr).mpr (by simpa using w.hrs),hu.ne,
      (show c.q ≠ 1 by linarith),(show c.q ≠ -1 by linarith),hp.ne'⟩
  have ht : w.params.L < -1/(4*(1+2*c.q)^2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hB)).mp
    change c.gap < 0 at hgap
    linarith only [w.L_score,c.score_gap,mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hgap]
  rw [w.change.nest_count a]
  exact h w.params hr (by change -(1/2) < c.q; linarith) hu ht _ (by rw [w.ordinate]; exact div_pos hy w.hr)

theorem restricted_same (h : SmallNegative) (c : Chart) (hc : c.restricted)
    (hb : c.B*c.g < 0) (a : Plane) : (c.field.nest a).encard ≤ 2 := by
  rcases eq_empty_or_nonempty (c.field.nest a) with hm | hm
  · simp [hm]
  obtain ⟨t,ht,_⟩ := mark_root hm
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul ht.ne') with hn | hp
  · let e := c.reflectionChange
    have hy : 0 < (e.map a).2 := by change 0 < (0*a.1+(-1)*a.2)+0; linarith
    rw [e.nest_count a]
    apply restricted_same_upper h (restricted_reflect hc) _ (e.mark hm) hy
    simpa [reflect] using hb
  exact restricted_same_upper h hc hb hm hp

end Chart

theorem perko_bound_of_small_negative (h : SmallNegative) : PerkoBound :=
  perko_bound_of_same (Chart.restricted_same h)

end
end FourCycles.Perko
