module

public import FourCycles.BelowNegative
public import FourCycles.BelowLink

@[expose] public section

/-!
# Neutral returns below two positive damping roots (§6.3)

The curvature test is unconditional in q>1, L>0 and V≥0.
The disk forces strict positivity of V and determines which
comparison of regular slopes applies.
-/

namespace FourCycles.DoubleParams
open Return
noncomputable section

theorem below_neutral {p : DoubleParams} {m : Plane} {r : ℝ} (hp : p.regular)
    (hq : 1 < p.q) (hL : 0 < p.L) (hV : 0 ≤ p.V)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hK : m.2 < 1) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) : iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨d⟩ := p.below_data hp hm hy hK hr hf
  have h := d.graph.below_ratio hp hq hL hV hK
  have hv := (mul_pos_of_neg_of_neg (neg_neg_of_pos (zero_lt_one.trans hp.1)) d.residue).trans h
  rcases le_or_gt 0 (Below.J p) with hj | hj
  · exact d.nonnegative_neutral hq hL hv hj hn
  have hc := (Below.necessary p hp hq hv d.graph hK).resolve_left hj.not_gt
  exact d.ordered_neutral hq hL hv hn (fun _ _ b _ ht => b.negative_order hj hc ht)

end
end FourCycles.DoubleParams
