module

public import FourCycles.BelowWeak
public import FourCycles.LowRestricted

@[expose] public section

/-!
# The low-side bound for index between one and two

A quadratic radial deformation replaces the two-piece force
variation in this range. All possible intermediate neutral
returns have negative curvature and at weak trace all cycles
are attracting.
-/

open Set
namespace FourCycles.DoubleParams
noncomputable section
variable {p : DoubleParams} {m : Plane}

theorem Below.Weak.attracts (h : Below.Weak p) (g : Graph p 1) : g.exponent < 0 := by
  refine g.exponent_neg h.hp.1 ?_ (fun _ u => h.high u)
  intro t ht
  refine ht.restricted_of_weak h.hp h.initial ?_
  intro z hz u hu hf hd
  obtain ⟨h₁,h₂⟩ := h.comparison ⟨g.lp.trans hz.1,hz.2⟩ ⟨hu.1,hu.2.trans_le ht.cap⟩ hf hd
  exact ⟨h₁,fun x hx => h₂ x ⟨hx.1,hx.2.trans_le ht.cap⟩⟩

theorem Below.small_hit (hp : p.regular) (hq : 1 < p.q) (hQ : p.q ≤ 2)
    (hL : 0 < p.L) (hv : 0 ≤ p.V) : HitTest p := by
  intro m he hy hm x hx hh hn
  obtain ⟨_,g,_,hd⟩ := graph_of_hit hp he hy hx hh
  have ht : m.2 < 1 := by
    refine hm.lt_of_ne fun h => ?_
    have hb : ∀ {s : ℝ}, s = 1 → ∀ g : Graph p s, g.exponent < 0 := by
      rintro _ rfl v
      exact (weak_setup hp hq hL hv hQ v).attracts v
    exact hn.not_gt (hd.trans_lt (Real.exp_lt_one_iff.mpr (hb h g)))
  refine ⟨ht,fun hf => ?_⟩
  obtain ⟨d⟩ := p.below_data hp he hy ht hx hh
  have hr := d.graph.below_ratio hp hq hL hv ht
  have hv' := (mul_pos_of_neg_of_neg (neg_neg_of_pos (zero_lt_one.trans hp.1)) d.residue).trans hr
  exact d.small_neutral hq hQ hL hv' hf

theorem below_small (hp : p.regular) (hq : 1 < p.q) (hQ : p.q ≤ 2) (hL : 0 < p.L)
    (hv : 0 ≤ p.V) (hy : 0 < m.2) (hm : m.2 < 1) : (p.field.nest m).encard ≤ 2 := by
  apply Below.admissible_count hp hq hL hv hy hm
  intro v hv' h₁ h₂ hv
  exact Below.small_hit hv' (h₁.symm ▸ hq) (h₁.symm ▸ hQ) (h₂.symm ▸ hL) hv

end
end FourCycles.DoubleParams
