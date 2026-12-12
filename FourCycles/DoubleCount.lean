module

public import FourCycles.SmallLower
public import FourCycles.LowerRepels
public import FourCycles.RootCharts

@[expose] public section

/-!
# Two positive damping roots in every reduced chart (§§6 and 7.3)

The local multiplier signs and neutral curvature estimates give
a bound of two cycles in a strong nest. Rotation and radial
contraction are carried out in the quadratic family itself.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams

theorem small_signs : SmallSigns := by
  intro p z a he ha r hr hh hn
  obtain ⟨_,g,hc,hg⟩ := graph_of_hit z.hp he ha hr hh
  have ht : g.exponent = 0 := Real.exp_injective (hg.symm.trans (hn.trans Real.exp_zero.symm))
  constructor
  · intro hm
    rcases lt_or_ge p.U 0 with hu | hu
    · obtain ⟨hv,hd⟩ := g.small_upper_required z.hp z.hq z.hQ hm hu
      obtain ⟨d⟩ := p.high_ray_data z.hp he hm.1 (.inr hu.le) hr hh
      exact z.upper_source d ha hu hv hd hn
    rcases lt_or_ge p.V 0 with hv | hv
    · obtain ⟨hu,hd⟩ := g.small_lower_required z.hp z.hQ hm hv
      obtain ⟨d⟩ := p.low_ray_data z.hp he ha hm.2 hv.le hr hh
      exact z.lower_source d he hm.1 hu hv hd hn
    exact ((g.small_positive_attracts z.hp z.hq z.hQ z.hL hm.2.le hu hv).ne ht).elim
  intro hm
  rcases le_or_gt p.U 0 with hu | hu
  · obtain ⟨c,h⟩ := g.high_active z.hp.1 hm
    have hv := g.V_neg z.hp.1 (h.bot.trans_lt h.start).le hm
    exact ((g.small_high_repels z.hp z.hq z.hQ z.hL (z.hp.1.trans hm) hu hv.le).ne' ht).elim
  obtain ⟨hv,hd,hb⟩ := g.small_sink_required hc z hm hu
  obtain ⟨d⟩ := p.ray_data z.hp he hm hr hh
  exact z.upper_sink d he hm hb hv hd hn

theorem small_positive_count (p : DoubleParams) (hp : p.regular) (hq : -(1/2)<p.q)
    (hQ : p.q<0) (hL : 0<p.L) {a : Plane} (ha : 0<a.2) : (p.field.nest a).encard ≤ 2 := by
  let z : p.SmallRegion := ⟨hp,hq,hQ,hL⟩
  exact z.bound small_signs ha

theorem reduced_count (p : DoubleParams) (hp : p.reduced) {a : Plane}
    (ha : 0<a.2) (ht : p.field.trace a ≠ 0) : (p.field.nest a).encard ≤ 2 := by
  obtain ⟨hK,hq,hN,hP,hp,h⟩ := hp
  have hr : p.regular := ⟨hK,hq,hP,hN,hp⟩
  rcases lt_or_gt_of_ne hq with hQ | hQ
  · rcases h with hl | ⟨hq,_,hl⟩
    · exact p.all_negative_count hr hQ hl ha
    exact p.small_positive_count hr hq hQ hl ha
  rcases lt_or_gt_of_ne hP with h₁ | h₁
  · exact p.positive_count hr hQ h₁ ha ht
  exact p.large_count hr h₁ (h.resolve_right (fun hb => hb.2.1.not_gt h₁)) ha ht

theorem reduced_not_upperFour (p : DoubleParams) (hp : p.reduced) : ¬p.field.upperFour := by
  rintro ⟨a,ha,hs,h⟩
  have hn := h.trans ((p.field.hyperbolic_count a).trans (p.reduced_count hp ha hs))
  norm_num at hn

end FourCycles.DoubleParams
