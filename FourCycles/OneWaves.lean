module

public import FourCycles.RightInterval
public import FourCycles.SourceWaves
public import FourCycles.CubicShape

@[expose] public section

/-! # The two ordinary slope criteria for source passages (§7.2) -/

namespace FourCycles.Source
open Saddle Set Filter Cubic.Ordinary Response.Order
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {r : ℝ}

theorem left_reading (hp : p.saddleRange) (h : Positive.Represents p b)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (leftForce p) (Saddle.slope p (left p t)) t := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  obtain ⟨hl,hl',_,hd⟩ := all_left hp hq hk ht
  have hv := (One.W_regular hp (by linarith) hl hl'.ne).comp t hd
  rwa [mul_inv_cancel_right₀ (heightD_left p hl hl').ne] at hv

theorem right_reading (hp : p.saddleRange) (h : Positive.Represents p b)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (rightForce p) (Saddle.slope p (right p t)) t := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  obtain ⟨hr,_,hd⟩ := all_right hp hq hk ht
  have hv := (One.W_regular hp (by linarith) (hp.1.trans hr) hr.ne').comp t hd
  rwa [mul_inv_cancel_right₀ (heightD_right p (hp.1.trans hr) hr).ne'] at hv

theorem exterior (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) {e : Wave r}
    (hw : e.W=leftForce p) (hs : e.S=Saddle.slope p ∘ left p) :
    Exterior e p.γ := by
  have hγ := (gamma_small (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))).2
  have hh {t : ℝ} (ht : 0 < t) : e.S t=deriv (leftForce p) t := by
    rw [hs,Function.comp_apply,(left_reading hp h ht).deriv]
  refine ⟨hγ.le,?_,?_,?_⟩
  · intro x hx
    rw [hh hx.1]
    exact (left_conditions hp d h hd hx.1).2.1
  · intro x hx
    have hv : e.S =ᶠ[𝓝 x] deriv (leftForce p) := by
      filter_upwards [eventually_gt_nhds hx.1] with y hy
      exact hh hy
    rw [hv.deriv_eq]
    exact (left_conditions hp d h hd hx.1).2.2.1
  intro x hx
  rw [hw]
  exact (left_conditions hp d h hd hx.1).2.2.2 _ hγ.le

theorem interior (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) (v : Right.Interval p) {i : Wave r}
    (hw : i.W=rightForce p) (hs : i.S=Saddle.slope p ∘ right p) :
    Interior i p.γ v.low v.turn := by
  obtain ⟨a,z⟩ := Right.exists_model hp d h hd
  have hh {t : ℝ} (ht : 0 < t) : i.S t=deriv (rightForce p) t := by
    rw [hs,Function.comp_apply,(right_reading hp h ht).deriv]
  refine ⟨v.pos,v.before.le,?_,?_,?_,?_,?_,?_⟩
  · intro t ht hu
    rw [hh ht.1]
    exact v.floor t ⟨ht.1,hu⟩
  · intro _
    rw [hh v.pos,v.first]
  · intro t ht
    have hv : i.S =ᶠ[𝓝 t] deriv (rightForce p) := by
      filter_upwards [eventually_gt_nhds ht.1] with y hy
      exact hh hy
    exact ((z.second hp h ht.1).congr_of_eventuallyEq hv).continuousAt.continuousWithinAt
  · intro x hx y hy hxy
    have ht := v.pos.trans_le hx.1
    rw [hh ht,hh (ht.trans hxy)]
    exact v.falling ⟨hx.1,hx.2.trans (min_le_left _ _)⟩ ⟨hy.1,hy.2.trans (min_le_left _ _)⟩ hxy
  · intro x hx y hy hxy
    have ht := (v.pos.trans v.before).trans_le hx.1
    rw [hh ht,hh (ht.trans hxy)]
    exact v.rising hx.1 hy.1 hxy
  intro x hx hv
  rw [hh ((v.pos.trans v.before).trans hx.1)] at hv
  rw [hw]
  exact v.convex x hx.1.le hv

end
end FourCycles.Source
