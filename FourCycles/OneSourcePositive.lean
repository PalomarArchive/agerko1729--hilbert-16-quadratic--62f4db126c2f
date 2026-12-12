module

public import FourCycles.OneMark

@[expose] public section

/-!
# Restoring sign throughout the exterior (§7.2)

A nonpositive force value could occur only before the height
F(A). The left projection of every match would then end below
that height. On the corresponding right projection the slope
exceeds γ. The ordinary duration comparison would force a
singleton nest.
-/

namespace FourCycles.Source
open Saddle Set
noncomputable section
variable {p : Params} {b : Positive.Profile}

theorem left_above (_hp : p.saddleRange) (h : Positive.Represents p b) (hd : 0 < b.d)
    {x : ℝ} (hx : 0 < x) (hx' : x < p.A) : -p.γ*F p x < W p x := by
  have hρ : p.A < b.ρ := h.A ▸ sub_pos.mp hd
  rw [One.represented_force h hx hx'.ne]
  apply lt_add_of_pos_right
  have hj : 0 < J p x := div_pos (S_pos p hx) (by positivity)
  have hQ : 0 < b.Q x := by
    rw [Positive.Profile.Q,h.A]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (hx'.trans hρ)) (sub_neg.mpr hx')
  exact mul_pos b.u_pos (mul_pos (mul_pos hj (add_pos hx b.S_pos)) hQ)

theorem right_early (hp : p.saddleRange) (h : Positive.Represents p b)
    (d : One.SourceBounds p b) (hd : 0 < b.d)
    {x : ℝ} (hx : p.A < x) (ht : height p x ≤ F p p.A) : p.γ < Saddle.slope p x := by
  obtain ⟨a,z⟩ := Right.exists_model hp d h hd
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : x ≤ a.B := by
    by_contra! hi
    have hv := One.F_after hp hq hk (z.m ▸ a.bounds.low.trans hi)
    rw [height_eq p (by linarith)] at ht
    linarith only [ht,hv]
  rw [z.slope_eq hp h hx]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos b.u_pos hk)
    (a.slope_outside (z.A.trans_lt hx) (Right.excess_pos d h hd) (.inl hm)))

theorem left_positive (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) {x : ℝ} (hx : 0 < x) (hx' : x < p.A) :
    0 < W p x := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hq' : -1 < p.q := by linarith only [hq]
  have hγ := (gamma_small hq hk).1
  have ha := (One.shift_residue h hd).le
  by_contra! hv
  have hF := pos_of_mul_neg_right ((left_above hp h hd hx hx').trans_le hv) (neg_neg_of_pos hγ).le
  have ht : height p x < F p p.A := by
    rw [height_eq p (by linarith)]; exact sub_lt_self _ hF
  apply hn
  apply hr.of_duration
  right
  intro z
  have hz : z.i.h < height p x := by
    by_contra! hs
    have hj : height p x ∈ Ioc 0 z.i.h := ⟨height_pos p hp hx hx'.ne,hs⟩
    obtain ⟨hl,hA,he⟩ := z.left _ hj
    have he' := (height_anti p hp).injOn ⟨hl,hA.le⟩ ⟨hx,hx'.le⟩ he
    have hu := z.restoring_left ha _ hj
    rw [he'] at hu
    exact hu.not_ge hv
  have hs : Excursion.Slopes z.i z.e := by
    refine ⟨z.restoring_left ha,fun _ hd => (One.left_regular hp hq' z hd).differentiableAt,
      fun _ hd => (One.right_regular hp hq' z hd).differentiableAt,?_⟩
    intro s hs t hi hst _
    obtain ⟨hl,hA,he⟩ := z.left t hi
    obtain ⟨hu,hw⟩ := z.right s hs
    rw [(One.left_regular hp hq' z hi).deriv,(One.right_regular hp hq' z hs).deriv]
    have hlt := (left_conditions hp d h hd hi.1).2.1
    rw [(left_reading hp h hi.1).deriv,← he,left_inv p hp hl hA.le] at hlt
    exact hlt.trans (right_early hp h d hd hu (hw.le.trans (hst.trans (hi.2.trans (hz.trans ht).le))))
  exact hs.duration_order z.common.symm

theorem restoring (hp : p.saddleRange) (d : One.SourceBounds p b)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) : ∀ x ∈ Ioc 0 p.A, 0 < p.R x := by
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · rw [he]
    have ht := One.shift_residue h hd
    rw [Params.α,div_lt_iff₀ (show 0 < 1+p.A by linarith only [hp.1])] at ht
    linarith only [ht]
  have hz := left_positive hp d h hd hr hn hx.1 he
  have hu : (x-p.A)*(1+x)<0 := mul_neg_of_neg_of_pos (sub_neg.mpr he) (by linarith only [hx.1])
  rw [W,lt_div_iff_of_neg hu,zero_mul] at hz
  exact pos_of_mul_neg_right hz (neg_neg_of_pos (S_pos p hx.1)).le

end
end FourCycles.Source
