module

public import FourCycles.ShiftedForce

@[expose] public section

/-!
# Exterior inequalities throughout the section slide

Slopes are unchanged in the rescaled height units. Their
first and second height derivatives acquire positive factors.
-/

namespace FourCycles.Source.Shift
open Set Filter Saddle Response Cubic.Ordinary
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {s x : ℝ}

theorem rising (hp : p.saddleRange) (h : Positive.Represents p b) (d : One.SourceBounds p b)
    (hd : 0 < b.d) (hs : s ∈ Ioc 0 p.A) (hx : 0 < x) :
    0 < deriv (deriv (force p s)) x := by
  have hz := (left_conditions hp d h hd (position_pos hp hs hx)).2.2.1
  have hu := (differentiableAt_of_deriv_ne_zero hz.ne').hasDerivAt.comp x (position_d p s x)
  have he : deriv (force p s) =ᶠ[𝓝 x] deriv (leftForce p) ∘ position p s := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (force_d hp h hs hy).deriv
  rw [he.deriv_eq,hu.deriv]
  exact mul_pos hz (one_div_pos.mpr (scale_pos hs.1))

theorem bending (hp : p.saddleRange) (h : Positive.Represents p b) (d : One.SourceBounds p b)
    (hd : 0 < b.d) (hs : s ∈ Ioc 0 p.A) (hx : 0 < x) :
    iteratedDeriv 2 (power (force p s)) x < 0 := by
  let f := power (leftForce p)
  have hγ := (gamma_small (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))).2
  have hf {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ f t := by
    obtain ⟨_,hlo,hhi,_⟩ := left_conditions hp d h hd ht
    exact ((differentiableAt_of_deriv_ne_zero hhi.ne').const_sub (2/9)).rpow_const
      (.inl (sub_pos.mpr (hlo.trans hγ)).ne')
  have hz : iteratedDeriv 2 f (position p s x) < 0 :=
    (left_conditions hp d h hd (position_pos hp hs hx)).2.2.2 _ hγ.le
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one] at hz ⊢
  have he : deriv (power (force p s)) =ᶠ[𝓝 x]
      fun y => deriv f (position p s y)*(1/scale p s) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hh : power (force p s) =ᶠ[𝓝 y] f ∘ position p s := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      rw [power,(force_d hp h hs ht).deriv]
      rfl
    rw [hh.deriv_eq,((hf (position_pos hp hs hy)).hasDerivAt.comp y (position_d p s y)).deriv]
  have hu := ((differentiableAt_of_deriv_ne_zero hz.ne).hasDerivAt.comp x (position_d p s x)).mul_const
    (1/scale p s)
  rw [(hu.congr_of_eventuallyEq he).deriv]
  have hv := one_div_pos.mpr (scale_pos (p := p) hs.1)
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hz hv) hv

variable {M τ : ℝ → ℝ} {E a r : ℝ}

theorem exterior (u : (side p s).Data M τ E a) (hp : p.saddleRange) (h : Positive.Represents p b)
    (d : One.SourceBounds p b) (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (hs' : 0 < s)
    (ha : a < 1) (hr : r=τ E) : Exterior (profile u hp h hs ha hr).toWave p.γ := by
  have ht : s ∈ Ioc 0 p.A := ⟨hs',hs.2⟩
  refine ⟨(gamma_small (h.q ▸ b.q_pos) (sub_pos.mpr (h.q ▸ b.q_lt))).2.le,?_,?_,?_⟩
  · intro x hx
    change deriv (force p s) x < p.γ
    rw [(force_d hp h ht hx.1).deriv]
    exact (left_conditions hp d h hd (position_pos hp ht hx.1)).2.1
  · intro x hx
    exact rising hp h d hd ht hx.1
  intro x hx
  exact bending hp h d hd ht hx.1

theorem positive (hp : p.saddleRange) (h : Positive.Represents p b)
    (hz : ∀ y ∈ Ioc 0 p.A, 0 < p.R y) (hs : s ∈ Icc 0 p.A) (hx : 0 < x) :
    0 < force p s x := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  rcases hs.1.eq_or_lt with he|he
  · rw [←he,force,ite_eq_left rfl]
    have hγ := (gamma_small hq hk).1
    have ha := hp.1
    positivity
  rw [force,ite_eq_right he.ne',leftForce,Function.comp_apply]
  apply mul_pos (scale_pos he)
  obtain ⟨hl,hl',_⟩ := all_left hp hq hk (position_pos hp ⟨he,hs.2⟩ hx)
  exact div_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hl)) (hz _ ⟨hl,hl'.le⟩))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hl') (by linarith only [hl]))

theorem affine_inputs (u : (side p 0).Data M τ E a) (hp : p.saddleRange)
    (h : Positive.Represents p b) (ha : a < 1) {t : ℝ} (ht : t ∈ Ioo 0 (τ E)) :
    u.curve.input t=p.γ := by
  let z := profile u hp h ⟨le_rfl,hp.1.le⟩ ha rfl
  change z.input t=p.γ
  rw [z.value t ht]
  exact (affine p _).deriv

end
end FourCycles.Source.Shift
