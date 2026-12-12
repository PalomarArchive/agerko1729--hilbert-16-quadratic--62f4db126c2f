module

public import FourCycles.SwingProfile

@[expose] public section

/-!
# Neutral matches on a deformed launch strip

Both ordinary and folded interior passages are compared in
the exterior clock. Energy maps used here come from the
analytic mechanical flow.
-/

open Set Filter
open scoped ContDiff Topology
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting Response

variable {p : DoubleParams} {A B x D E H K : ℝ} {f g : ℝ → ℝ}

theorem before (hp : p.regular) (hx : x ∈ Ioo 0 (p.K-1)) : 0 < (right p).a x := by
  rw [right,BelowData.wing_a hp hx.1.le]
  exact neg_pos.mpr (p.Fd_neg (by linarith only [hx.1]) (p.A_middle (by constructor <;> linarith only [hx.1,hx.2])))

theorem beyond (hp : p.regular) (hx : p.K-1 < x) : (right p).a x < 0 := by
  have hh := (sub_pos.mpr hp.1).trans hx
  rw [right,BelowData.wing_a hp hh.le]
  exact neg_neg_of_pos ((p.Fd_sign hp (add_pos zero_lt_one hh)).1 (.inr (by linarith only [hx])))

/-- The upper part of an interior return has negative signed damping. -/
structure Tail (p : DoubleParams) (B : ℝ) (g : ℝ → ℝ) : Prop where
  hp : p.regular
  sign : ∀ x ∈ Icc 0 B, g x < 0
  slope : ∀ x ∈ Ioo (p.K-1) B, discriminant (right p).a g x < 0
  smooth : ∀ x ∈ Icc 0 B, ContDiffAt ℝ ω g x

theorem right_smooth (p : DoubleParams) (hx : 0 ≤ x) :
    ContDiffAt ℝ ω (right p).a x ∧ ContDiffAt ℝ ω (right p).b x := by
  have h : 0 < (right p).y x := by rw [right,BelowData.wing_y]; linarith only [hx]
  exact ⟨(right p).smooth_a h,(right p).smooth_b h⟩

namespace Tail
variable (w : Tail p B g) (v : Swing (right p).a g E H) (hv : v.h ≤ B)
include w

theorem strip : Shooting.Strip (right p).a (fun _ => g) 0 B :=
  ⟨fun _ _ => Smooth.const (fun _ hx => (right_smooth p hx.1).1) w.smooth,
    fun _ _ => Signs.negative (fun _ hx => w.sign _ (Ioc_subset_Icc_self hx))⟩

theorem fold (q : Data (right p).a g E D (fun _ => True)) (hq : D ≤ B)
    (hl : p.K-1 ≤ D) : Trial.Fold q.v (p.K-1) := by
  have hm := sub_pos.mpr w.hp.1
  have hh := q.height.le.trans hq
  refine ⟨hm,hl.trans_eq q.height.symm,?_,?_,?_,?_,?_,?_,q.stop,q.simple⟩
  · rw [q.drag,right,BelowData.wing_a w.hp hm.le,show 1+(p.K-1) = p.K by ring]
    simp [Fd,DoubleParams.A]
  · rw [q.drag]; exact BelowData.wing_root w.hp
  · rw [q.drag]; exact fun _ h => before w.hp h
  · rw [q.drag]; exact fun _ h => beyond w.hp h.1
  · rw [q.drag,q.force]; exact fun _ h => w.slope _ (Ioo_subset_Ioo_right hh h)
  · rw [q.force]; exact fun _ h => w.sign _ (Icc_subset_Icc_right hh h)

include v hv in
theorem regular : ContDiffAt ℝ ω (output (right p).a g) E :=
  (v.regular (fun _ hx => (right_smooth p hx.1).1) (fun _ hx => w.smooth _ (Icc_subset_Icc_right hv hx))).1

include hv in
theorem measured {T : ℝ → Prop} (ht : ∀ x ∈ Ioc 0 v.h, T ((right p).a x)) :
    Nonempty (Data (right p).a g E v.h T) :=
  v.measured (fun _ hx => (right_smooth p hx.1).1) (fun _ hx => w.smooth _ (Icc_subset_Icc_right hv hx)) ht

include v hv in
theorem equal_speeds (he : output (right p).a g E = E) : 1 < deriv (output (right p).a g) E := by
  rcases lt_or_ge v.h (p.K-1) with h | h
  · obtain ⟨q⟩ := w.measured v hv (T := fun t => 0 < t) (fun _ hx => before w.hp ⟨hx.1,hx.2.trans_lt h⟩)
    exact (q.v.energy_bounds.2.ne he).elim
  obtain ⟨q⟩ := w.measured v hv (T := fun _ => True) (fun _ _ => trivial)
  have ht := (w.fold q hv h).equal_speeds he
  rw [q.v.multiplier.eq_of_nhds]
  exact Real.one_lt_exp_iff.mpr (neg_pos.mpr ht)

end Tail

private theorem ovariation {r b : ℝ} (p : Order.Varying r) (q : Order.Varying b) (hr : 0 < r)
    (h : r = b) (hu : p.Upward) (hz : ∀ t ∈ Ioo 0 r, p.z t < q.z t) :
    q.T r < p.T r := by
  subst b
  obtain ⟨t,ht⟩ := exists_between hr
  exact (p.first_variation q hu (right_mem_Ioc.mpr hr) (fun t ht => (hz t ht).le)).2 ⟨t,ht,hz t ht⟩

private theorem ivariation {r b : ℝ} (p : Order.Varying r) (q : Order.Signed b) (hr : 0 < r)
    (h : r = b) (hu : p.Upward) (hz : ∀ t ∈ Ioo 0 r, p.z t < q.z t) :
    q.T r < p.T r := by
  subst b
  exact q.of_order p hr hu (fun t ht => (hz t ht).le)

namespace Landscape
variable {bad : Set ℝ} (z : Landscape p A B f g bad) (w : Tail p B g)
  (v : Swing (right p).a g E H) (hv : v.h ≤ B) (q : Data (left p).a f E D) (hq : D ≤ A)

include z w v hv q hq in
theorem clock_order (ht : Shooting.clock (left p).a f E = Shooting.clock (right p).a g E)
    (he : output (left p).a f E = output (right p).a g E) :
    deriv (Shooting.clock (right p).a g) E < deriv (Shooting.clock (left p).a f) E := by
  let r := Shooting.clock (left p).a f E
  let k := Response.Q r (Real.sqrt (2*E)) (Real.sqrt (2*output (left p).a f E))
  have hk : 0 < k := Q_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two q.v.energy_bounds.1))
    (Real.sqrt_lt_sqrt (mul_pos zero_lt_two q.v.energy_bounds.1).le
      (mul_lt_mul_of_pos_left q.v.energy_bounds.2 zero_lt_two))
  have h₁ : q.curve.T r = deriv (Shooting.clock (left p).a f) E / k := q.v.data.2.1
  have h₂ (T : ℝ → ℝ) (heq : T (Shooting.clock (right p).a g E) =
      deriv (Shooting.clock (right p).a g) E /
        Q (Shooting.clock (right p).a g E) (Real.sqrt (2*E)) (Real.sqrt (2*output (right p).a g E)))
      (hlt : T r < q.curve.T r) : deriv (Shooting.clock (right p).a g) E < deriv (Shooting.clock (left p).a f) E := by
    rw [←ht,←he] at heq
    exact (div_lt_div_iff_of_pos_right hk).mp (heq.symm.trans_lt (hlt.trans_eq h₁))
  have hu := z.upward q hq
  rcases lt_or_ge v.h (p.K-1) with h | h
  · obtain ⟨s⟩ := w.measured v hv (T := fun t => 0 < t) (fun _ hx => before w.hp ⟨hx.1,hx.2.trans_lt h⟩)
    apply h₂ s.curve.T s.v.data.2.1
    apply ovariation q.curve s.curve q.v.duration_pos ht hu
    intro t htime
    exact z.ratio q hq s.v.window (s.height.le.trans hv) (s.height.le.trans h.le) s.drag s.force ht he htime
  obtain ⟨s⟩ := w.measured v hv (T := fun _ => True) (fun _ _ => trivial)
  obtain ⟨u⟩ := (w.fold s hv h).segment (q.v.duration_pos.trans_eq ht)
  apply h₂ u.curve.T u.data.2.1
  apply ivariation q.curve u.curve q.v.duration_pos ht hu
  intro t htime
  exact z.ratio q hq u.window (u.window_le.trans (h.trans hv)) u.window_le s.drag s.force ht he htime

include z w v hv in
theorem bend (t : Swing (left p).a f E H) (hh : t.h ≤ A) (hf : ∀ x ∈ Icc 0 t.h, ContDiffAt ℝ ω f x)
    (hd : deriv (output (right p).a g - output (left p).a f) E = 0) :
    0 < deriv (deriv (output (right p).a g-output (left p).a f)) E := by
  have ha (x : ℝ) (hx : x ∈ Icc 0 t.h) : ContDiffAt ℝ ω (left p).a x := by
    apply (left p).smooth_a
    rw [left_y]; exact sub_pos.mpr ((hx.2.trans hh).trans_lt z.narrow)
  have hb (x : ℝ) (hx : x ∈ Icc 0 v.h) := (right_smooth p hx.1).1
  have hg (x : ℝ) (hx : x ∈ Icc 0 v.h) := w.smooth _ (Icc_subset_Icc_right hv hx)
  have hi := (v.regular hb hg).1
  have he := (t.regular ha hf).1
  rw [deriv_sub (hi.differentiableAt (by simp)) (he.differentiableAt (by simp)),sub_eq_zero] at hd
  obtain ⟨q⟩ := t.measured (test := fun t => 0 < t) ha hf
    (fun _ hx => left_pos w.hp ⟨hx.1,(hx.2.trans hh).trans_lt z.narrow⟩)
  have ht : Shooting.clock (left p).a f E = Shooting.clock (right p).a g E := by rw [Shooting.clock,Shooting.clock,hd]
  have hc := z.clock_order w v hv q hh ht (t.output.trans v.output.symm)
  have h₁ := (energy_derivatives ((v.clock_smooth hb hg).of_le le_top) (v.multiplier hb hg)).1
  have h₂ := (energy_derivatives q.v.duration q.v.multiplier).1
  have hh : 0 < iteratedDeriv 2 (output (right p).a g-output (left p).a f) E := by
    rw [iteratedDeriv_sub (n := 2) (hi.of_le le_top) (he.of_le le_top),h₁,h₂,hd]
    linarith only [mul_lt_mul_of_pos_left hc (t.slope ha hf)]
  rwa [iteratedDeriv_succ' (n := 1),iteratedDeriv_one] at hh

end Landscape

end
end FourCycles.DoubleParams.Below
