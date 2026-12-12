module

public import FourCycles.JoinedView
public import FourCycles.InverseNeutral

@[expose] public section

/-!
# Curvature of the inverse gap at a joined match

The two energy derivatives are taken in the unmodified interior
label. Their ratio supplies the signed clock and their difference
of logarithmic derivatives supplies its first variation.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting

theorem Landscape.joined_bend {p : DoubleParams} {bad : Set ℝ} {A B E l L h : ℝ} {M N f g : ℝ → ℝ}
    (z : Landscape p A B f (paste l g (right p).b) bad)
    (w : Splice (right p).a (right p).b g M N E l L h)
    (hinit : w.Initial) (hh : h ≤ B) (hL : L ≤ p.K-1)
    (v : Swing (left p).a f (M E) (N E)) (hv : v.h ≤ A)
    (hf : ∀ x ∈ Icc 0 v.h, ContDiffAt ℝ ω f x) (hm : ContDiffAt ℝ ω M E) (hn : ContDiffAt ℝ ω N E)
    (hd : deriv (output (-(left p).a) f ∘ N-M) E = 0) :
    0 < deriv (deriv (output (-(left p).a) f ∘ N-M)) E := by
  have ha (x : ℝ) (hx : x ∈ Icc 0 v.h) : ContDiffAt ℝ ω (left p).a x := by
    apply (left p).smooth_a
    rw [left_y]; exact sub_pos.mpr ((hx.2.trans hv).trans_lt z.narrow)
  have h₀ := left_mem_Icc.mpr w.pos.le
  have hp := (w.u.dp h₀).trans_eq w.u.jets.1
  have hq := (w.v.dp h₀).trans_eq w.v.jets.1
  obtain ⟨ht,hbend⟩ := v.inverse_neutral ha hf hm hn hp hq hd
  obtain ⟨d⟩ := v.measured (test := fun t => 0 < t) ha hf
    (fun _ hx => left_pos z.range.hp ⟨hx.1,(hx.2.trans hv).trans_lt z.narrow⟩)
  let r := Shooting.clock (left p).a f (M E)
  have hr : w.t 0 = r := w.start.trans ht.symm
  obtain ⟨u⟩ := w.active hr d.v.duration_pos
  let i : View z u := ⟨hh,hL⟩
  have hc : Coupled (z.sample d hv) i.sample := by
    apply z.paired d hv i.sample (fun _ hx => i.rp hx) (fun _ hx => i.restoring hx)
    rw [v.output]
    exact i.launch
  have hz (t : ℝ) (ht : t ∈ Ioo 0 r) : d.curve.z t < u.ratio t := by
    have he : (z.sample d hv).obs.z t = d.curve.z t :=
      (z.projection d hv).g.ratio_eq rfl (Ioo_subset_Ioc_self ht)
    have hi : i.sample.obs.z t = u.ratio t := i.ratio (Ioo_subset_Ioc_self ht)
    rw [←he,←hi]
    exact z.test.2 _ _ hc _ ht
  have hv := u.first_variation d.curve (z.upward d hv) hinit hz
  have hpair := d.v.energy_bounds
  rw [v.output] at hpair
  let k := Real.exp (r/2)*(2*(M E-N E))
  have hk : 0 < k := mul_pos (Real.exp_pos _) (mul_pos zero_lt_two (sub_pos.mpr hpair.2))
  have hin : u.var r = w.diff 0*(k/deriv M E) := by
    rw [Splice.Active.var,Function.comp_apply,u.launch,w.T_norm (left_mem_Ico.mpr w.pos),
      Splice.normalize,Splice.loss,w.u.first,w.v.first,w.u.jets.1,hr]
  have hout : d.curve.T r = deriv (Shooting.clock (left p).a f) (M E)*k := by
    have he := d.v.data.2.1
    rw [v.output] at he
    change d.curve.T r = Response.T (Response.Q r (speed (M E)) (speed (N E))) _ at he
    rw [he,Response.T,Response.Q,speed_sq v.positive.1.le,speed_sq v.positive.2.le,neg_div,Real.exp_neg]
    unfold k
    have ht := sub_pos.mpr hpair.2
    field_simp
  rw [hin,hout,←mul_div_assoc,div_lt_iff₀ hp] at hv
  apply hbend
  rw [←w.diff_start]
  exact lt_of_mul_lt_mul_right (by rwa [mul_right_comm] at hv) hk.le

end
end FourCycles.DoubleParams.Below
