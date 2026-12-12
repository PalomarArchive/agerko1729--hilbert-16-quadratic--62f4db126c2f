module

public import FourCycles.CubicShortBounds

@[expose] public section

/-!
# The initial comparison at the singular turn

The clipped fit and measured second response have equal cubic
and quintic terms. This works even at the neutral turn slope,
where the fitted polynomial need not have a limiting scale.
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter
open scoped Topology

variable {z T G w A Gm : ℝ → ℝ} {ζ t : ℝ}

def normalized (s X Y Z H h J D : ℝ) :=
  (16*X^2*(4*D*Y^2-6*(h*(1+H)*X+H*J*(1+s*X^2)+s^2*J^2*X)) -
    96*(X^2+X/6+1/36)*Z - 4/9*X^2*(1+Y+Y^2)*(1+Y^3))/Y^6

theorem Fit.norm_eq (hm : Fit t (z t) (T t) (Gm t) (w t) (A t)) (ht : 0 < t) :
    u Gm t = normalized (sq t) (x w t) (y w t) (a w t) (H t (w t)) (h w t) (j w t)
      (forceTerm w T A t) := by
  have hp : 0 < 1-w t^2 := by nlinarith only [hm.positive,hm.upper]
  unfold u
  rw [hm.value,Moment.compact_response hm.positive hm.upper]
  change (16*(w t)^2/(1-(w t)^2)^4 *
    (4*A t*(3*J t (w t)+2*B t (w t) (T t)) -
      6*(H t (w t)^2*w t+H t (w t)*J t (w t)*(1+(w t)^2)+J t (w t)^2*w t)/(1-(w t)^2)^2) /
      t^3+4/9)/sq t = _
  unfold normalized forceTerm h j b a x y sq
  field_simp
  ring

theorem Matched.second (hm : Matched z T Gm w A) (hz : Close (a z) (fun _ => ζ))
    (hl : Close (l T) (fun _ => L ζ)) : Close (u Gm) (fun _ => U ζ) := by
  have Z := hm.ratio hz hl
  have X := x0 Z.left
  have Y := y0 X.left
  have H := H0 Z.left
  have h := h0 Z.left
  have J := J_fit Z
  have D := hm.force_term hz hl
  have s := Close.square
  have one := Close.const 1
  have v := (((h.mul (one.add H)).mul X).add ((H.mul J).mul (one.add (s.mul (X.pow 2))))).add
    (((s.pow 2).mul (J.pow 2)).mul X)
  have n := ((Close.const 16).mul (X.pow 2)).mul
    ((((Close.const 4).mul D).mul (Y.pow 2)).sub ((Close.const 6).mul v))
  have i := ((Close.const 96).mul
    (((X.pow 2).add (X.div (Close.const 6) (by norm_num))).add (Close.const (1/36)))).mul Z
  have k := ((((Close.const (4/9)).mul (X.pow 2)).mul ((one.add Y).add (Y.pow 2))).mul (one.add (Y.pow 3)))
  have g := ((n.sub i).sub k).div (Y.pow 6) (by norm_num)
  apply g.eq
  · filter_upwards [hm,pos] with t hm ht
    exact hm.norm_eq ht
  exact .of_forall (by intro t; unfold U j0val; ring)

theorem Matched.gap (hm : Matched z T Gm w A) (h : Turn z T G ζ) :
    Bdd (fun t => (Gm t-G t)/t^7) := by
  have he := ((hm.second h.ratio h.first).gap).sub h.second.gap
  apply he.agree
  filter_upwards [pos] with t ht
  unfold u sq
  field_simp
  ring

theorem selection (h : ∀ᶠ t in clock, ∃ w A, Fit t (z t) (T t) (Gm t) w A) :
    ∃ w A, Matched z T Gm w A := by
  classical
  let p := fun t => ∃ w A, Fit t (z t) (T t) (Gm t) w A
  have hs : ∀ t, ∃ w A, p t → Fit t (z t) (T t) (Gm t) w A := by
    intro t
    by_cases hp : p t
    · obtain ⟨w,A,h⟩ := hp
      exact ⟨w,A,fun _ => h⟩
    exact ⟨0,0,fun h => (hp h).elim⟩
  choose w A hs using hs
  exact ⟨w,A,h.mono fun t ht => hs t ht⟩

theorem Turn.initial {M : ℝ → ℝ} {E σ : ℝ} {v : Arc M E}
    (h : Turn v.z v.T v.G ζ) (hb : Cap.Band v) : Ordinary.start v σ := by
  obtain ⟨w,A,hm⟩ := selection (Gm := v.fitted Cap.K) (by
    filter_upwards [Ioo_mem_nhdsGT v.duration_pos] with t ht
    exact ordinary_fit ht.1 (hb.positive t (Ioo_subset_Ioc_self ht)) (hb.before_affine t ht))
  obtain ⟨c,hc⟩ := (Bdd.const σ).mul (hm.gap h)
  refine ⟨c,?_⟩
  filter_upwards [pos,hc] with t ht hc
  rw [←mul_div_assoc] at hc
  exact (le_div_iff₀ (pow_pos ht 7)).mp (abs_le.mp hc).1

end FourCycles.Cubic.Short
