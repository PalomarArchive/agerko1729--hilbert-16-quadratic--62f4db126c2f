module

public import FourCycles.KineticSwing

@[expose] public section

/-!
# A bound for the height reached by a swing

On the part where the force is outward the returning speed grows
at least as fast as the height. On the inward part the outgoing
speed decreases at least as fast. Either estimate bounds the
corresponding height span by the square root of twice the energy
loss. No estimate of the duration is required.
-/
namespace FourCycles.Shooting
open Set
noncomputable section

variable {a b G : ℝ → ℝ} {h x E H : ℝ}

theorem Leg.speed_rate (w : Leg a b h) (hx : x ∈ Ioo 0 h) :
    HasDerivAt (speed ∘ w.u) (a x+b x/speed (w.u x)) x := by
  have hu := w.pos x (Ioo_subset_Ico_self hx)
  have hd := ((w.rate x hx).const_mul 2).sqrt (mul_pos zero_lt_two hu).ne'
  apply hd.congr_deriv
  have hp := (speed_pos hu).ne'
  change 2*(a x*speed (w.u x)+b x)/(2*speed (w.u x)) = _
  field_simp

namespace Swing

variable (w : Swing a b E H) (hg : ∀ t ∈ Icc 0 w.h, HasDerivAt G (a t) t)
    (hd : ∀ t ∈ Ioo 0 w.h, 0<a t)
include hg hd

theorem before_bound (hx : x ∈ Icc 0 w.h) (hs : ∀ y ∈ Ioo 0 x, 0≤b y) :
    (G x-G 0)^2 ≤ 2*(E-H) := by
  have hsub : Icc 0 x ⊆ Icc 0 w.h := Icc_subset_Icc_right hx.2
  have hsub' : Ioo 0 x ⊆ Ioo 0 w.h := Ioo_subset_Ioo_right hx.2
  have hc : ContinuousOn G (Icc 0 x) := fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt
  have speeds : MonotoneOn (fun t => speed (w.v.u t)-G t) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((speed_cont.comp_continuousOn (w.v.c.mono hsub)).sub hc)
      (f' := fun t => b t/speed (w.v.u t)) <;> rw [interior_Icc]
    · intro t ht
      have hf := (w.v.speed_rate (hsub' ht)).sub (hg t (hsub (Ioo_subset_Icc_self ht)))
      exact (hf.congr_deriv (by ring)).hasDerivWithinAt
    exact fun t ht => div_nonneg (hs _ ht) (Real.sqrt_nonneg _)
  have hh : AntitoneOn (fun t => w.loss t+(G t-G 0)^2/2) (Icc 0 x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((w.ldc.mono hsub).add (((hc.sub continuousOn_const).pow 2).div_const 2))
      (f' := fun t => a t*(G t-G 0-speed (w.u.u t)-speed (w.v.u t))) <;> rw [interior_Icc]
    · intro t ht
      have hf := (w.ldd (hsub' ht)).add
        ((((hg t (hsub (Ioo_subset_Icc_self ht))).sub_const (G 0)).pow 2).div_const 2)
      exact (hf.congr_deriv (by ring)).hasDerivWithinAt
    intro t ht
    apply mul_nonpos_of_nonneg_of_nonpos (hd t (hsub' ht)).le
    have hm := speeds (left_mem_Icc.mpr hx.1) (Ioo_subset_Icc_self ht) ht.1.le
    have h₁ : 0 ≤ speed (w.v.u 0) := Real.sqrt_nonneg _
    have h₂ : 0 ≤ speed (w.u.u t) := Real.sqrt_nonneg _
    linarith only [hm,h₁,h₂]
  have hv := hh (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
  have he := (w.loss_anti hd).antitoneOn hx (right_mem_Icc.mpr w.pos.le) hx.2
  rw [w.loss_end] at he
  dsimp only at hv
  rw [w.loss_start] at hv
  linarith

theorem after_bound (hx : x ∈ Icc 0 w.h) (hs : ∀ y ∈ Ioo x w.h, b y ≤ 0) :
    (G w.h-G x)^2 ≤ 2*(E-H) := by
  have hsub : Icc x w.h ⊆ Icc 0 w.h := Icc_subset_Icc_left hx.1
  have hsub' : Ioo x w.h ⊆ Ioo 0 w.h := Ioo_subset_Ioo_left hx.1
  have hc : ContinuousOn G (Icc x w.h) := fun t ht => (hg t (hsub ht)).continuousAt.continuousWithinAt
  have speeds : AntitoneOn (fun t => speed (w.u.u t)+G t) (Icc x w.h) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((speed_cont.comp_continuousOn (w.u.c.mono hsub)).add hc)
      (f' := fun t => b t/speed (w.u.u t)) <;> rw [interior_Icc]
    · intro t ht
      have hf := (w.u.speed_rate (hsub' ht)).add (hg t (hsub (Ioo_subset_Icc_self ht)))
      exact (hf.congr_deriv (by rw [Pi.neg_apply];ring)).hasDerivWithinAt
    exact fun t ht => div_nonpos_of_nonpos_of_nonneg (hs _ ht) (Real.sqrt_nonneg _)
  have hh : AntitoneOn (fun t => w.loss t-(G w.h-G t)^2/2) (Icc x w.h) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((w.ldc.mono hsub).sub (((continuousOn_const.sub hc).pow 2).div_const 2))
      (f' := fun t => a t*(G w.h-G t-speed (w.u.u t)-speed (w.v.u t))) <;> rw [interior_Icc]
    · intro t ht
      have hf := (w.ldd (hsub' ht)).sub
        ((((hg t (hsub (Ioo_subset_Icc_self ht))).const_sub (G w.h)).pow 2).div_const 2)
      exact (hf.congr_deriv (by ring)).hasDerivWithinAt
    intro t ht
    apply mul_nonpos_of_nonneg_of_nonpos (hd t (hsub' ht)).le
    have hm := speeds (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hx.2) ht.2.le
    have h₁ : 0 ≤ speed (w.u.u w.h) := Real.sqrt_nonneg _
    have h₂ : 0 ≤ speed (w.v.u t) := Real.sqrt_nonneg _
    linarith only [hm,h₁,h₂]
  have hv := hh (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2) hx.2
  have he := (w.loss_anti hd).antitoneOn (left_mem_Icc.mpr w.pos.le) hx hx.1
  rw [w.loss_start] at he
  dsimp only at hv
  rw [w.loss_end] at hv
  linarith

end Swing
end
end FourCycles.Shooting
