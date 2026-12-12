module

public import FourCycles.ParabolicWronskian

@[expose] public section

/-!
# Comparison at a prescribed deficit

The derivative of a mixed energy is the force difference
times the reversed velocity. Subtracting an elementary
primitive makes the sign depend on the height Wronskian.
For long flights this primitive is held constant above
the height reached at the reversed turn.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {B C Q L R x s t : ℝ} {u : Data}

def mix (u : Data) (a : Ref) (s : ℝ) :=
  let w := straight a u.1
  retV w s*speed (s,u) + a.l*retY w s*y (s,u)+W₀ u*retY w s+force w.2 (height w)*y (s,u)

theorem Good.mixed (h : Good u) (a : Ref) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (mix u a)
      (((deficit u-a.k^2)*y (s,u)-y (s,u)^2/2)*retV (straight a u.1) s) s := by
  let w := straight a u.1
  obtain ⟨hd,hv⟩ := ret_rates (straight_domain a h.Tpos) hs
  have hy := h.height_law.x _ hs
  have hz := (h.yes hs).pv
  convert! (((hv.mul hz).add ((hd.const_mul a.l).mul hy)).add (hd.const_mul (W₀ u))).add
    (hy.const_mul (force w.2 (height w))) using 1
  rw [ret_id rfl]
  simp only [eval,deficit,fall,W₀,y,w,straight,Jacobi.Reference.l]
  ring

theorem Good.mixed_ratio (h : Good u) (a : Ref) (hm : mix u a 0 < mix u a u.1) :
    r u < ratio a u.1 := by
  let w := straight a u.1
  have hw := (straight_domain a h.Tpos).1
  have he : retY w 0=0 := (reverse a h.Tpos).end0
  have hf : retY w u.1=0 := (reverse a h.Tpos).end1
  have hj : retV w u.1= -p w := (ret_ends w).2
  simp only [mix] at hm
  rw [he,hf,(ret_ends w).1,hj,h.y_zero.1,h.y_zero.2,h.p0,h.n1,h.divide] at hm
  rw [←straight_ratio a h.Tpos]
  change r u < p w/n w
  rw [lt_div_iff₀ (positive_n hw)]
  apply lt_of_mul_lt_mul_right _ h.Npos.le
  nlinarith only [hm]

def factor (Q C x : ℝ) := (Q-C^2)*x/2-x^2/6

structure Mixed {e : Exc t (1/2) B} {f : Exc t (-1/2) C}
    (p : Reversed e f) (Z : ℝ → ℝ) (Q : ℝ) : Prop where
  bound : ∀ s ∈ Icc 0 t, e.a s < Q
  law : ∀ s ∈ Icc 0 t, HasDerivAt Z (((Q-C^2)*e.a s-e.a s^2/2)*f.v s) s

namespace Mixed

variable {e : Exc t (1/2) B} {f : Exc t (-1/2) C} {p : Reversed e f} {Z : ℝ → ℝ}
  (h : Mixed p Z Q)
include h

theorem tail (hl : 0≤L) (hr : R≤t) (hi : L<R)
    (hc : ∀ s ∈ Ioo L R, 2*e.a s < 3*(Q-C^2)) :
    Z L-factor Q C (e.a L)*f.a L < Z R-factor Q C (e.a R)*f.a R := by
  let g := fun s => Z s-factor Q C (e.a s)*f.a s
  have hd (s : ℝ) (hs : s ∈ Icc L R) : HasDerivAt g
      (((Q-C^2)/2-e.a s/3)*(f.v s*e.a s-f.a s*e.v s)) s := by
    have hv := Icc_subset_Icc hl hr hs
    have ha := e.x _ hv
    convert! (h.law _ hv).sub (((((ha.const_mul (Q-C^2)).div_const 2).sub
      ((ha.pow 2).div_const 6)).mul (f.x _ hv))) using 1
    simp only [Pi.sub_apply,Pi.pow_apply]
    ring
  exact gain hi (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [(hd _ (Ioo_subset_Icc_self hs)).deriv]
      exact mul_pos (by linarith only [hc _ hs]) (p.wronskian ⟨hl.trans_lt hs.1,hs.2.trans_le hr⟩))

theorem first (hc : 3*C^2≤Q) : Z 0 < Z t := by
  have hi := h.tail le_rfl le_rfl (e.inside.1.trans e.inside.2)
    (fun _ hx => by linarith only [hc,h.bound _ (Ioo_subset_Icc_self hx)])
  simpa only [f.end0,f.end1,mul_zero,sub_zero] using hi

theorem middle (hl : 0≤L) (hi : L<f.h) (hx : 0<x) (hc : x+4*C^2≤2*Q)
    (hh : ∀ s ∈ Ioo L f.h, x ≤ e.a s) :
    Z L-factor Q C x*f.a L < Z f.h-factor Q C x*f.a f.h := by
  let g := fun s => Z s-factor Q C x*f.a s
  have hd (s : ℝ) (hs : s ∈ Icc L f.h) : HasDerivAt g
      (((Q-C^2)*e.a s-e.a s^2/2-factor Q C x)*f.v s) s := by
    have hv := Icc_subset_Icc hl f.inside.2.le hs
    convert! (h.law _ hv).sub ((f.x _ hv).const_mul (factor Q C x)) using 1
    ring
  refine gain hi (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [(hd _ (Ioo_subset_Icc_self hs)).deriv]
  have ha := hh _ hs
  have hb := h.bound s ⟨hl.trans hs.1.le,(hs.2.trans f.inside.2).le⟩
  refine mul_pos ?_ (f.rise _ ⟨hl.trans hs.1.le,hs.2⟩)
  unfold factor
  nlinarith only [mul_nonneg (show 0≤2*e.a s-x by linarith only [hx,ha])
    (show 0≤2*Q-x-4*C^2 by linarith only [hc]),
    mul_nonneg (show 0≤2*e.a s-x by linarith only [hx,ha]) (sub_pos.mpr hb).le,sq_pos_of_pos hx]

theorem second (hc : e.a f.h+4*C^2≤2*Q) : Z 0 < Z t := by
  have hm : StrictMonoOn e.a (Icc 0 e.h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hs => (e.x _ ⟨hs.1,hs.2.trans e.inside.2.le⟩).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(e.x s ⟨hs.1.le,(hs.2.trans e.inside.2).le⟩).deriv]
    exact e.rise _ ⟨hs.1.le,hs.2⟩
  have hn : StrictAntiOn e.a (Icc e.h t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hs => (e.x _ ⟨e.inside.1.le.trans hs.1,hs.2⟩).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(e.x s ⟨(e.inside.1.trans hs.1).le,hs.2.le⟩).deriv]
    exact e.drop _ ⟨hs.1,hs.2.le⟩
  have hf : f.h ∈ Icc e.h t := ⟨p.early.le,f.inside.2.le⟩
  have hy := e.positive f.inside
  obtain ⟨L,hL,he⟩ := intermediate_value_Ioo e.inside.1.le
    (fun _ hs => (e.x _ ⟨hs.1,hs.2.trans e.inside.2.le⟩).continuousAt.continuousWithinAt)
    ⟨e.end0.trans_lt hy,hn ⟨le_rfl,e.inside.2.le⟩ hf p.early⟩
  have hz := h.bound _ (Ioo_subset_Icc_self f.inside)
  have hv : 2*e.a f.h < 3*(Q-C^2) := by linarith only [hc,hz,hy]
  have hU := Ioo_subset_Icc_self hL
  have ha := h.tail le_rfl (hL.2.trans e.inside.2).le hL.1 (fun s hs => by
    have hb := hm ⟨hs.1.le,(hs.2.trans hL.2).le⟩ hU hs.2
    linarith only [he,hb,hv])
  have hb := h.middle hL.1.le (hL.2.trans p.early) hy hc (fun s hs => by
    rcases le_total s e.h with hx|hx
    · exact he.symm.trans_le (hm hU ⟨(hL.1.trans hs.1).le,hx⟩ hs.1).le
    exact (hn ⟨hx,(hs.2.trans f.inside.2).le⟩ hf hs.2).le)
  have hd := h.tail f.inside.1.le le_rfl f.inside.2 (fun s hs => by
    have hb := hn hf ⟨(p.early.trans hs.1).le,hs.2.le⟩ hs.1
    linarith only [hb,hv])
  rw [he,f.end0,mul_zero,sub_zero] at ha
  rw [f.end1,mul_zero,sub_zero] at hd
  exact ha.trans (hb.trans hd)

end Mixed

theorem Good.against (h : Good u) (a : Ref) (hb : 0≤B) (hq : deficit u≤B^2) (hh : B<1)
    (hc : 3*a.k^2≤deficit u ∨ y ((reverse a h.Tpos).h,u)+4*a.k^2≤2*deficit u) :
    r u < ratio a u.1 := by
  have he : Mixed (h.reversed a hb hq hh) (mix u a) (deficit u) :=
    ⟨fun _ hx => h.y_lt hx,fun _ hx => h.mixed a hx⟩
  exact h.mixed_ratio a (hc.elim he.first he.second)

end
end FourCycles.Quarter.Parabolic.Dirichlet
