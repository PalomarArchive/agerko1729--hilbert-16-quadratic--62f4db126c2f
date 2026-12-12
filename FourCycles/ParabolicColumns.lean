module

public import FourCycles.ParabolicDeficit

@[expose] public section

/-!
# Elementary comparison of the two Dirichlet columns

Compare with linear and exponential solutions after removing
the first derivative. The bounds control the Green kernel
and the endpoint forces in the large-impulse range.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {t s L R Q : ℝ} {a c : ℝ → ℝ}

theorem gain_le (hs : L ≤ R)
    (hc : ContinuousOn a (Icc L R))
    (hd : ∀ x ∈ Ioo L R, ∃ d, HasDerivAt a d x ∧ 0 ≤ d) : a L ≤ a R := by
  have hh : MonotoneOn a (Icc L R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc <;> rw [interior_Icc]
    · intro x hx
      exact (hd _ hx).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d,h,hp⟩ := hd _ hx
      rwa [h.deriv]
  exact hh ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs

theorem compare_le (hs : L ≤ R)
    (ha : ∀ x ∈ Icc L R, DifferentiableAt ℝ a x)
    (hc : ∀ x ∈ Icc L R, DifferentiableAt ℝ c x)
    (hd : ∀ x ∈ Ioo L R, deriv a x ≤ deriv c x) : a R-a L ≤ c R-c L := by
  have hh := gain_le (a := c-a) hs
    (fun _ hx => ((hc _ hx).sub (ha _ hx)).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,((hc _ (Ioo_subset_Icc_self hx)).hasDerivAt).sub
      (ha _ (Ioo_subset_Icc_self hx)).hasDerivAt,sub_nonneg.mpr (hd _ hx)⟩)
  simp only [Pi.sub_apply] at hh
  linarith only [hh]

structure ConvexRate (L R : ℝ) (a c : ℝ → ℝ) : Prop where
  diff : ∀ s ∈ Icc L R, HasDerivAt a (c s) s
  up : MonotoneOn c (Icc L R)

theorem ConvexRate.bound (p : ConvexRate L R a c) (hs : s ∈ Icc L R) (ht : t ∈ Icc L R)
    (h : s ≤ t) : (t-s)*c s ≤ a t-a s ∧ a t-a s ≤ (t-s)*c t := by
  rcases h.eq_or_lt with rfl|h
  · simp
  have hh := Icc_subset_Icc hs.1 ht.2
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_slope a h
    (fun _ hx => (p.diff _ (hh hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (p.diff _ (hh (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt)
  have hv := hh (Ioo_subset_Icc_self hz)
  rw [(p.diff z hv).deriv,eq_div_iff (sub_pos.mpr h).ne',mul_comm] at hd
  rw [← hd]
  exact ⟨mul_le_mul_of_nonneg_left (p.up hs hv hz.1.le) (sub_pos.mpr h).le,
    mul_le_mul_of_nonneg_left (p.up hv ht hz.2.le) (sub_pos.mpr h).le⟩

theorem ConvexRate.chord (p : ConvexRate L R a c) (hs : s ∈ Icc L R) :
    (R-L)*a s ≤ (R-s)*a L+(s-L)*a R := by
  have ha := (p.bound ⟨le_rfl,hs.1.trans hs.2⟩ hs hs.1).2
  have hb := (p.bound hs ⟨hs.1.trans hs.2,le_rfl⟩ hs.2).1
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.1)]

namespace Good
variable (h : Good u)
include h

theorem nonny (hs : s ∈ Icc 0 u.1) : 0 ≤ y (s,u) := by
  rcases hs.1.eq_or_lt with rfl|hl
  · rw [h.y_zero.1]
  rcases hs.2.eq_or_lt with rfl|hr
  · rw [h.y_zero.2]
  exact (h.y_pos ⟨hl,hr⟩).le

theorem y_lt (hs : s ∈ Icc 0 u.1) : y (s,u) < deficit u :=
  sub_lt_sub_right ((point_le h.1 hs).trans_lt h.2.1) _

theorem qle (hs : s ∈ Icc 0 u.1) : 1/4-point (s,u) ≤ deficit u :=
  sub_le_sub_left (sub_nonneg.mp (h.nonny hs)) _

theorem deficit_pos : 0 < deficit u := (h.qpos ⟨le_rfl,h.Tpos.le⟩).trans_le (h.qle ⟨le_rfl,h.Tpos.le⟩)

theorem lc : ConvexRate 0 u.1 (turn (eval l u)) (turnD (eval l u) (eval ld u)) :=
  ⟨h.left.first,h.left.up h (by simp [eval,h.left0]) (by simp [eval,h.left1])⟩
theorem mc : ConvexRate 0 u.1 (turn (eval m u)) (turnD (eval m u) (eval md u)) :=
  ⟨h.right.first,h.right.up h (by simp [eval,h.right0]) (by simp [eval,h.right1])⟩

theorem chords (hs : s ∈ Icc 0 u.1) :
    u.1*Real.exp (s/2)*l (s,u) ≤ u.1-s ∧
    u.1*Real.exp (s/2)*m (s,u) ≤ s*E u := by
  have ha := h.lc.chord hs
  have hb := h.mc.chord hs
  simp only [turn,eval,zero_div,Real.exp_zero,h.left0,h.left1,h.right0,h.right1,mul_zero,
    mul_one,sub_zero,add_zero,zero_add,← mul_assoc] at ha hb
  exact ⟨ha,hb⟩

theorem lr (hs : s ∈ Icc 0 u.1) : l (s,u) ≤ (u.1-s)*(-ld (s,u)-l (s,u)/2) := by
  have hh := (h.lc.bound hs ⟨h.Tpos.le,le_rfl⟩ hs.2).1
  simp only [turn,turnD,eval,h.left1,mul_zero] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s/2))
  nlinarith only [hh]

theorem mr (hs : s ∈ Icc 0 u.1) : m (s,u) ≤ s*(md (s,u)+m (s,u)/2) := by
  have hh := (h.mc.bound ⟨le_rfl,h.Tpos.le⟩ hs hs.1).2
  simp only [turn,turnD,eval,h.right0,mul_zero,sub_zero] at hh
  apply le_of_mul_le_mul_left _ (Real.exp_pos (s/2))
  nlinarith only [hh]

theorem cmin : 1/u.1 ≤ c₀ u := by
  rw [div_le_iff₀ h.Tpos,mul_comm]
  simpa only [h.left0,sub_zero,c₀] using h.lr ⟨le_rfl,h.Tpos.le⟩

theorem dmin : 1/u.1 ≤ d₀ u := by
  rw [div_le_iff₀ h.Tpos,mul_comm]
  simpa only [h.right1,d₀] using h.mr ⟨h.Tpos.le,le_rfl⟩

theorem length_le : u.1 ≤ E u*d u := by
  have hh := (h.mc.bound ⟨le_rfl,h.Tpos.le⟩ ⟨h.Tpos.le,le_rfl⟩ h.Tpos.le).1
  simp only [turn,turnD,eval,h.right0,h.right1,h.dm,mul_one,zero_div,Real.exp_zero,
    mul_zero,sub_zero,add_zero,mul_one_div] at hh
  exact (div_le_iff₀ h.dpos).mp hh

theorem green_le (hs : s ∈ Ioo 0 u.1) : g (s,u) ≤ s*(1-s/u.1) := by
  have hv := Ioo_subset_Icc_self hs
  have hp := h.pair hs
  have ha := mul_le_mul_of_nonneg_left (h.lr hv) (mul_pos hs.1 hp.2).le
  have hb := mul_le_mul_of_nonneg_left (h.mr hv) (mul_pos (sub_pos.mpr hs.2) hp.1).le
  have hi : u.1*(l (s,u)*m (s,u)) ≤ s*(u.1-s)*(md (s,u)*l (s,u)-ld (s,u)*m (s,u)) := by
    nlinarith only [ha,hb]
  rw [show s*(1-s/u.1)=s*(u.1-s)/u.1 by field_simp [h.Tpos.ne'],le_div_iff₀ h.Tpos]
  unfold g
  calc
    _ = (d u*Real.exp s)*(u.1*(l (s,u)*m (s,u))) := by ring
    _ ≤ (d u*Real.exp s)*(s*(u.1-s)*(md (s,u)*l (s,u)-ld (s,u)*m (s,u))) :=
      mul_le_mul_of_nonneg_left hi (mul_pos h.dpos (Real.exp_pos _)).le
    _ = _ := by rw [mul_left_comm,(h.yes hv).identity,mul_one]

end Good

structure Potential (L R : ℝ) (a c : ℝ → ℝ) (B : ℝ) : Prop where
  diff : ∀ s ∈ Icc L R, HasDerivAt a (c s) s
  smooth : ∀ s ∈ Icc L R, DifferentiableAt ℝ c s
  range : ∀ s ∈ Ioo L R, 0 ≤ a s ∧ 0 ≤ deriv c s ∧ deriv c s ≤ B^2*a s
  nonneg : 0 ≤ B

namespace Potential

variable {B : ℝ} (p : Potential L R a c B)
include p

theorem convex : ConvexRate L R a c := by
  refine ⟨p.diff,?_⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun _ hx => (p.smooth _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (p.smooth _ (interior_subset hx)).differentiableWithinAt)
  rw [interior_Icc]
  exact fun _ hx => (p.range _ hx).2.1

theorem right (hl : a L=0) (hs : s ∈ Icc L R) :
    a s ≤ (s-L)*c s ∧ (s-L)*c s ≤ (1+B*(s-L))*a s := by
  refine ⟨by simpa only [hl,sub_zero] using (p.convex.bound ⟨le_rfl,hs.1.trans hs.2⟩ hs hs.1).2,?_⟩
  let H := fun t : ℝ => Real.exp (B*(t-L))*((1+B*(t-L))*a t-(t-L)*c t)
  have hd (x : ℝ) (hx : x ∈ Icc L R) : HasDerivAt H
      (Real.exp (B*(x-L))*(2*B*a x+(x-L)*(B^2*a x-deriv c x))) x := by
    have ho := (hasDerivAt_id' x).sub_const L
    have hb := ho.const_mul B
    convert! hb.exp.mul (((hb.const_add 1).mul (p.diff _ hx)).sub (ho.mul (p.smooth _ hx).hasDerivAt)) using 1
    simp only [Pi.sub_apply,Pi.mul_apply]
    ring
  have hh := gain_le hs.1 (a := H)
    (fun x hx => (hd x ⟨hx.1,hx.2.trans hs.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => by
      have hw : x ∈ Ioo L R := ⟨hx.1,hx.2.trans_le hs.2⟩
      obtain ⟨hp,_,he⟩ := p.range x hw
      exact ⟨_,hd x (Ioo_subset_Icc_self hw),mul_nonneg (Real.exp_pos _).le
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.nonneg) hp)
          (mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr he)))⟩)
  simp only [H,hl,sub_self,mul_zero,zero_mul] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (Real.exp_pos _))

theorem left (hr : a R=0) (hs : s ∈ Icc L R) :
    a s ≤ -(R-s)*c s ∧ -(R-s)*c s ≤ (1+B*(R-s))*a s := by
  let e := fun s => a (-s)
  let f := fun s => -c (-s)
  have hh : Potential (-R) (-L) e f B := by
    have hv (x : ℝ) (hx : x ∈ Icc (-R) (-L)) : -x ∈ Icc L R := by
      constructor <;> linarith only [hx.1,hx.2]
    have hd (x : ℝ) (hx : x ∈ Icc (-R) (-L)) : HasDerivAt f (deriv c (-x)) x := by
      have hd := ((p.smooth _ (hv x hx)).hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
      simp only [mul_neg_one,neg_neg] at hd
      exact hd
    refine ⟨?_,fun x hx => (hd x hx).differentiableAt,?_,p.nonneg⟩
    · intro x hx
      have he := (p.diff _ (hv x hx)).comp x (hasDerivAt_id' x).neg
      rw [mul_neg_one] at he
      exact he
    · intro x hx
      rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
      exact p.range (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  simpa only [e,f,neg_neg,neg_sub_neg,mul_neg,neg_mul] using
    hh.right (by simpa only [e,neg_neg] using hr) ⟨neg_le_neg hs.2,neg_le_neg hs.1⟩

end Potential

theorem Good.dmax (h : Good u) {B : ℝ} (hp : 0 ≤ B) (hq : deficit u ≤ B^2) :
    d₀ u ≤ 1/u.1+B := by
  have hh : Potential 0 u.1 (turn (eval m u)) (turnD (eval m u) (eval md u)) B := by
    refine ⟨h.right.first,fun x hx => (h.right.second x hx).differentiableAt,?_,hp⟩
    intro x hx
    have hv := Ioo_subset_Icc_self hx
    rw [(h.right.second x hv).deriv]
    have hi : 0 ≤ turn (eval m u) x := (mul_pos (Real.exp_pos _) (h.pair hx).2).le
    rw [show turn 0 x=0 by simp [turn],sub_zero]
    exact ⟨hi,mul_nonneg (h.qpos hv).le hi,mul_le_mul_of_nonneg_right ((h.qle hv).trans hq) hi⟩
  have hz := (hh.right (by simp [turn,eval,h.right0]) ⟨h.Tpos.le,le_rfl⟩).2
  simp only [turn,turnD,eval,h.right1,mul_one,sub_zero] at hz
  rw [← sub_le_iff_le_add,le_div_iff₀ h.Tpos]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (u.1/2))
  unfold d₀
  nlinarith only [hz]

theorem length_le (h : u ∈ family.domain) (ha : u.2.1 < 1/4) : u.1 ≤ E u*d u := by
  have hc : ContinuousAt (fun u : Data => E u*d u) u :=
    (continuousAt_fst.div_const 2).rexp.mul (d_smooth h.1).continuousAt
  have hi := (move_lim u e₂).eventually (smooth h.1).2
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), u.1 ≤ E (move u e₂ x)*d (move u e₂ x) := by
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hp
    have hr : (move u e₂ x).1=u.1 ∧ (move u e₂ x).2.1=u.2.1 ∧ (move u e₂ x).2.2=u.2.2+x := by
      simp [move,e₂]
    have ht := hr.2.1.trans_lt ha
    have hv := (add_pos_of_nonneg_of_pos h.2.2 hp).trans_eq hr.2.2.symm
    exact hr.1.symm.trans_le (Good.length_le ⟨⟨hx,ht.le,hv.le⟩,ht,hv⟩)
  exact ge_of_tendsto ((hc.tendsto.comp (move_lim u e₂)).mono_left nhdsWithin_le_nhds) he

end
end FourCycles.Quarter.Parabolic.Dirichlet
