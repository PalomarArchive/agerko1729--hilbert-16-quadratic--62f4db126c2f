module

public import FourCycles.Duration
public import FourCycles.PositiveProfiles
public import FourCycles.Orbits

@[expose] public section

/-!
# Two occupied sides in the positive definite case (§§8.1 and 11.6)

After reversal if needed, the positive corrected root is shifted at
least as far as the other. We prove the matched-flight sign on this
side, then uniqueness on any common interval of passage maps. The
reduction of actual orbits to those charts is an explicit hypothesis.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles

open Excursion

namespace Positive

/-- Abscissas along the two wings of an ordinary match, in normalized
height. Only positive heights, including the turn, are used. -/
structure Wings (p : Profile) {W V : ℝ → ℝ} (v : Flight W) (w : Flight V) where
  l : ℝ → ℝ
  r : ℝ → ℝ
  left : ∀ x ∈ Ioc 0 v.h, l x ∈ Ioo 0 p.A
  right : ∀ x ∈ Ioc 0 w.h, p.A < r x
  Lheight : ∀ x ∈ Ioc 0 v.h, p.height (l x) = x
  Rheight : ∀ x ∈ Ioc 0 w.h, p.height (r x) = x
  Lforce : ∀ x ∈ Ioc 0 v.h, W x = p.W (l x)
  Rforce : ∀ x ∈ Ioc 0 w.h, V x = p.W (r x)

namespace Wings

variable {p : Profile} {W V : ℝ → ℝ} {v : Flight W} {w : Flight V} (a : Wings p v w)

include a

lemma l_dec {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ v.h) : a.l y < a.l x := by
  have hl : x ∈ Ioc 0 v.h := ⟨hx, hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 v.h := ⟨hx.trans hxy, hy⟩
  by_contra! h
  have ho := p.height_left.antitoneOn (a.left x hl) (a.left y hr) h
  rw [a.Lheight x hl, a.Lheight y hr] at ho
  exact hxy.not_ge ho

lemma r_inc {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ w.h) : a.r x < a.r y := by
  have hl : x ∈ Ioc 0 w.h := ⟨hx, hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 w.h := ⟨hx.trans hxy, hy⟩
  by_contra! h
  have ho := p.height_right.monotoneOn (a.right y hr) (a.right x hl) h
  rw [a.Rheight x hl, a.Rheight y hr] at ho
  exact hxy.not_ge ho

lemma left_F {x : ℝ} (h : x ∈ Ioc 0 v.h) : p.F (a.l x) = p.F p.A - x := by
  have he := a.Lheight x h
  unfold Profile.height at he
  linarith

lemma right_F {x : ℝ} (h : x ∈ Ioc 0 w.h) : p.F (a.r x) = p.F p.A - x := by
  have he := a.Rheight x h
  unfold Profile.height at he
  linarith

lemma difference {x : ℝ} (hx : x ∈ Ioc 0 (min v.h w.h)) :
    W x - V x = p.u * (p.H (a.l x) - p.H (a.r x)) := by
  have hl : x ∈ Ioc 0 v.h := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hr : x ∈ Ioc 0 w.h := ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  rw [a.Lforce x hl, a.Rforce x hr, Profile.W, Profile.W, a.left_F hl, a.right_F hr]
  ring

lemma equal_H {x : ℝ} (hx : x ∈ Ioc 0 (min v.h w.h)) (he : W x = V x) :
    p.H (a.l x) = p.H (a.r x) := by
  have hh := a.difference hx
  rw [he, sub_self] at hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left p.u_pos.ne')

/-- In the chosen orientation, the presence of a match forces the
positive root to lie beyond the damping point. -/
theorem shift_positive {c : ℝ} (hc : c ∈ Ioc 0 (min v.h w.h)) (he : W c = V c)
    (hs : p.s ≤ p.d) : 0 < p.d := by
  by_contra! hd
  have hl := a.left c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  have hr := a.right c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  exact (p.H_separated hl.1 hl.2 hr hd (hs.trans hd)).ne (a.equal_H hc he)

lemma beyond_root {x : ℝ} (hx : x ∈ Ioc 0 (min v.h w.h)) (hd : 0 < p.d)
    (he : W x ≤ V x) : p.ρ < a.r x := by
  by_contra! hn
  have hl := a.left x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hr := a.right x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  have hd' := (p.H_right_nonpos hr hn).trans_lt (p.H_left_pos hl.1 hl.2 hd)
  have hf := mul_pos p.u_pos (sub_pos.mpr hd')
  rw [← a.difference hx] at hf
  linarith

lemma Ldecreases {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ v.h)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) (hcase : p.s ≤ 0 ∨ p.A ≤ 1) :
    p.H (a.l y) < p.H (a.l x) :=
  p.H_left_inc (a.left y ⟨hx.trans hxy, hy⟩).1 (a.l_dec hx hxy hy)
    (a.left x ⟨hx, hxy.le.trans hy⟩).2 hd hs hcase

lemma secant {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ v.h)
    (hd : 0 < p.d) (hs : p.s ≤ p.d) (hcase : p.s ≤ 0 ∨ p.A ≤ 1) :
    W y - W x ≤ (y - x) / 4 := by
  have hl : x ∈ Ioc 0 v.h := ⟨hx, hxy.le.trans hy⟩
  have hr : y ∈ Ioc 0 v.h := ⟨hx.trans hxy, hy⟩
  rw [a.Lforce y hr, a.Lforce x hl, Profile.W, Profile.W, a.left_F hl, a.left_F hr]
  nlinarith only [mul_lt_mul_of_pos_left (a.Ldecreases hx hxy hy hd hs hcase) p.u_pos,
    mul_lt_mul_of_pos_right (gamma_bounds p.q_pos).2 (sub_pos.mpr hxy)]

lemma scaled_difference {x : ℝ} (hx : x ∈ Ioc 0 (min v.h w.h)) (hA : 1 < p.A) :
    W x - V x = p.u * p.k * (x - p.F p.A) * (p.B (a.l x) - p.B (a.r x)) := by
  have hl : x ∈ Ioc 0 v.h := ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
  have hr : x ∈ Ioc 0 w.h := ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  rw [a.difference hx, p.H_B hA (a.left x hl).1, p.H_B hA (p.A_pos.trans (a.right x hr)),
    a.left_F hl, a.right_F hr]
  ring

lemma B_order {x : ℝ} (hx : x ∈ Ioc 0 (min v.h w.h)) (hA : 1 < p.A)
    (he : W x ≤ V x) : p.B (a.l x) ≤ p.B (a.r x) := by
  have hh := sub_nonpos.mpr he
  rw [a.scaled_difference hx hA] at hh
  have hp : 0 < x - p.F p.A := sub_pos.mpr ((p.F_neg hA p.A_pos).trans hx.1)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (mul_pos (mul_pos p.u_pos p.k_pos) hp))

lemma BLdec {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ v.h)
    (hd : 0 < p.d) (hA : 1 < p.A) (hB : p.B (a.l x) ≤ 1) :
    p.B (a.l y) < p.B (a.l x) :=
  p.B_left_inc hA (a.left y ⟨hx.trans hxy, hy⟩).1 (a.l_dec hx hxy hy)
    (a.left x ⟨hx, hxy.le.trans hy⟩).2 hd hB

/-- Once the force order has reversed, it remains strict through the
end of the common projection. -/
theorem single_switch {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ min v.h w.h)
    (hd : 0 < p.d) (hs : p.criterion) (horder : W x ≤ V x) : W y < V y := by
  have hx' : x ∈ Ioc 0 (min v.h w.h) := ⟨hx, hxy.le.trans hy⟩
  have hy' : y ∈ Ioc 0 (min v.h w.h) := ⟨hx.trans hxy, hy⟩
  have hv := hy.trans (min_le_left _ _)
  have hw := hy.trans (min_le_right _ _)
  have hρ := a.beyond_root hx' hd horder
  have hr := a.r_inc hx hxy hw
  by_cases hc : p.s ≤ 0 ∨ p.A ≤ 1
  · have hl := a.Ldecreases hx hxy hv hd (p.criterion_direct hd hc hs) hc
    have hh := p.H_right_inc hρ hr hd (p.criterion_direct hd hc hs)
    have h₁ := sub_nonpos.mpr horder
    rw [a.difference hx'] at h₁
    apply sub_neg.mp
    rw [a.difference hy']
    exact mul_neg_of_pos_of_neg p.u_pos (by
      linarith only [hl, hh, nonpos_of_mul_nonpos_right h₁ p.u_pos])
  push Not at hc
  obtain ⟨hs', hA⟩ := hc
  have hright := p.B_right_lt_one_of_criterion hA (a.right x ⟨hx, hxy.le.trans hw⟩) hd hs' hs
  have ho := a.B_order hx' hA horder
  have hl := a.BLdec hx hxy hv hd hA (ho.trans hright.le)
  have hh := p.B_right_inc_of_criterion hA hρ hr hd hs
  apply sub_neg.mp
  rw [a.scaled_difference hy' hA]
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos p.u_pos p.k_pos)
    (sub_pos.mpr ((p.F_neg hA p.A_pos).trans hy'.1)))
    (sub_neg.mpr ((hl.trans_le ho).trans hh))

lemma ratio {x c : ℝ} (hx : x ∈ Ioc 0 v.h) (hA : 1 < p.A) :
    W x / (x - c) = (γ p.q + p.u * p.k * p.B (a.l x)) * ((x - p.F p.A) / (x - c)) := by
  rw [a.Lforce x hx, Profile.W, p.H_B hA (a.left x hx).1, a.left_F hx]
  ring

theorem dilation {x y c : ℝ} (hc : c ∈ Ioc 0 (min v.h w.h)) (he : W c = V c)
    (hx : c < x) (hxy : x < y) (hy : y ≤ v.h)
    (hd : 0 < p.d) (hs : p.criterion) (hs' : 0 < p.s) (hA : 1 < p.A) :
    W y / (y - c) < W x / (x - c) := by
  have hx' : x ∈ Ioc 0 v.h := ⟨hc.1.trans hx, hxy.le.trans hy⟩
  have hy' : y ∈ Ioc 0 v.h := ⟨hx'.1.trans hxy, hy⟩
  have hright := p.B_right_lt_one_of_criterion hA (a.right c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩) hd hs' hs
  have ho := (a.B_order hc hA he.le).trans hright.le
  have hlow := (a.BLdec hc.1 hx hx'.2 hd hA ho).le.trans ho
  have hb := a.BLdec hx'.1 hxy hy hd hA hlow
  have hpos := p.B_left_pos hA (a.left x hx').1 (a.left x hx').2 hd
  have hγ := (gamma_bounds p.q_pos).1
  have hF := p.F_neg hA p.A_pos
  have hk := p.k_pos
  have hu := p.u_pos
  have hyc := hx.trans hxy
  have h₁ : γ p.q + p.u * p.k * p.B (a.l y) < γ p.q + p.u * p.k * p.B (a.l x) := by
    gcongr
  have h₂ : (y - p.F p.A) / (y - c) ≤ (x - p.F p.A) / (x - c) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hyc) (sub_pos.mpr hx)).mpr
    nlinarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (hF.trans hc.1))]
  have h₃ : 0 < (y - p.F p.A) / (y - c) :=
    div_pos (sub_pos.mpr (hF.trans hy'.1)) (sub_pos.mpr hyc)
  rw [a.ratio hy' hA, a.ratio hx' hA]
  exact (mul_lt_mul_of_pos_right h₁ h₃).trans_le
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

/-- Lemma 8.2, general criterion at an ordinary match. -/
theorem longer_left_of_criterion (X : Motion v) (Y : Motion w) (hm : v.Match w)
    (hd : 0 < p.d) (hs : p.criterion) : w.duration < v.duration := by
  obtain ⟨c, hc, he⟩ := hm.equal_force
  have hc' : c ∈ Ioc 0 (min v.h w.h) := ⟨hc.1, hc.2.le⟩
  let sw : v.Switch w := ⟨c, hc.1, hc.2.trans_le (min_le_left _ _),
    hc.2.trans_le (min_le_right _ _), fun x hx => lt_of_not_ge (fun ho =>
      he.not_lt (a.single_switch hx.1 hx.2 hc.2.le hd hs ho)),
    fun x hx => a.single_switch hc.1 hx.1 hx.2 hd hs he.le⟩
  by_cases hb : p.s ≤ 0 ∨ p.A ≤ 1
  · exact sw.secant hm X Y (fun x y h₁ h₂ h₃ =>
      a.secant (hc.1.trans h₁) h₂ h₃ hd (p.criterion_direct hd hb hs) hb)
  push Not at hb
  exact sw.dilation hm (fun x y h₁ h₂ h₃ =>
    a.dilation hc' he h₁ h₂ h₃ hd hs hb.1 hb.2)

/-- In the preferred orientation the shift has the required sign
automatically. -/
theorem longer_left (X : Motion v) (Y : Motion w) (hm : v.Match w)
    (hs : p.s ≤ p.d) : w.duration < v.duration := by
  obtain ⟨c, hc, he⟩ := hm.equal_force
  have hd := a.shift_positive ⟨hc.1, hc.2.le⟩ he hs
  exact a.longer_left_of_criterion X Y hm hd (p.criterion_of_le hs)

end Wings

end Positive
end FourCycles
