module

public import FourCycles.MidFold

@[expose] public section

/-! # Logarithmic derivative along the decreasing-weight pairing -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Pair.Split
variable {p : Params} {s : Pair p} (w : Split s) {x y : ℝ}

theorem rho_eq (hx : x ≠ w.b) : w.ρ x = 3+(2*w.c-3*w.b)/(w.b-x) := by
  have := sub_ne_zero.mpr hx.symm
  unfold ρ
  field_simp
  ring

theorem rho_inc (h : 3*w.b < 2*w.c) (hxy : x < y) (hb : y < w.b ∨ w.b < x) : w.ρ x < w.ρ y := by
  have hpos : 0 < (w.b-x)*(w.b-y) := by
    rcases hb with h|h
    · exact mul_pos (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hu := left_ne_zero_of_mul hpos.ne'
  have hv := right_ne_zero_of_mul hpos.ne'
  have he : w.ρ y-w.ρ x = (y-x)*(2*w.c-3*w.b)/((w.b-x)*(w.b-y)) := by
    unfold ρ;field_simp;ring
  rw [←sub_pos,he]
  exact div_pos (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)) hpos

namespace Fold
variable {w} (d : w.Fold) {t u : ℝ}
include d

theorem kappa_pos (hx : x ∈ Ioo 0 w.c) : 0 < w.κ x := by
  have hc := sub_pos.mpr hx.2
  exact mul_pos (div_pos (sub_pos.mpr (hx.2.trans w.cone)) hc)
    (div_pos (by linarith only [hx.1,d.level]) hc)

theorem kappa_inc (hx : 0 < x) (hxy : x < y) (hy : y < w.c) : w.κ x < w.κ y := by
  have hc := sub_pos.mpr hy
  have hc' := sub_pos.mpr (hxy.trans hy)
  have h₁ : (1-x)/(w.c-x) < (1-y)/(w.c-y) := by
    rw [div_lt_div_iff₀ hc' hc]
    linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr w.cone)]
  have h₂ : (x+s.level-1)/(w.c-x) ≤ (y+s.level-1)/(w.c-y) := by
    rw [div_le_div_iff₀ hc' hc]
    linarith only [mul_pos (sub_pos.mpr hxy) (show 0 < w.c+s.level-1 by linarith only [w.cpos,d.level])]
  exact mul_lt_mul h₁ h₂ (div_pos (by linarith only [hx,d.level]) hc')
    (div_pos (sub_pos.mpr (hy.trans w.cone)) hc).le

theorem area (hh : 2*w.c ≤ 3*w.b) (ht : t ∈ Ioc d.v.b s.r) : 0 < d.term t := by
  obtain ⟨hl,hr⟩ := d.split ht
  obtain ⟨a,b⟩ := d.valid ht
  have h₁ : 3 ≤ w.ρ (z t) := by
    rw [w.rho_eq hr.ne']
    exact le_add_of_nonneg_right (div_nonneg_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr hr.le))
  have h₂ : w.ρ (z (d.v.partner t)) ≤ 3 := by
    rw [w.rho_eq hl.ne]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sub_nonneg.mpr hl.le))
  unfold term ν
  rw [sub_pos]
  calc
    _ ≤ 3*w.κ (z (d.v.partner t)) := mul_le_mul_of_nonneg_right h₂ (d.kappa_pos (d.bounds a)).le
    _ < 3*w.κ (z t) := mul_lt_mul_of_pos_left (d.kappa_inc (d.bounds a).1 (hl.trans hr) (d.bounds b).2) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (d.kappa_pos (d.bounds b)).le

theorem step (ht : d.v.b < t) (htu : t < u) (hu : u ≤ s.r) (hq : 0 ≤ d.term t) : 0 < d.term u := by
  rcases le_or_gt (2*w.c) (3*w.b) with hh|hh
  · exact d.area hh ⟨ht.trans htu,hu⟩
  have a : t ∈ Ioc d.v.b s.r := ⟨ht,htu.le.trans hu⟩
  have b : u ∈ Ioc d.v.b s.r := ⟨ht.trans htu,hu⟩
  let l := d.v.partner t
  let m := d.v.partner u
  have hm := (d.pair.shrink b)
  have hml : z m < z l := z_order hm.left.1 (hm.left_lt ⟨ht,htu⟩)
  have hrt : z t < z u := z_order (d.v.pos.trans ht) htu
  have hrm : 0 < w.ρ (z m) := by
    have hsplit := (d.split b).1
    exact div_pos (by linarith only [hsplit,hh]) (sub_pos.mpr hsplit)
  have hrl := w.rho_inc hh hml (.inl (d.split a).1)
  have hrr := w.rho_inc hh hrt (.inr (d.split a).2)
  have hlow := d.bounds (d.valid b).1
  have hhigh := d.bounds (d.valid a).2
  have hL : w.ν (z m) < w.ν (z l) := mul_lt_mul hrl
    (d.kappa_inc hlow.1 hml (d.bounds (d.valid a).1).2).le (d.kappa_pos hlow) (hrm.trans hrl).le
  have hq' : w.ν (z l) ≤ w.ν (z t) := sub_nonneg.mp hq
  have hp : 0 < w.ρ (z t) := pos_of_mul_pos_left
    ((mul_pos hrm (d.kappa_pos hlow)).trans (hL.trans_le hq')) (d.kappa_pos hhigh).le
  have hU : w.ν (z t) < w.ν (z u) := mul_lt_mul hrr
    (d.kappa_inc hhigh.1 hrt (d.bounds (d.valid b).2).2).le (d.kappa_pos hhigh) (hp.trans hrr).le
  exact sub_pos.mpr ((hL.trans_le hq').trans hU)

theorem slope (ht : d.v.b ≤ t) (htu : t < u) (hu : u ≤ s.r) :
    ∃ r ∈ Ioo t u, d.term r*(d.factor r*(u-t)) = d.R u-d.R t := by
  obtain ⟨r,hr,h⟩ := exists_hasDerivAt_eq_slope d.R (fun x => d.factor x*d.term x)
    htu (d.Rcont.mono (Icc_subset_Icc ht hu)) (fun x hx => d.derivative ⟨ht.trans_lt hx.1,hx.2.le.trans hu⟩)
  rw [eq_div_iff (sub_pos.mpr htu).ne'] at h
  exact ⟨r,hr,by linarith only [h]⟩

theorem large (hh : 2*w.c ≤ 3*w.b) (ht : t ∈ Ioc d.v.b s.r) : 1 < d.R t := by
  obtain ⟨u,hu,h⟩ := d.slope le_rfl ht.1 ht.2
  rw [d.origin] at h
  have a : u ∈ Ioc d.v.b s.r := ⟨hu.1,hu.2.le.trans ht.2⟩
  exact sub_pos.mp ((mul_pos (d.area hh a) (mul_pos (d.positive a) (sub_pos.mpr ht.1))).trans_eq h)

theorem later (ht : t ∈ Ioo d.v.b s.r) (hr : 1 ≤ d.R t) : d.R t < d.R s.r := by
  obtain ⟨x,hx,h⟩ := d.slope le_rfl ht.1 ht.2.le
  rw [d.origin] at h
  have hp := d.positive ⟨hx.1,(hx.2.trans ht.2).le⟩
  have hu := nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hr).trans_eq h.symm)
    (mul_pos hp (sub_pos.mpr ht.1))
  obtain ⟨u,hv,he⟩ := d.slope ht.1.le ht.2 le_rfl
  have hq := d.step hx.1 (hx.2.trans hv.1) hv.2.le hu
  exact sub_pos.mp ((mul_pos hq (mul_pos (d.positive ⟨ht.1.trans hv.1,hv.2.le⟩)
    (sub_pos.mpr ht.2))).trans_eq he)

end Fold
end FourCycles.Saddle.Middle.Pair.Split
