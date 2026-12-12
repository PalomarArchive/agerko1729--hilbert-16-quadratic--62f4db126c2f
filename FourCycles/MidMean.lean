module

public import FourCycles.MidOrder

@[expose] public section

/-! # Middle divided difference (§8.2) -/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Pair.Split
variable {p : Params} {s : Pair p} (w : Split s) {x y : ℝ}

def X (y : ℝ) := (z y-p.p)/(z y-w.b)

theorem Xform (hy : z y ≠ w.b) : w.X y = 1+(w.b-p.p)/(z y-w.b) := by
  have := sub_ne_zero.mpr hy
  unfold X
  field_simp
  ring

theorem Xmono (h : w.b ≤ p.p) (hxy : z x < z y) (hb : z y < w.b ∨ w.b < z x) : w.X x ≤ w.X y := by
  have hp : 0 < (z x-w.b)*(z y-w.b) := by
    rcases hb with h|h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_pos (by linarith) (by linarith)
  have hx := left_ne_zero_of_mul hp.ne'
  have hy := right_ne_zero_of_mul hp.ne'
  have he : w.X y-w.X x = (p.p-w.b)*(z y-z x)/((z x-w.b)*(z y-w.b)) := by
    unfold X;field_simp;ring
  rw [←sub_nonneg,he]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy.le)) hp.le

theorem Xspeed (hb : z y ≠ w.b) (hi : z y ≠ p.p) : w.speed (z y) = -w.H y/w.X y := by
  have h₁ := sub_ne_zero.mpr hb
  have h₂ := sub_ne_zero.mpr hi
  unfold H speed X
  field_simp
  ring

namespace Fold
variable {w} (d : w.Fold)
include d
theorem X_eq (hy : y ∈ Icc s.l s.r) (hb : z y ≠ w.b) :
    heightD p y = -(1+p.A)*d.v.D y*w.X y/w.H y := by
  have h₁ := sub_ne_zero.mpr hb
  have h₂ := (d.bounds hy).1.ne'
  have h₃ := (sub_pos.mpr (d.bounds hy).2).ne'
  obtain ⟨hd,he⟩ := w.velocities (s.pos.trans_le hy.1)
  rw [d.der hy,hd,he]
  unfold H X
  field_simp
  ring

theorem stationary : ∃ t ∈ Ioo d.v.b s.r, w.X (d.v.partner t)=d.R t*w.X t := by
  let Δ := fun y => height p y-height p (d.v.partner y)
  let D := fun y => heightD p y-heightD p (d.v.partner y)*(d.v.D y/d.v.D (d.v.partner y))
  have hd (t : ℝ) (ht : t ∈ Ioc d.v.b s.r) : HasDerivAt Δ (D t) t := by
    have b := d.pair.shrink ht
    exact (height_derivative p s.reg (d.v.pos.trans ht.1)).sub
      ((height_derivative p s.reg b.left.1).comp t b.dpartner)
  have hc : ContinuousOn Δ (Icc d.v.b s.r) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · have he := (height_derivative p s.reg d.v.pos).continuousAt
      exact he.continuousWithinAt.sub (he.comp_continuousWithinAt_of_eq (d.pair.cont _ ht) d.v.partner_b)
    exact (hd t ⟨h,ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope Δ D d.pair.right hc (fun t ht => hd _ ⟨ht.1,ht.2.le⟩)
  simp only [Δ,Peak.partner_b,d.eqn,s.eqn,sub_self,zero_div] at h
  have ht' := Ioo_subset_Ioc_self ht
  obtain ⟨hl,hr⟩ := d.valid ht'
  obtain ⟨hl',hr'⟩ := d.split ht'
  have hh : D t = ((1+p.A)*d.v.D t/w.H (d.v.partner t))*(w.X (d.v.partner t)-d.R t*w.X t) := by
    have hH := (d.Hpos hl).ne'
    have hH' := (d.Hpos hr).ne'
    have hD := (d.v.rises _ (d.pair.shrink ht').left).ne'
    unfold D R
    rw [d.X_eq hl hl'.ne,d.X_eq hr hr'.ne']
    field_simp
    ring
  have hv := div_ne_zero (mul_ne_zero (add_pos zero_lt_one s.reg.1).ne' (d.v.falls _ ht.1).ne) (d.Hpos hl).ne'
  exact ⟨t,ht,sub_eq_zero.mp ((mul_eq_zero.mp (hh.symm.trans h)).resolve_left hv)⟩

theorem peak_le (hh : 2*w.c ≤ 3*w.b) : w.b ≤ p.p := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := d.stationary
  have ht' := Ioo_subset_Ioc_self ht
  obtain ⟨hl,hr⟩ := d.split ht'
  have ha : w.X (d.v.partner t) < 1 := (div_lt_one_of_neg (sub_neg.mpr hl)).mpr (by linarith only [h])
  have hb : 1 < w.X t := (one_lt_div (sub_pos.mpr hr)).mpr (by linarith only [h])
  have hR := d.large hh ht'
  linarith only [he,ha,lt_mul_of_one_lt_right (d.Rp ht') hb,hR]

theorem drop (hb : w.b ≤ p.p) : w.speed s.lo < w.speed s.hi := by
  obtain ⟨t,ht,he⟩ := d.stationary
  have ht' := Ioo_subset_Ioc_self ht
  obtain ⟨hl,hr⟩ := d.split ht'
  have hL : 1 ≤ w.X (d.v.partner t) :=
    (le_div_iff_of_neg (sub_neg.mpr hl)).mpr (by linarith only [hb])
  have hR : w.X t ≤ 1 := (div_le_one (sub_pos.mpr hr)).mpr (by linarith only [hb])
  have hp := d.Rp ht'
  have hu := pos_of_mul_pos_right ((zero_lt_one.trans_le hL).trans_eq he) hp.le
  have hmore := d.later ht ((hL.trans_eq he).trans (mul_le_of_le_one_right hp.le hR))
  have h₁ := w.Xmono hb (z_order s.pos (d.eqn.symm.trans_lt (d.pair.left_lt ht))) (.inl hl)
  have h₂ := w.Xmono hb (z_order (d.v.pos.trans ht.1) ht.2) (.inr hr)
  have hs := (h₁.trans_eq he).trans_lt (mul_lt_mul hmore h₂ hu (hp.trans hmore).le)
  have hLP : 0 < w.X s.l := div_pos_of_neg_of_neg (sub_neg.mpr s.zl) (sub_neg.mpr d.lo)
  have hRP := hu.trans_le h₂
  change w.speed (z s.l) < w.speed (z s.r)
  rw [w.Xspeed d.lo.ne s.zl.ne,w.Xspeed w.high.ne' s.zr.ne',div_lt_div_iff₀ hLP hRP]
  rw [R,d.eqn,div_mul_eq_mul_div,lt_div_iff₀ (d.Hpos (right_mem_Icc.mpr s.lt.le))] at hs
  linarith only [hs]

end Fold
end FourCycles.Saddle.Middle.Pair.Split

namespace FourCycles.Saddle.Middle.Pair
variable {p : Params} (s : Pair p)

theorem drop (h : s.level ≤ p.f p.p ∨ p.pStar ≤ p.p) :
    0 < test p (Jd p) s.l s.r s.level := by
  obtain ⟨w⟩ := s.split
  apply w.test_of_speed
  rcases le_or_gt s.lo w.b with ha|ha
  swap
  · exact w.rising ha
  rcases le_or_gt w.c s.hi with hb|hb
  · exact w.between ha hb
  obtain ⟨d⟩ := w.fold (w.edge.resolve_right hb.not_gt) hb
  apply d.drop
  rcases h with h|h
  · have hm : s.poly p.p ≤ 0 := by
      unfold poly
      have he := (le_div_iff_of_neg s.neg).mp h
      linarith only [he]
    rw [w.poly] at hm
    exact sub_nonneg.mp (nonneg_of_mul_nonpos_left hm (sub_neg.mpr (s.zr.trans hb)))
  by_contra! hn
  exact hn.not_ge (d.peak_le (by unfold Params.pStar at h; linarith only [h,hn,w.sum]))

end FourCycles.Saddle.Middle.Pair
