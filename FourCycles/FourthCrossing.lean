module

public import FourCycles.FlightSlope

@[expose] public section

/-! # Selecting a nonrepelling fourth zero from four simple zeros -/

namespace FourCycles.Confinement
open Set

theorem descending_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    ∃ x ∈ Icc a b, f x = 0 ∧ deriv f x ≤ 0 := by
  by_contra! h
  exact (Excursion.upcross hab hd h ha).not_ge hb

theorem ascending_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    ∃ x ∈ Icc a b, f x = 0 ∧ 0 ≤ deriv f x := by
  obtain ⟨x,hx,he,hh⟩ := descending_zero (f := -f) hab (fun x hx => (hd x hx).neg)
    (neg_nonneg.mpr ha) (neg_nonpos.mpr hb)
  refine ⟨x,hx,neg_eq_zero.mp he,?_⟩
  simpa using hh

theorem fourth_crossing {f : ℝ → ℝ} {R a b c d : ℝ}
    (h : ∀ x ∈ Ioc 0 R, DifferentiableAt ℝ f x)
    (hleft : ∃ t ∈ Ioo 0 a, f t < 0) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hdR : d ≤ R) (ha : f a = 0) (hb : f b = 0) (hc : f c = 0) (hd : f d = 0)
    (hna : deriv f a ≠ 0) (hnb : deriv f b ≠ 0) (hnc : deriv f c ≠ 0) :
    ∃ s t u v : ℝ, 0 < s ∧ s < t ∧ t < u ∧ u < v ∧ v ≤ R ∧
      f s = 0 ∧ f t = 0 ∧ f u = 0 ∧ f v = 0 ∧ deriv f v ≤ 0 := by
  obtain ⟨t,⟨ht,hta⟩,ht'⟩ := hleft
  have hpos := ht.trans hta
  have H {l r : ℝ} (hl : 0 < l) (hr : r ≤ R) :
      ∀ x ∈ Icc l r, DifferentiableAt ℝ f x := fun x hx =>
    h x ⟨hl.trans_le hx.1,hx.2.trans hr⟩
  rcases le_or_gt (deriv f d) 0 with hd'|hd'
  · exact ⟨a,b,c,d,hpos,hab,hbc,hcd,hdR,ha,hb,hc,hd,hd'⟩
  rcases lt_or_gt_of_ne hnc with hc'|hc'
  · have hcR := hcd.le.trans hdR
    rcases lt_or_gt_of_ne hnb with hb'|hb'
    · obtain ⟨x,hx,he,hh⟩ := ascending_zero hbc (H (hpos.trans hab) hcR) hb.le hc.ge
      refine ⟨a,b,x,c,hpos,hab,?_,?_,hcR,ha,hb,he,hc,hc'.le⟩
      · exact hx.1.lt_of_ne (fun he => hb'.not_ge (he.symm ▸ hh))
      · exact hx.2.lt_of_ne (fun he => hc'.not_ge (he ▸ hh))
    rcases lt_or_gt_of_ne hna with ha'|ha'
    · obtain ⟨x,hx,he,hh⟩ := ascending_zero hta (H ht (by linarith)) ht'.le ha.ge
      exact ⟨x,a,b,c,ht.trans_le hx.1,hx.2.lt_of_ne (fun he => ha'.not_ge (he ▸ hh)),
        hab,hbc,hcR,he,ha,hb,hc,hc'.le⟩
    · obtain ⟨x,hx,he,hh⟩ := descending_zero hab (H hpos (by linarith)) ha.ge hb.le
      refine ⟨a,x,b,c,hpos,?_,?_,hbc,hcR,ha,he,hb,hc,hc'.le⟩
      · exact hx.1.lt_of_ne (fun he => ha'.not_ge (he.symm ▸ hh))
      · exact hx.2.lt_of_ne (fun he => hb'.not_ge (he ▸ hh))
  · obtain ⟨x,hx,he,hh⟩ := descending_zero hcd (H (by linarith) hdR) hc.ge hd.le
    exact ⟨a,b,c,x,hpos,hab,hbc,hx.1.lt_of_ne (fun he => hc'.not_ge (he.symm ▸ hh)),
      hx.2.trans hdR,ha,hb,hc,he,hh⟩

end FourCycles.Confinement
