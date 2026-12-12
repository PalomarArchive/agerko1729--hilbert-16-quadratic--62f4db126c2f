module

public import FourCycles.LargerShots
public import FourCycles.SlideTrim

@[expose] public section

/-!
# Separated ordinary matches for the large negative chart (§10)

The nonattracting returns on either side of the second selected
cycle must cross K. Signed shots join their turns, even when the
inner motion has a second damping zero. The duration derivative
there is negative, so the separated pattern survives entirely on
the ordinary segment.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams
open Slide
variable {p : DoubleParams} {x J : ℝ}

theorem interior_row (p : DoubleParams) (x : ℝ) : p.interiorSide.y x=p.K-x := by
  change p.K+(-1)*x=_
  ring

theorem lower_ordinary (hp : p.regular) (h : SignedShots p.interiorSide x) (hx : x<p.K-1) :
    Active p.interiorSide x := by
  refine ⟨h.toReturning,h.unit,h.shots,?_⟩
  intro y hy
  have hr : p.interiorSide.y y ∈ Ioo 1 p.K := by
    rw [p.interior_row]
    constructor <;> linarith [hy.1,hy.2]
  have hz := zero_lt_one.trans hr.1
  rw [p.drag_eq p.interiorSide hp hz]
  simpa only [interiorSide,Response.lowerSide,neg_one_mul,neg_pos] using (p.Fd_sign hp hz).2 hr.1 hr.2

theorem lower_falls (hp : p.regular) (hl : p.largeNegative)
    (h : SignedShots p.interiorSide x) (hx : p.K-1 ≤ x) :
    deriv (graph p.interiorSide).duration x < 0 := by
  obtain ⟨hL,hU,hV⟩ := hl.2.2.2
  have hQ : p.q < 0 := by linarith only [hl.2.1]
  have hK : x < p.K := by have hi := h.high; rw [p.interior_row] at hi; linarith only [hi]
  have hs (y : ℝ) (hy : y ∈ Ioo (p.K-x) 1) : p.slope y < 1/4 := by
    have hy' := (sub_pos.mpr hK).trans hy.1
    have hb (r : ℝ) (hr : y<r) : 0 ≤ p.b r y := by
      unfold b k
      exact div_nonneg (by linarith only [hy',hr,mul_pos_of_neg_of_neg hQ (sub_neg.mpr hr)]) (sq_nonneg _)
    have hb' : 0 < p.B y := add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg hL (mul_nonneg hU.le (hb _ hy.2)))
      (mul_nonneg hV.le (hb _ (hy.2.trans hp.1)))
    exact (p.slope_lt hy' (mul_pos (p.A_low hp.1 hy.2) hb')).trans (p.gamma_lt hp)
  let i := h.regular.exists_local.some
  have hd := p.opposite_variation hp hU hV (h.trial i) hx hK hs
  have he := (i.chain h.regular h.regular.τ).eq_of_nhds
  change deriv i.τ _ = (graph p.interiorSide).diff _ (i.i _) at he
  rw [i.value] at he
  rw [he] at hd
  exact ((div_neg_iff.mp hd).resolve_left (fun h' => h.regular.e.not_gt h'.2)).1

namespace MarkedLoop
variable {m : Plane} (w : MarkedLoop p m)

theorem up_match (hm : m.2<p.K) (hh : p.K<w.g.h) (hJ : p.K<J) (hR : p.R J=0)
    (he : 0 ≤ w.g.exponent) : upMatch (graph p.interiorSide) (graph p.exteriorSide) (J-p.K) w.low := by
  obtain ⟨_,v,h₁,h₂,h₃⟩ := w.paired hm hh
  exact ⟨w.high,⟨v.pos,w.far hm hJ hR⟩,h₁,h₂,sub_nonneg.mp (h₃.symm ▸ he)⟩

theorem simple_match (hm : m.2<p.K) (hh : p.K<w.g.h) (hJ : p.K<J) (hR : p.R J=0)
    (he : w.g.exponent ≠ 0) : w.low ∈ roots (graph p.interiorSide) (graph p.exteriorSide) (J-p.K) := by
  obtain ⟨_,v,h₁,h₂,h₃⟩ := w.paired hm hh
  exact ⟨w.high,⟨v.pos,w.far hm hJ hR⟩,h₁,h₂,fun h => he (h₃.symm.trans (sub_eq_zero.mpr h.symm))⟩

theorem restoring (hx : x ∈ Ioc (p.K-m.2) w.low) : p.interiorSide.e*p.chart.R (p.interiorSide.y x)<0 := by
  rw [p.interior_row,show p.interiorSide.e= -1 from rfl,neg_one_mul,neg_neg_iff_pos]
  have ht := hx.2
  unfold low at ht
  exact w.g.below _ ⟨by linarith only [ht],by linarith only [hx.1]⟩

include w in
theorem prior (hh : p.K<w.g.h) (hx : x ∈ Icc 0 (p.K-m.2)) : 0 ≤ p.interiorSide.b x := by
  have ht : m.2 ≤ p.K-x := by linarith only [hx.2]
  have hn : p.chart.R (p.K-x) ≤ 0 := by
    rcases ht.eq_or_lt with he | he
    · rw [←he]; exact w.g.R_mark.le
    exact (w.g.above _ ⟨he,by linarith only [hx.1,hh]⟩).le
  unfold Response.Side.b
  rw [p.interior_row,show p.interiorSide.e= -1 from rfl,neg_one_mul]
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sq_nonneg _)) hn)
    ((w.g.lp.trans w.g.mark.1).trans_le ht).le

end MarkedLoop

theorem larger_matches (hp : p.regular) (hl : p.largeNegative) (hf : p.upperSource)
    (hJ : p.K<J) (hr : p.R J=0)
    (ho : Face (graph p.exteriorSide).path (J-p.K))
    (ht : ∀ t>0, Slide.Unit (target (graph p.exteriorSide).path (J-p.K)) t)
    (he : ∀ x ∈ Ioo 0 (J-p.K), (graph p.exteriorSide).Regular x) :
    ∃ l r m, l≤r ∧ r<p.K-1 ∧ (∀ x ∈ Icc l r, Active p.interiorSide x) ∧
      0<m ∧ (∀ x ∈ Icc 0 m, 0 ≤ p.interiorSide.b x) ∧
      (∀ x ∈ Ioc m r, p.interiorSide.e*p.chart.R (p.interiorSide.y x)<0) ∧
      pattern (gap (graph p.interiorSide).path (target (graph p.exteriorSide).path (J-p.K))) l r := by
  obtain ⟨m,a,b,c,hm,hbc,hab,ha,hb,hc,he₁,he₂,he₃⟩ := MarkedLoop.opposed hp hl hf
  have h₁ : a.low ≤ b.low := sub_le_sub_left hab p.K
  have h₂ : b.low < c.low := sub_lt_sub_left hbc p.K
  have h₃ : p.K-m.2 < a.low := sub_lt_sub_left a.g.mark.1 p.K
  have hi := (a.paired hm.2 ha).1.fill (c.paired hm.2 hc).1
    (fun x hx => c.restoring ⟨h₃.trans_le hx.1,hx.2⟩)
  obtain ⟨r,hri,hrd,hgap⟩ := trim_matches h₁ h₂
    (a.up_match hm.2 ha hJ hr he₁) (b.simple_match hm.2 hb hJ hr he₂) (c.up_match hm.2 hc hJ hr he₃)
    (fun x hx => (hi x hx).regular) he (fun x hx => (hi x hx).energies)
    (fun x hx => lower_falls hp hl (hi x hx)) ho ht
  exact ⟨a.low,r,p.K-m.2,hri.1,hrd,
    fun x hx => lower_ordinary hp (hi x ⟨hx.1,hx.2.trans hri.2⟩) (hx.2.trans_lt hrd),
    sub_pos.mpr hm.2,fun _ hx => c.prior hc hx,
    fun _ hx => c.restoring ⟨hx.1,hx.2.trans hri.2⟩,hgap⟩

end FourCycles.DoubleParams
