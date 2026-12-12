module

public import FourCycles.SourceCritical
public import FourCycles.RadialRoots

@[expose] public section

/-! # Cycle count above the critical coefficient (§11.2) -/

noncomputable section
open Set
namespace FourCycles.Saddle

theorem critical_test {p : Params} (hi : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hC : Source.boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) :
    WaveTest p := by
  rcases le_or_gt (p.k/(1+p.q)) p.A with hA | hA
  · exact nonpositive_test hi ha hq hA
  intro l n m r hr hm a
  obtain ⟨s⟩ := source_of_match hi ha hm (.inl hq)
  have hc := a.curved hr s
  have hj := a.joined hr (p.saddleRange_of_cases (.inl hi))
  exact ⟨fun x hx => (hc.cap x hx).trans hc.quarter,hj.order hc
    (a.no_bad_of_equal_slope hr s (fun hx hy hpos hv he => s.positive_product hq hA hC hp hx hy hpos hv he))⟩

end FourCycles.Saddle
namespace FourCycles.Params
open Saddle.Source (boundC)

variable {p c : Params} {m : Plane}

theorem critical_transfer (hi : p.indefinite) (hc : c.q = p.q) (hA : p.A ≤ c.A)
    (hC : boundC p ≤ p.C) : boundC c ≤ p.C := by
  let x := p.t/c.A
  let y := p.t/p.A
  have hq := hi.2.2.1
  have hk := Saddle.k_pos p hi
  have ht : 0 < p.t := by unfold t;positivity
  have hx : 0 < x := div_pos ht (hi.1.trans_le hA)
  have hy : x ≤ y := div_le_div_of_nonneg_left ht.le hi.1 hA
  have he : boundC c = p.k*x^2-x := by simp only [boundC,k,t,hc,x]
  rw [he]
  rcases le_or_gt (p.k*x) 1 with h | h
  · linarith only [mul_le_mul_of_nonneg_right h hx.le,hi.2.1]
  have hdiff := mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ p.k*x-1+p.k*y by linarith only [h,mul_pos hk (hx.trans_le hy)])
  change p.k*y^2-y ≤ p.C at hC
  linarith only [hC,hdiff]

theorem source_critical_two (hi : p.indefinite) (hq : 1/3 ≤ p.q)
    (hm : p.field.eval m = 0) (hy : p.A < m.2) (hC : boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) :
    (p.field.nest m).encard ≤ 2 := by
  rcases le_or_gt (p.k/(1+p.q)) p.A with hA | hA
  · exact source_nonpositive_two hi hq hm hy hA
  apply source_radial_two hi hq hm hy
  intro c hc hd hlow ha hα
  rw [min_eq_left hA.le] at hlow
  have hf : p.p ≤ c.p := by
    unfold Params.p
    rw [div_le_div_iff₀ (by linarith [hi.1]) (by linarith [ha.1])]
    linarith only [hlow]
  apply Saddle.critical_test ha hα (hc.symm ▸ hq)
  · rw [hd];exact critical_transfer hi hc hlow hC
  rw [hc]
  exact hp.trans hf

theorem source_no_four_critical (hi : p.indefinite) (ha : p.α < 0) (hq : 1/3 ≤ p.q)
    (hC : boundC p ≤ p.C) (hp : 1/2-p.q ≤ p.p) : ¬p.field.upperFour := by
  rintro ⟨m,hm,_,hf⟩
  have he := ((disk_marks p.field).subset_good (Perko.Chart.strong_mark hf)).1
  have hy := (source_remaining hi ha hq hm hf).2.1
  have hv := (hf.trans (p.field.hyperbolic_count m)).trans (source_critical_two hi hq he hy hC hp)
  norm_num at hv

end FourCycles.Params
