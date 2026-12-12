module

public import FourCycles.StableNarrowPeak
public import FourCycles.StablePoleSample
public import FourCycles.StableWide

@[expose] public section

/-! # The small-ratio neutral comparison and the combined opposite-root test -/

namespace FourCycles.One.Stable
open Set
noncomputable section

variable {p : Params} {l n r M b c : ℝ}

namespace Power

theorem Range.origin (w : Range p b c) (a : Saddle.Waves p l n r)
    (hl : l ∈ Ioo 0 p.A) (hr : p.A < n) (ha : 0 < p.α) (hs : p.A ≤ b)
    {t ν : ℝ} (h : a.e.Last a.i t ν) :
    ∃ u ∈ Ioo 0 p.A, ∃ v ∈ Ioo b c, ζ p.A b c u < ζ p.A b c v ∧
      Saddle.height p u < a.e.U t ∧ Saddle.height p v < a.i.U t ∧
      ν*(a.i.U t-Saddle.height p v) ≤ a.e.U t-Saddle.height p u := by
  obtain ⟨s,hz,hgap⟩ := w.earlier a hl hr ha hs h
  have hs' : s ∈ Ioo 0 r := ⟨h.mem.1.trans hz.1,hz.2⟩
  let u := Saddle.left p (a.e.U s)
  let v := Saddle.right p (a.i.U s)
  obtain ⟨hu,hu',hu'',_⟩ := Saddle.left_spec p w.H hl.1 hl.2 (a.he ▸ Ioo_subset_Ioc_self (a.e.Umem hs'))
  obtain ⟨hv,_,hv'',_⟩ := Saddle.right_spec p w.H hr (a.hi ▸ Ioo_subset_Ioc_self (a.i.Umem hs'))
  have hU : u ∈ Ioo 0 p.A := ⟨hl.1.trans_le hu,hu'⟩
  change p.A < v at hv
  have h₀ := w.H.1.trans hv
  have hpos : 0 < ζ p.A b c v := ((w.rows hs).zleft hU).trans hgap
  have hV : v ∈ Ioo b c := by
    have ht := pos_of_mul_pos_right hpos (by positivity : 0 ≤ v^2/(1+v)^3)
    have hv' : 0 < (v-b)*(c-v) := (div_pos_iff_of_pos_right (sub_pos.mpr hv)).mp ht
    rcases mul_pos_iff.mp hv' with hf|hf
    · exact ⟨sub_pos.mp hf.1,sub_pos.mp hf.2⟩
    linarith [w.bc,hf.1,hf.2]
  refine ⟨u,hU,v,hV,hgap,?_⟩
  change Saddle.height p u = a.e.U s at hu''
  change Saddle.height p v = a.i.U s at hv''
  rw [hu'',hv'']
  have hL := h.line (left_mem_Icc.mpr h.mem.2.le) (Ioo_subset_Icc_self hz) hz.1
  exact ⟨a.e.falling (Ioo_subset_Icc_self h.mem) (Ioo_subset_Icc_self hs') hz.1,
    a.i.falling (Ioo_subset_Icc_self h.mem) (Ioo_subset_Icc_self hs') hz.1,by linarith⟩

theorem Range.start (w : Range p b c) (a : Saddle.Waves p l n r)
    (hl : l ∈ Ioo 0 p.A) (hr : p.A < n) (ha : 0 < p.α)
    {t ν : ℝ} (h : a.e.Last a.i t ν) : Saddle.F p p.A ≤ a.i.U t := by
  rcases le_total b p.A with hs|hs
  · exact (w.beyond (w.bot.le.trans hs)).le.trans (a.i.Umem h.mem).1.le
  obtain ⟨u,hu,v,hv,hz,hi,hj,hh⟩ := w.origin a hl hr ha hs h
  rw [Saddle.height_eq p (by linarith [w.q])] at hj
  linarith only [hj,w.beyond (w.bot.le.trans hv.1.le)]

theorem Range.no_crest (w : Range p b c) (a : Saddle.Waves p l n r)
    (hr : Stable.Rows p l n M) (hp : Conditions p)
    {t ν i j : ℝ} (h : a.e.Crest a.i t ν i j) : False := by
  have v := peak a hr hp h
  rcases le_total b p.A with hs|hs
  · exact w.no_peak hp hs v
  obtain ⟨u,hu,y,hy,hz,hi,hj,hh⟩ := w.origin a hr.low hr.high hp.alpha hs h.toLast
  have he := (Saddle.left_spec p w.H hr.low.1 hr.low.2
    ⟨(a.e.Umem h.mem).1.trans h.left.1,h.left.2.trans_eq a.he⟩).2.2.1
  have hf := (Saddle.right_spec p w.H hr.high
    ⟨(a.i.Umem h.mem).1.trans h.right.1,h.right.2.trans_eq a.hi⟩).2.2.1
  have hu' : Saddle.left p i < u := lt_of_not_ge fun hle =>
    (hi.trans h.left.1).not_ge (he.ge.trans ((Saddle.height_anti p w.H).antitoneOn
      (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self v.left) hle))
  have hy' : y < Saddle.right p j := lt_of_not_ge fun hle =>
    (hj.trans h.right.1).not_ge (hf.ge.trans ((Saddle.height_mono p w.H).monotoneOn
      v.right.le (hs.trans hy.1.le) hle))
  apply w.exclude hp.alpha.le v (v.left.2.trans_le hs) (hy.1.trans hy')
  intro hc hd
  apply (w.rows hs).comparison h.nu v.left ⟨hy.1.trans hy',hc⟩ ⟨hu',hu.2⟩ ⟨hy.1,hy'⟩ _ hz hd
  rw [he,hf]
  linarith only [hh,h.aligned]

end Power

variable {v : Positive.Profile} {m : Plane} {H : p.saddleRange}

theorem small_curvature (h : Positive.Represents p v) (hd : v.d < 0)
    (hq : 1/3 < p.q) (ha : p.p < threshold p)
    (d : Saddle.RayData p H m r) (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hn : deriv (rayReturn p.field m) r = 1) : iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨s⟩ := flights d hm hy
  have hp := Conditions.of_match h hd s
  obtain ⟨hP,hJ,_⟩ := sink_occupation h hd s
  obtain ⟨b,c,w⟩ := Power.of_occupation h (hP.trans hJ) hq ha
  have hne : p.q ≠ -1 := by linarith
  let a := d.waves hne hn
  have hr := rows d hm hy hp.alpha
  exact curvature hp d hm hy hn hne
    (no_crest a hr hp h hd (fun _ _ he => w.start a hr.low hr.high hp.alpha he)
      (fun _ _ _ _ he => w.no_crest a hr hp he))

/-- Strict outward curvature at every neutral attracting opposite-root
match under the tilt hypothesis (§9). -/
theorem opposite_curvature (h : Positive.Represents p v) (hd : v.d < 0)
    (hs : tilt p ∨ 1+4*p.k*p.C ≤ 0)
    (d : Saddle.RayData p H m r) (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hn : deriv (rayReturn p.field m) r = 1) : iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  by_cases ht : p.q ≤ 1/3 ∨ threshold p ≤ p.p
  · rcases hs with hs|hs
    · exact large_curvature h hd ht hs d hm hy hn
    exact single_large_curvature h hd ht hs d hm hy hn
  push Not at ht
  exact small_curvature h hd ht.1 ht.2 d hm hy hn

end
end FourCycles.One.Stable
