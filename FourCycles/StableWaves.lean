module

public import FourCycles.StableSlope
public import FourCycles.StableDilation
public import FourCycles.SourceWaves
public import FourCycles.FirstBarrier

@[expose] public section

/-! # The crest test for the physical saddle chart at an attracting mark -/

namespace FourCycles.One.Stable
open Set Filter Saddle Response.Order
open scoped Topology
noncomputable section

variable {p : Params} {H : p.saddleRange} {m : Plane} {r l n : ℝ}

structure Rows (p : Params) (l n m : ℝ) : Prop where
  low : l ∈ Ioo 0 p.A
  high : p.A < n
  sink : m ∈ Ioo 0 p.A
  zero : p.R m = 0
  below : ∀ y ∈ Ico l m, 0 < p.R y
  above : ∀ y ∈ Ioc m n, p.R y < 0

theorem rows (d : RayData p H m r) (hm : p.field.eval m = 0) (hy : 0 < m.2) (ha : 0 < p.α) :
    Rows p d.v.rows.l d.v.rows.h m.2 := by
  have hpos := Perko.Chart.visit_high (p := chart p) d.w hy
  have hs := Perko.Chart.visit_mark (p := chart p) d.w hm
  obtain ⟨s⟩ := hor.nonempty_span d.w.L (hor_T p)
  have hq (t : ℝ) : (((chart p).backChange.tour d.w.L).z t).2 = (d.w.L.z (-t)).2 := by
    change ((chart p).backChange.map (d.w.L.z ((-1)*t))).2 = _
    rw [neg_one_mul,Perko.Chart.back_apply]
  have hlow : (d.w.L.z s.a).2 ≤ d.v.rows.l := by
    have hi := s.lo (-(d.v.rows.u d.v.rows.l))
    simp only [Perko.Chart.height] at hi
    rw [←hq] at hi
    exact hi.trans_eq (d.v.rows.uy _ (left_mem_Icc.mpr d.v.rows.lh.le))
  have hhigh : d.v.rows.h ≤ (d.w.L.z s.b).2 := by
    have hi := s.hi (-(d.v.rows.u d.v.rows.h))
    simp only [Perko.Chart.height] at hi
    rw [←hq] at hi
    exact (d.v.rows.uy _ (right_mem_Icc.mpr d.v.rows.lh.le)).symm.trans_le hi
  obtain ⟨h₁,h₂⟩ := restoring_signs d.w.L H.2.2.2 hpos s m hs hm
  have he : p.R m.2 = 0 := by
    rw [Params.nullcline_of_mark hy hm,p.field_nullcline hy.ne'] at hm
    exact congrArg Prod.fst hm
  have hp : p.R p.A < 0 := by
    have hh := (lt_div_iff₀ (show 0 < 1+p.A by linarith [H.1])).mp ha
    linarith only [hh]
  have hsnk : m.2 < p.A := by
    by_contra! hx
    rcases hx.eq_or_lt with heq | hh
    · rw [←heq] at he; exact hp.ne he
    exact hp.not_ge (h₁ _ ⟨hlow.trans d.v.middle.1.le,hh⟩).le
  exact ⟨⟨d.v.rows.low,d.v.middle.1⟩,d.v.middle.2,⟨hy,hsnk⟩,he,
    fun _ h => h₁ _ ⟨hlow.trans h.1,h.2⟩,fun _ h => h₂ _ ⟨h.1,h.2.trans hhigh⟩⟩

theorem flights (d : RayData p H m r) (hm : p.field.eval m = 0) (hy : 0 < m.2) :
    Nonempty (Flights p) := by
  have hs := Perko.Chart.visit_mark (p := chart p) d.w hm
  obtain ⟨a⟩ := nonempty_twoArcs_of_range H.1 H.2.2.2 d.w.L hy hs
  exact ⟨a.paired H⟩

variable {M : ℝ} (a : Waves p l n r) (hr : Rows p l n M) (hp : Conditions p)

include hr hp
theorem joined : a.e.Joined a.i := by
  have interior {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) : 0 < a.e.W u ↔ height p M < u := by
    obtain ⟨h₁,h₂,he,_⟩ := Saddle.left_spec p hp.range hr.low.1 hr.low.2 (a.he ▸ hu)
    have hy := hr.low.1.trans_le h₁
    have hl : (left p u-p.A)*(1+left p u)<0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr h₂) (by linarith)
    rw [a.we,Function.comp_apply,Saddle.W,lt_div_iff_of_neg hl,zero_mul]
    have ht := neg_neg_of_pos (S_pos p hy)
    constructor
    · intro hpos
      have hgt := pos_of_mul_neg_right hpos ht.le
      have hlt : left p u < M := by
        by_contra! hn
        rcases hn.eq_or_lt with h | h
        · rw [←h,hr.zero] at hgt;exact lt_irrefl _ hgt
        exact hgt.not_ge (hr.above _ ⟨h,(h₂.trans hr.high).le⟩).le
      exact ((height_anti p hp.range) ⟨hy,h₂.le⟩ ⟨hr.sink.1,hr.sink.2.le⟩ hlt).trans_eq he
    intro hg
    have hlt : left p u < M := by
      by_contra! hn
      exact (hg.trans_eq he.symm).not_ge
        ((height_anti p hp.range).antitoneOn ⟨hr.sink.1,hr.sink.2.le⟩ ⟨hy,h₂.le⟩ hn)
    exact mul_neg_of_neg_of_pos ht (hr.below _ ⟨h₁,hlt⟩)
  refine ⟨a.rpos,a.plus.symm,a.minus.symm,?_,?_,?_⟩
  · have ht : Tendsto a.e.U (𝓝[<] r) (𝓝 0) := by
      rw [←a.e.zero]
      exact (a.e.Uc _ (right_mem_Icc.mpr a.rpos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT a.rpos) Ioo_subset_Icc_self))
    have hpos := height_pos p hp.range hr.sink.1 hr.sink.2.ne
    filter_upwards [Ioo_mem_nhdsLT a.rpos,ht.eventually (eventually_lt_nhds hpos)] with t ht hlt
    exact le_of_not_gt fun h => hlt.not_ge
      ((interior (Ioo_subset_Ioc_self (a.e.Umem ht))).mp h).le
  · intro x hx
    obtain ⟨hl,hh,_,_⟩ := Saddle.right_spec p hp.range hr.high (a.hi ▸ hx)
    have hy := hp.A.trans hl
    rw [a.wi,Function.comp_apply,Saddle.W]
    exact div_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (S_pos p hy))
      (hr.above _ ⟨hr.sink.2.trans hl,hh⟩)) (mul_pos (sub_pos.mpr hl) (by linarith))
  intro x hx he y hy
  exact (interior ⟨hx.1.trans hy.1,hy.2⟩).mpr
    (((interior (Ioo_subset_Ioc_self hx)).mp he).trans hy.1)

theorem falls : UpperFalls a.e.S p.γ (a.e.U 0) := by
  intro u v hu huv hv he
  obtain ⟨hl,hh,heq,_⟩ := Saddle.left_spec p hp.range hr.low.1 hr.low.2
    (show u ∈ Ioc 0 (height p l) from ⟨hu,huv.le.trans (hv.trans_eq a.he)⟩)
  obtain ⟨hl',hh',heq',_⟩ := Saddle.left_spec p hp.range hr.low.1 hr.low.2
    (show v ∈ Ioc 0 (height p l) from ⟨hu.trans huv,hv.trans_eq a.he⟩)
  have hlt : left p v < left p u := by
    by_contra! hn
    have hx := (height_anti p hp.range).antitoneOn
      ⟨hr.low.1.trans_le hl,hh.le⟩ ⟨hr.low.1.trans_le hl',hh'.le⟩ hn
    rw [heq,heq'] at hx
    exact huv.not_ge hx
  rw [a.se] at he ⊢
  exact (upward hp (hr.low.1.trans_le hl') hlt hh he le_rfl).le

theorem left_d {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) :
    HasDerivAt a.e.S (deriv (Saddle.slope p) (left p u) / heightD p (left p u)) u := by
  obtain ⟨hl,hh,_,he⟩ := Saddle.left_spec p hp.range hr.low.1 hr.low.2 (a.he ▸ hu)
  rw [a.se,div_eq_mul_inv]
  exact (slope_d hp (hr.low.1.trans_le hl) hh.ne).differentiableAt.hasDerivAt.comp u he

theorem right_d {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    HasDerivAt a.i.S (deriv (Saddle.slope p) (right p u) / heightD p (right p u)) u := by
  obtain ⟨hl,_,_,he⟩ := Saddle.right_spec p hp.range hr.high (a.hi ▸ hu)
  rw [a.si,div_eq_mul_inv]
  exact (slope_d hp (hp.A.trans hl) hl.ne').differentiableAt.hasDerivAt.comp u he

theorem above {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    {u t : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) (ht : F p p.A ≤ t) :
    p.γ*(u-t) < a.i.W u := by
  obtain ⟨hl,_,he,_⟩ := Saddle.right_spec p hp.range hr.high (a.hi ▸ hu)
  have hx := hp.A.trans hl
  have ha : b.ρ < p.A := (sub_neg.mp hd).trans_eq h.A
  have hq := hp.q
  have hg : 0 < p.γ := by rw [←Positive.gamma_eq];exact (Positive.gamma_bounds hq).1
  have hc : 0 < Positive.correction p (right p u) := by
    rw [h.correction_eq]
    exact mul_pos (mul_pos b.u_pos (sub_pos.mpr (ha.trans hl))) (add_pos hx b.S_pos)
  rw [height_eq p (by linarith : p.q ≠ -1)] at he
  rw [a.wi,Function.comp_apply,Positive.correction_force p hq (sub_pos.mp hp.k) hp.A hx hl.ne']
  exact (show p.γ*(u-t) ≤ -p.γ*F p (right p u) by
    linarith only [mul_le_mul_of_nonneg_left ht hg.le,congrArg (p.γ*·) he]).trans_lt
    (lt_add_of_pos_right _ (div_pos (mul_pos (S_pos p hx) hc) (mul_pos (sub_pos.mpr hl) (by linarith))))

theorem no_crest {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    (hstart : ∀ t ν, a.e.Last a.i t ν → F p p.A ≤ a.i.U t)
    (hcrest : ∀ t ν i j, ¬a.e.Crest a.i t ν i j) :
    ∀ t ∈ Ioo 0 r, a.e.z t < a.i.z t := by
  intro t ht
  by_contra! hv
  obtain ⟨s,ν,hs⟩ := (joined a hr hp).last ht hv
  have hq := hp.q
  have hg : 0 ≤ p.γ := by rw [←Positive.gamma_eq];exact (Positive.gamma_bounds hq).1.le
  obtain ⟨i,j,hc⟩ := hs.crest hg (falls a hr hp)
    (fun y hy => above a hr hp h hd ⟨(a.i.Umem hs.mem).1.trans hy.1,hy.2⟩ (hstart _ _ hs))
    (fun _ hu => (left_d a hr hp hu).differentiableAt)
    (fun _ hu => (right_d a hr hp hu).differentiableAt)
  exact hcrest _ _ _ _ hc

theorem ordered_large {b : Positive.Profile} (h : Positive.Represents p b) (hd : b.d < 0)
    (ht : threshold p ≤ p.p) (hcrest : ∀ t ν i j, ¬a.e.Crest a.i t ν i j) :
    ∀ t ∈ Ioo 0 r, a.e.z t < a.i.z t := by
  have hi := (station_index hp.range hp.q).mp (hp.large ht).2.le
  have hz := div_le_div_of_nonneg_left hp.k.le hp.q (show p.q ≤ 1+p.q by linarith)
  have hh := initial_nonpos hp.range hp.q hp.k (hz.trans hi)
  exact no_crest a hr hp h hd (fun _ _ hs => hh.trans (a.i.Umem hs.mem).1.le) hcrest

/-- The row positions of a possible adverse maximum. -/
structure Peak (p : Params) (ν x y : ℝ) : Prop where
  nu : ν ∈ Ioo 0 1
  left : x ∈ Ioo 0 p.A
  right : p.A < y
  eqn : Saddle.slope p x = Saddle.slope p y
  height : ν*height p y < height p x
  order : W p x ≤ ν*W p y
  curvature : deriv (Saddle.slope p) y / heightD p y ≤
    ν*(deriv (Saddle.slope p) x / heightD p x)

theorem peak {s ν i j : ℝ} (h : a.e.Crest a.i s ν i j) :
    Peak p ν (left p i) (right p j) := by
  have hi : i ∈ Ioc 0 (a.e.U 0) := ⟨(a.e.Umem h.mem).1.trans h.left.1,h.left.2⟩
  have hj : j ∈ Ioc 0 (a.i.U 0) := ⟨(a.i.Umem h.mem).1.trans h.right.1,h.right.2⟩
  obtain ⟨hl,hh,he,_⟩ := Saddle.left_spec p hp.range hr.low.1 hr.low.2 (a.he ▸ hi)
  obtain ⟨hl',hh',he',_⟩ := Saddle.right_spec p hp.range hr.high (a.hi ▸ hj)
  refine ⟨⟨h.nu,h.toLast.nu_lt⟩,⟨hr.low.1.trans_le hl,hh⟩,hl',?_,?_,?_,?_⟩
  · simpa only [a.si,a.se,Function.comp_apply] using h.eqn
  · rw [he,he'];exact h.height
  · simpa only [a.wi,a.we,Function.comp_apply] using h.ordering
  rw [←(left_d a hr hp hi).deriv,←(right_d a hr hp hj).deriv]
  exact h.curvature

omit hr

theorem curvature (d : RayData p H m r) (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hn : deriv (rayReturn p.field m) r = 1) (hq : p.q ≠ -1)
    (hz : ∀ t ∈ Ioo 0 d.time, (d.waves hq hn).e.z t < (d.waves hq hn).i.z t) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  let w := d.waves hq hn
  have hg : p.γ < 1/4 := by rw [←Positive.gamma_eq];exact (Positive.gamma_bounds hp.q).2
  have hl := falls w (rows d hm hy hp.alpha) hp
  have hu : d.i.curve.Upward := by
    intro s t hs hst ht b hb hi
    change b < w.e.input s at hi
    change b ≤ w.e.input t
    have hs' : s ∈ Ioo 0 d.time := ⟨hs,hst.trans ht⟩
    have ht' : t ∈ Ioo 0 d.time := ⟨hs.trans hst,ht⟩
    rw [w.e.value _ hs'] at hi
    rw [w.e.value _ ht']
    exact hi.le.trans (hl _ _ (w.e.Umem ht').1
      (w.e.falling (Ioo_subset_Icc_self hs') (Ioo_subset_Icc_self ht') hst)
      (w.e.Umem hs').2.le ((hg.le.trans hb).trans hi.le))
  obtain ⟨t,ht,ht'⟩ := exists_between w.rpos
  have hv := (d.i.curve.first_variation (d.o.curve.take (d.duration hn).le)
    hu (right_mem_Ioc.mpr w.rpos) (fun t h => (hz t h).le)).2 ⟨t,⟨ht,ht'⟩,hz t ⟨ht,ht'⟩⟩
  obtain ⟨k,hk,he⟩ := d.curvature hn
  rw [he]
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr hv)

end
end FourCycles.One.Stable
