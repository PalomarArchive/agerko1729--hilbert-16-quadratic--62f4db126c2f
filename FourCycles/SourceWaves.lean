module

public import FourCycles.WaveWeighted
public import FourCycles.SaddleFolding
public import FourCycles.SaddleRayCurve
public import FourCycles.ResponseQuarter
public import FourCycles.SourceCompare

@[expose] public section

/-! # The weighted test for a physical source return (§§10.4 and 11) -/

noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Response.Order.Varying

theorem low.compare_from_below {r : ℝ} (p q : Varying r) (h : q.low) (hr : 0 < r)
    (hz : ∀ t ∈ Ioo 0 r, p.z t < q.z t) : q.T r < p.T r := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : 1/(2*p.z t)*(p.T t-q.T t) < p.difference q t := by
    have hu := Ioo_subset_Ioc_self ht
    have hh := q.of_above_star hu (h.T_le q hu) (p.zmem _ hu) (q.zmem _ hu) (hz _ ht)
    unfold difference velocity at *
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  exact (p.compare q p (right_mem_Ioc.mpr hr) (fun t h => (hd t h).le)).2
    ⟨t,⟨ht,ht'⟩,hd t ⟨ht,ht'⟩⟩

end FourCycles.Response.Order.Varying

namespace FourCycles.Saddle

open Response.Order

structure SourceRows (p : Params) (l n m : ℝ) : Prop where
  low : l ∈ Ioo 0 p.A
  high : p.A < n
  source : p.A < m
  zero : p.R m = 0
  below : ∀ y ∈ Ico l m, 0 < p.R y
  above : ∀ y ∈ Ioc m n, p.R y < 0

namespace RayData

variable {p : Params} {H : p.saddleRange} {m : Plane} {r : ℝ} (d : RayData p H m r)

theorem low_eq : (Measure.lower p).y d.i.v.h = d.v.rows.l := by
  have he : d.i.v.h = p.A-d.v.rows.l := d.i.height
  rw [he]
  change p.A+(-1)*(p.A-d.v.rows.l) = _
  ring

theorem high_eq : (Measure.upper p).y d.o.v.h = d.v.rows.h := by
  have he : d.o.v.h = d.v.rows.h-p.A := d.o.height
  rw [he]
  change p.A+1*(d.v.rows.h-p.A) = _
  ring

include d in
theorem is_match (hm : p.field.eval m = 0) (hy : 0 < m.2) : matched p := by
  have hs := Perko.Chart.visit_mark (p := chart p) d.w hm
  obtain ⟨a⟩ := nonempty_twoArcs_of_range H.1 H.2.2.2 d.w.L hy hs
  exact (a.paired H).matched

theorem rows (hm : p.field.eval m = 0) (hy : 0 < m.2) (ha : p.α < 0) :
    SourceRows p d.v.rows.l d.v.rows.h m.2 := by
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
  have hp : 0 < p.R p.A := by
    have hh := (div_lt_iff₀ (show 0 < 1+p.A by linarith [H.1])).mp ha
    linarith only [hh]
  have hsrc : p.A < m.2 := by
    by_contra! hx
    rcases hx.eq_or_lt with heq | hh
    · rw [heq] at he; exact hp.ne' he
    exact hp.not_ge (h₂ _ ⟨hh,d.v.middle.2.le.trans hhigh⟩).le
  exact ⟨⟨d.v.rows.low,d.v.middle.1⟩,d.v.middle.2,hsrc,he,
    fun _ h => h₁ _ ⟨hlow.trans h.1,h.2⟩,fun _ h => h₂ _ ⟨h.1,h.2.trans hhigh⟩⟩

end RayData

structure Waves (p : Params) (l n r : ℝ) where
  i : Wave r
  e : Wave r
  rpos : 0 < r
  plus : i.p r = e.p r
  minus : i.n r = e.n r
  hi : i.U 0 = height p n
  he : e.U 0 = height p l
  wi : i.W = W p ∘ right p
  we : e.W = W p ∘ left p
  si : i.S = slope p ∘ right p
  se : e.S = slope p ∘ left p

namespace Waves
variable {p : Params} {l n r m : ℝ} (a : Waves p l n r) (hr : SourceRows p l n m)
    (hp : p.saddleRange)
include hr hp

theorem left_spec {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) :
    left p u ∈ Ico l p.A := by
  obtain ⟨h₁,h₂,_⟩ := Saddle.left_spec p hp hr.low.1 hr.low.2 (a.he ▸ hu)
  exact ⟨h₁,h₂⟩

theorem right_spec {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    right p u ∈ Ioc p.A n := by
  obtain ⟨h₁,h₂,_⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ hu)
  exact ⟨h₁,h₂⟩

theorem exterior_pos {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) : 0 < a.e.W u := by
  have hh := a.left_spec hr hp hu
  have hx := hr.low.1.trans_le hh.1
  have hv := hr.below _ ⟨hh.1,hh.2.trans hr.source⟩
  rw [a.we,Function.comp_apply,W]
  exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hx)) hv)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hh.2) (by linarith))

theorem interior_pos {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    0 < a.i.W u ↔ height p m < u := by
  obtain ⟨h₁,h₂,he,_⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ hu)
  have hy := hp.1.trans h₁
  have hl : 0 < (right p u-p.A)*(1+right p u) := mul_pos (sub_pos.mpr h₁) (by linarith)
  rw [a.wi,Function.comp_apply,W,div_pos_iff_of_pos_right hl]
  have ht := neg_neg_of_pos (S_pos p hy)
  constructor
  · intro hpos
    have hneg := neg_of_mul_pos_right hpos ht.le
    have hlt : m < right p u := by
      by_contra! hn
      rcases hn.eq_or_lt with h | h
      · rw [h,hr.zero] at hneg;exact lt_irrefl _ hneg
      exact hneg.not_ge (hr.below _ ⟨(hr.low.2.trans h₁).le,h⟩).le
    exact ((height_mono p hp) hr.source.le h₁.le hlt).trans_eq he
  intro hg
  have hlt := ((height_mono p hp).lt_iff_lt hr.source.le h₁.le).mp (hg.trans_eq he.symm)
  exact mul_pos_of_neg_of_neg ht (hr.above _ ⟨hlt,h₂⟩)

theorem joined : a.i.Joined a.e := by
  refine ⟨a.rpos,a.plus,a.minus,?_,fun _ h => a.exterior_pos hr hp h,?_⟩
  · have ht : Tendsto a.i.U (𝓝[<] r) (𝓝 0) := by
      rw [←a.i.zero]
      exact (a.i.Uc _ (right_mem_Icc.mpr a.rpos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT a.rpos) Ioo_subset_Icc_self))
    have hpos := height_pos p hp (hp.1.trans hr.source) hr.source.ne'
    filter_upwards [Ioo_mem_nhdsLT a.rpos,ht.eventually (eventually_lt_nhds hpos)] with t ht hlt
    exact le_of_not_gt fun h => hlt.not_ge
      ((a.interior_pos hr hp (Ioo_subset_Ioc_self (a.i.Umem ht))).mp h).le
  intro x hx he y hy
  exact (a.interior_pos hr hp ⟨hx.1.trans hy.1,hy.2⟩).mpr
    (((a.interior_pos hr hp (Ioo_subset_Ioc_self hx)).mp he).trans hy.1)

end Waves

namespace RayData

variable {p : Params} {H : p.saddleRange} {m : Plane} {r : ℝ} (d : RayData p H m r)
  (hq : p.q ≠ -1) (hn : deriv (rayReturn p.field m) r = 1)

def waves : Waves p d.v.rows.l d.v.rows.h d.time where
  i := d.o.wave (Measure.outer d.o H hq) (d.duration hn)
  e := d.i.wave (Measure.inner d.i H hq (d.low_eq.symm ▸ d.v.rows.low)) rfl
  rpos := d.i.v.duration_pos
  plus := by
    change d.o.v.p d.time = d.i.v.p d.time
    exact ((congrArg d.o.v.p (d.duration hn)).trans d.o.v.speed_start.1).trans d.i.v.speed_start.1.symm
  minus := by
    change d.o.v.n d.time = d.i.v.n d.time
    have he := d.s.o.landing.trans d.s.i.landing.symm
    exact (((congrArg d.o.v.n (d.duration hn)).trans d.o.v.speed_start.2).trans
      (congrArg (fun x => Real.sqrt (2*x)) he)).trans d.i.v.speed_start.2.symm
  hi := by
    change height p ((Measure.upper p).y (d.o.v.X 0)) = _
    rw [d.o.v.Xstop,d.high_eq]
  he := by
    change height p ((Measure.lower p).y (d.i.v.X 0)) = _
    rw [d.i.v.Xstop,d.low_eq]
  wi := rfl
  we := rfl
  si := rfl
  se := rfl

theorem ordered (hl : ∀ u ∈ Ioc 0 ((d.waves hq hn).e.U 0), (d.waves hq hn).e.S u ≤ 1/4)
    (hz : ∀ t ∈ Ioo 0 d.time, (d.waves hq hn).i.z t < (d.waves hq hn).e.z t) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  let a := d.waves hq hn
  have hlow : d.i.curve.low := by
    intro t ht
    change a.e.input t ≤ _
    rw [a.e.value _ ht]
    exact hl _ (Ioo_subset_Ioc_self (a.e.Umem ht))
  exact d.curvature_pos hn (Varying.low.compare_from_below (d.o.curve.take (d.duration hn).le)
    d.i.curve hlow a.rpos hz)

theorem weighted (hm : p.field.eval m = 0) (hy : 0 < m.2) (ha : p.α < 0) {γ : ℝ}
    (hc : (d.waves hq hn).i.Curved (d.waves hq hn).e γ)
    (hb : ∀ i j μ, ¬ (d.waves hq hn).i.Bad (d.waves hq hn).e i j μ) :
    0 < iteratedDeriv 2 (rayReturn p.field m) r :=
  d.ordered hq hn (fun _ h => (hc.cap _ h).trans hc.quarter)
    (((d.waves hq hn).joined (d.rows hm hy ha) H).order hc hb)

end RayData
end FourCycles.Saddle
