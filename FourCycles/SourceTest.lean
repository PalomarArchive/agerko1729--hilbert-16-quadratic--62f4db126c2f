module

public import FourCycles.SourceSample
public import FourCycles.SourceTwoPotential

@[expose] public section

/-! # The strong-source response on the entire low-index range (§§10.4 and 11.3–11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)
include s

theorem s_cap (hq : p.q ≤ p.p) {x : ℝ} (hx : x ∈ Ioo 0 p.A)
    (hz : z x < s.w.b) : slope p x < p.γ := by
  have hr := z_order hx.1 hx.2
  have hD := s.pole_left hr hq
  have h₁ := z_mem hx.1
  have hneg : s.poleRatio (z x) < 0 := by
    unfold poleRatio
    have := sub_pos.mpr s.one
    have := sub_pos.mpr h₁.2
    have := sub_pos.mpr (h₁.2.trans s.c)
    exact div_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg this (sub_neg.mpr hz)) (sq_pos_of_neg (sub_neg.mpr hr)))
  rw [s.slope_ratio hx.1 hx.2.ne hz.ne]
  exact sub_lt_self _ (mul_pos (mul_pos (sub_pos.mpr s.one) (s.Z_pos h₁ (.inl ⟨hr,hz⟩)))
    (add_pos_of_pos_of_nonneg s.hβ (mul_nonneg_of_nonpos_of_nonpos s.α hneg.le)))

theorem past_peak (ha : p.α < 0) (hp : eta p ≤ p.p) (hw : CubicWeak s.w) : ResponseTest p := by
  have hq : p.q ≤ p.p := by unfold eta at hp;linarith [s.h.hi]
  intro l n m r hr _ a
  refine ⟨.inr ?_,s.after_sample ha hp ?_ ?_ hr a⟩
  · intro u v hu huv hv c hc he
    have hu' : u ∈ Ioo 0 r := ⟨hu,huv.trans hv⟩
    have hv' : v ∈ Ioo 0 r := ⟨hu.trans huv,hv⟩
    obtain ⟨h₁,h₂⟩ := a.interior_y hr s.h.reg (Ioo_subset_Ioc_self (a.i.Umem hu'))
    obtain ⟨h₃,h₄⟩ := a.interior_y hr s.h.reg (Ioo_subset_Ioc_self (a.i.Umem hv'))
    have hpos : right p (a.i.U v) < right p (a.i.U u) := by
      apply ((height_mono p s.h.reg).lt_iff_lt h₃.le h₁.le).mp
      rw [h₂,h₄]
      exact a.i.falling (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hv') huv
    rw [a.i.value _ hu',a.si,Function.comp_apply] at he
    rw [a.i.value _ hv',a.si,Function.comp_apply]
    exact he.le.trans (s.high_slope hw hq h₃ hpos (by linarith only [he,hc]))
  · intro u v d x hx
    obtain ⟨u',hu',_,_,_,_,hz⟩ := s.flat_sample hw d
    exact s.s_cap hq ⟨hx.1,hx.2.trans_lt d.low.2⟩ ((z_order hx.1 (hx.2.trans_lt hu'.1)).trans hz)
  intro u v d x y ν hx hy hν hoff hd hs
  obtain ⟨u',hu',v',hv',he,hz,hzu⟩ := s.flat_sample hw d
  have hL : x ∈ Ioo 0 p.A := ⟨hx.1,hx.2.trans d.low.2⟩
  have hR := d.high.trans hy
  have hl := (z_order hx.1 (hx.2.trans hu'.1)).trans hzu
  have hg := s.s_cap hq hL hl
  have hh := (height_anti p s.h.reg) (Ioo_subset_Ioc_self d.low)
    ⟨d.low.1.trans hu'.1,hu'.2.le⟩ hu'.1
  have hheight : ν*(height p x-height p u') < height p y-height p v' := by
    linarith only [hoff,d.height,he,mul_pos (sub_pos.mpr hν.2) (sub_pos.mpr hh)]
  have hlog := s.after_z hw hx.1 (hx.2.trans hu'.1) hu'.2 hv'.1 (hv'.2.trans hy)
    hν.1 hheight hz (s.zone_order ha hq hL hR hd hs)
  have h₁ := s.c_left ha hq hL hl
  have h₂ := s.c_right ha hq hR hd (hw.low.trans (z_order s.h.reg.1 hR))
  rw [hs] at h₂
  linarith only [h₁,mul_lt_mul_of_pos_left h₂ hν.1,mul_lt_mul_of_neg_left hlog (sub_neg.mpr hg)]

end FourCycles.Saddle.CommonSource
namespace FourCycles.Saddle

theorem LowIndex.response {p : Params} (hi : LowIndex p) (ha : p.α < 0) : ResponseTest p := by
  rcases le_or_gt p.p p.pStar with h|h
  · exact WaveTest.response (hi.bounded_test ha h)
  have hp : eta p ≤ p.p := by unfold eta Params.pStar Params.k at *;linarith [hi.hi]
  intro l n m r hr hm a
  obtain ⟨s⟩ := hi.source ha.le hm
  rcases le_or_gt p.p s.w.b with hl|hl
  · exact WaveTest.response (s.before_peak ha hp hl) hr hm a
  exact s.past_peak ha hp (s.weak_shape hm hl) hr hm a

theorem LowIndex.neutral {p : Params} (hi : LowIndex p) (ha : p.α < 0)
    {m : Plane} {r : ℝ} (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) : 0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  obtain ⟨d⟩ := ray_data p hi.reg hm hy hr hf
  let a := d.waves hi.index hn
  obtain ⟨he,hg⟩ := hi.response ha (d.rows hm hy ha) (d.is_match hm hy) a
  apply d.curvature_pos hn
  let c := d.o.curve.take (d.duration hn).le
  rcases he with h|h
  · exact Response.Order.Varying.low.compare_from_below c d.i.curve h a.rpos hg
  obtain ⟨t,ht,ht'⟩ := exists_between a.rpos
  exact (c.first_variation d.i.curve h (right_mem_Ioc.mpr a.rpos) (fun t ht => (hg t ht).le)).2
    ⟨t,⟨ht,ht'⟩,hg _ ⟨ht,ht'⟩⟩

end FourCycles.Saddle
