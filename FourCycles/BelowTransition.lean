module

public import FourCycles.BelowSecant

@[expose] public section

/-!
# The first maximum of the regular correction (§6.3)

A matched pair forces the correction to decrease somewhere on
the interior. Its slope has the sign of a monic quadratic with
positive value at the section, which determines the first cut.
-/
namespace FourCycles.DoubleParams.Below
open Set
noncomputable section
variable {p : DoubleParams} {x y u m : ℝ}

structure Transition (p : DoubleParams) where
  Y : ℝ
  Yp : 1<Y
  Yk : Y<p.K
  rise : ∀ y ∈ Ioo 1 Y, 0<RS p (δ p-1) y
  stop : RS p (δ p-1) Y=0
  fall : ∀ y, Y<y → ∃ v ∈ Ioo Y y, RS p (δ p-1) v<0

theorem f_cont (hy : y ∈ Ioo 0 p.K) : ContinuousAt (f p) y :=
  (p.S_deriv hy.1).continuousAt.mul (continuousAt_const.add
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hy.2).ne'))

theorem Range.f_d (s : Range p) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    HasDerivAt (f p) (-p.Fd y*RS p (δ p-1) y) y := by
  rw [regular_eq]
  exact (fd p s.hp s.hv.ne' hy.1 hn hy.2).congr_deriv (by ring)

theorem Range.regular_rise (s : Range p) (hj : J p<0) (hc : 3/2<δ p) :
    StrictMonoOn (f p) (Ioc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun _ h =>
    (f_cont ⟨h.1,h.2.trans_lt s.hp.1⟩).continuousWithinAt)
  rw [interior_Ioc]
  intro y hy
  rw [(s.f_d ⟨hy.1,hy.2.trans s.hp.1⟩ hy.2.ne).deriv]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (p.Fd_pos hy.1 (p.A_low s.hp.1 hy.2)))
    (s.low_neg hj hc hy).1

theorem Transition.increasing (t : Transition p) (s : Range p) :
    StrictMonoOn (f p) (Icc 1 t.Y) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ h =>
    (f_cont ⟨zero_lt_one.trans_le h.1,h.2.trans_lt t.Yk⟩).continuousWithinAt)
  rw [interior_Icc]
  intro y hy
  rw [(s.f_d ⟨zero_lt_one.trans hy.1,hy.2.trans t.Yk⟩ hy.1.ne').deriv]
  exact mul_pos (neg_pos.mpr (p.Fd_neg (zero_lt_one.trans hy.1) (p.A_middle ⟨hy.1,hy.2.trans t.Yk⟩)))
    (t.rise y hy)

theorem Range.descends (s : Range p) (hj : J p < 0) (hc : 3/2 < δ p) (g : Graph p m) (hm : m < 1) :
    ∃ y ∈ Ioo 1 (min g.h p.K), RS p (δ p-1) y < 0 := by
  obtain ⟨c,h⟩ := g.low_active s.hp.1 hm
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.force s.hp
  have hip := zero_lt_one.trans hi.1
  have hep := g.lp.trans he.1
  have hia := p.A_middle ⟨hi.1,hi.2.trans_le h.cap⟩
  have hea := p.A_low s.hp.1 he.2
  have hh : p.S i * p.H i ≤ p.S e * p.H e := by
    rw [p.H_eq s.hp hip hia.ne,p.H_eq s.hp hep hea.ne',hf]
    linarith only [hd]
  have h₁ : f p i < p.S i*p.H i := by
    rw [p.H_low]
    exact mul_lt_mul_of_pos_left (by linarith only [div_pos_of_neg_of_neg s.hu (sub_neg.mpr hi.1)]) (p.S_pos hip)
  have h₂ : p.S e*p.H e < f p e := by
    rw [p.H_low]
    exact mul_lt_mul_of_pos_left (by linarith only [div_neg_of_neg_of_pos s.hu (sub_pos.mpr he.2)]) (p.S_pos hep)
  have h₃ := s.regular_rise hj hc ⟨hep,he.2.le⟩ ⟨zero_lt_one,le_rfl⟩ he.2
  have ht := ((h₁.trans_le hh).trans h₂).trans h₃
  have hk := hi.2.trans_le h.cap
  have hs : Icc 1 i ⊆ Ioo 0 p.K := fun _ hy => ⟨zero_lt_one.trans_le hy.1,hy.2.trans_lt hk⟩
  obtain ⟨y,hy,heq⟩ := exists_deriv_eq_slope (f p) hi.1 (fun _ hx => (f_cont (hs hx)).continuousWithinAt)
    (fun _ hx => (s.f_d (hs (Ioo_subset_Icc_self hx)) hx.1.ne').differentiableAt.differentiableWithinAt)
  refine ⟨y,⟨hy.1,lt_min ((hy.2.trans hi.2).trans_le h.top) (hy.2.trans hk)⟩,?_⟩
  rw [(s.f_d (hs (Ioo_subset_Icc_self hy)) hy.1.ne').deriv] at heq
  exact neg_of_mul_neg_right (heq.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hi.1)))
    (neg_pos.mpr (p.Fd_neg (zero_lt_one.trans hy.1) (p.A_middle ⟨hy.1,hy.2.trans hk⟩))).le

private def numerator (p : DoubleParams) (y : ℝ) := (z p y-1)*(z p y-δ p)-J p

private theorem regular_factor (hy : y ∈ Ioo 1 p.K) :
    RS p (δ p-1) y=(a p*(z p y)^2/(z p y-1))*numerator p y := by
  have hu := (sub_pos.mpr (z_middle p hy)).ne'
  unfold RS Regular.S numerator
  field_simp; ring

theorem Range.transition (s : Range p) (hj : J p < 0) (hc : 3/2 < δ p)
    (g : Graph p m) (hm : m<1) : Nonempty (Transition p) := by
  obtain ⟨y,hy,hr⟩ := s.descends hj hc g hm
  have hk := hy.2.trans_le (min_le_right _ _)
  have ha (u : ℝ) (hu : u ∈ Ioo 1 p.K) : 0<a p*(z p u)^2/(z p u-1) := by
    have h := z_middle p hu
    exact div_pos (mul_pos s.ap (sq_pos_of_pos (zero_lt_one.trans h))) (sub_pos.mpr h)
  rw [regular_factor ⟨hy.1,hk⟩] at hr
  have he := neg_of_mul_neg_right hr (ha _ ⟨hy.1,hk⟩).le
  have hd : 0<numerator p 1 := by
    rw [numerator,z_sub_one p s.hp.1.ne,sub_self,mul_zero,zero_div,zero_mul,zero_sub]
    exact neg_pos.mpr hj
  have hq : ContinuousOn (numerator p) (Icc 1 y) := by
    intro x hx
    have h := (zd p (hx.2.trans_lt hk)).continuousAt
    exact (((h.sub continuousAt_const).mul (h.sub continuousAt_const)).sub continuousAt_const).continuousWithinAt
  obtain ⟨Y,hY,h₀⟩ := intermediate_value_Ioo' hy.1.le hq ⟨he,hd⟩
  have hK := hY.2.trans hk
  have hh (x : ℝ) : numerator p x=(z p x-z p Y)*(z p x+z p Y-1-δ p) := by
    unfold numerator at h₀ ⊢
    linear_combination h₀
  rw [hh] at he
  have hl := neg_of_mul_neg_right he (sub_pos.mpr (z_inc p s.hp.1 hY.2 hk)).le
  have neg (x : ℝ) (hx : x<y) : z p x+z p Y-1-δ p<0 := by
    linarith only [hl,z_inc p s.hp.1 hx hk]
  refine ⟨⟨Y,hY.1,hK,?_,?_,?_⟩⟩
  · intro x hx
    have ht : x ∈ Ioo 1 p.K := ⟨hx.1,hx.2.trans hK⟩
    rw [regular_factor ht,hh]
    exact mul_pos (ha _ ht) (mul_pos_of_neg_of_neg (sub_neg.mpr (z_inc p s.hp.1 hx.2 hK)) (neg _ (hx.2.trans hY.2)))
  · rw [regular_factor ⟨hY.1,hK⟩,h₀,mul_zero]
  intro x hx
  obtain ⟨w,hw,hv⟩ := exists_between (lt_min hx hY.2)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hv
  have ht : w ∈ Ioo 1 p.K := ⟨hY.1.trans hw,hy.trans hk⟩
  refine ⟨w,⟨hw,hx⟩,?_⟩
  rw [regular_factor ht,hh]
  exact mul_neg_of_pos_of_neg (ha _ ht)
    (mul_neg_of_pos_of_neg (sub_pos.mpr (z_inc p s.hp.1 hw ht.2)) (neg w hy))

theorem Transition.inside (t : Transition p) (s : Range p) (hj : J p < 0) (hc : 3/2 < δ p)
    (g : Graph p m) (hm : m<1) : t.Y<g.h := by
  obtain ⟨y,hy,hr⟩ := s.descends hj hc g hm
  have hk := hy.2.trans_le (min_le_left _ _)
  by_contra! h
  exact hr.not_ge (t.rise y ⟨hy.1,hk.trans_le h⟩).le
end
end FourCycles.DoubleParams.Below
