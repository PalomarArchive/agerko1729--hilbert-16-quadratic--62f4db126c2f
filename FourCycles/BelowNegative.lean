module

public import FourCycles.BelowSecant
public import FourCycles.BranchClock

@[expose] public section

/-!
# The earlier-height comparison when J is negative

Freeze the interior pole coefficient at a candidate equality
of slopes. The resulting regular function starts below the
exterior regular slope and has a larger terminal secant.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.Below
noncomputable section
open Excursion
variable {p : DoubleParams} {r x t : ℝ}

namespace Range
variable (s : Range p) {y : ℝ}
include s

theorem pole (hy : floor p < y) (hn : y ≠ 1) (hK : y < p.K) :
    (if y < 1 then 0 < Φ p y else Φ p y < 0) ∧
    DifferentiableAt ℝ (Φ p) y ∧ 0 < deriv (Φ p) y := by
  have hb : 0 < p.b 1 y := div_pos (by dsimp [k]; linarith only [bpos p s.hq hy])
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  have hv := mul_pos s.rp hb
  have hz := sub_ne_zero.mpr (z_ne p s.hp.1 hn hK).symm
  have hd := ((bd p hn).const_mul (Below.r p)).div ((zd p hK).const_sub 1) hz
  change HasDerivAt (Φ p) _ y at hd
  have hg : -(p.q*y+2-p.q) < 0 := by linarith only [bpos p s.hq hy]
  obtain ⟨hf,hw⟩ : (if y < 1 then 0 < Φ p y else Φ p y < 0) ∧
      0 < Below.r p*b' p y*(1-z p y) := by
    split_ifs with h
    · have ht := sub_pos.mpr (z_low p s.hp.1 h)
      have hw : 0 < b' p y := div_pos_of_neg_of_neg hg (Odd.pow_neg (by decide) (sub_neg.mpr h))
      exact ⟨div_pos hv ht,mul_pos (mul_pos s.rp hw) ht⟩
    have ht := (le_of_not_gt h).lt_of_ne hn.symm
    have hu := sub_neg.mpr (z_middle p ⟨ht,hK⟩)
    have hw : b' p y < 0 := div_neg_of_neg_of_pos hg (pow_pos (sub_pos.mpr ht) _)
    exact ⟨div_neg_of_pos_of_neg hv hu,mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg s.rp hw) hu⟩
  refine ⟨hf,hd.differentiableAt,?_⟩
  rw [hd.deriv]
  exact div_pos (by linarith only [hw,mul_pos hv (s.zp hK)]) (sq_pos_of_ne_zero hz)

theorem frozen {c : ℝ} (hy : floor p < y) (hn : y ≠ 1) (hK : y < p.K) (hc : c ≤ Φ p y) :
    -p.Fd y*RC p (δ p-1-c) y < deriv p.slope y := by
  have hh : y ∈ Ioo 0 p.K := ⟨(floor_pos p s.hq).trans hy,hK⟩
  have hz := z_pos p s.hp.1 hh
  have ht := s.pole hy hn hK
  have hd := ((s.Rsd (δ p-1-c) hh hn).const_add p.γ).add
    ((((zd p hK).pow 2).const_mul (a p)).mul (ht.2.1.hasDerivAt.sub_const c))
  have he : p.slope =ᶠ[𝓝 y] fun x => p.γ+RS p (δ p-1-c) x+a p*z p x^2*(Φ p x-c) := by
    filter_upwards [eventually_ne_nhds hn,eventually_lt_nhds hK] with x hx hk
    exact excess_eq p s.hp s.hv.ne' hx hk c
  rw [(hd.congr_of_eventuallyEq he).deriv]
  dsimp
  have h₁ := s.ap
  have h₂ := s.zp hK
  have h₃ := ht.2.2
  have h₄ := sub_nonneg.mpr hc
  apply lt_add_of_pos_right
  positivity

theorem low_freeze (hy : y ∈ Ioo (floor p) 1) :
    RS p (δ p-1) y < p.slope y-p.γ ∧ curv p y < RC p (δ p-1) y := by
  have hk := hy.2.trans s.hp.1
  have hu := (floor_pos p s.hq).trans hy.1
  have hz := z_pos p s.hp.1 ⟨hu,hk⟩
  have ht := (s.pole hy.1 hy.2.ne hk).1
  rw [ite_eq_left hy.2] at ht
  have hd := s.frozen hy.1 hy.2.ne hk ht.le
  rw [sub_zero] at hd
  constructor
  · rw [excess_eq p s.hp s.hv.ne' hy.2.ne hk 0,sub_zero,sub_zero]
    linarith only [mul_pos (mul_pos s.ap (sq_pos_of_pos hz)) ht]
  apply (div_lt_iff₀ (p.Fd_pos hu (p.A_low s.hp.1 hy.2))).mpr
  linarith only [hd]

theorem high_freeze (hy : y ∈ Ioo 1 p.K) : Φ p y < 0 ∧
    RS p (δ p-1-Φ p y) y = p.slope y-p.γ ∧ RC p (δ p-1-Φ p y) y < curv p y := by
  have hu := (floor_lt p s.hq).trans hy.1
  have ht := (s.pole hu hy.1.ne' hy.2).1
  rw [ite_eq_right hy.1.not_gt] at ht
  refine ⟨ht,?_,?_⟩
  · rw [excess_eq p s.hp s.hv.ne' hy.1.ne' hy.2 (Φ p y),sub_self,mul_zero,add_zero,add_sub_cancel_left]
  apply (lt_div_iff_of_neg (p.Fd_neg (zero_lt_one.trans hy.1) (p.A_middle hy))).mpr
  linarith only [s.frozen hu hy.1.ne' hy.2 le_rfl]

theorem regular_d {G P Q : ℝ → ℝ} {bad : Set ℝ} (e : Profile p r G P Q bad) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hy : e.y x ∈ Ioo 0 p.K) (hn : e.y x ≠ 1) :
    HasDerivAt (f p ∘ e.y) (RS p (δ p-1) (e.y x)) x := by
  have hv : p.Fd (e.y x) ≠ 0 := by
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact (p.Fd_pos hy.1 (p.A_low s.hp.1 hl)).ne'
    exact (p.Fd_neg hy.1 (p.A_middle ⟨hl,hy.2⟩)).ne
  rw [regular_eq]
  exact ((fd p s.hp s.hv.ne' hy.1 hn hy.2).comp x (e.pos_d _ hx)).congr_deriv (by field_simp)

theorem regular_c {G P Q : ℝ → ℝ} {bad : Set ℝ} (e : Profile p r G P Q bad) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hy : ∀ x ∈ Ioo 0 e.obs.v.h, e.y x ∈ Ioo 0 p.K) : ContinuousOn (f p ∘ e.y) (Icc 0 x) := by
  have hc : ContinuousOn (f p) (Ioo 0 p.K) := by
    intro y hy
    exact ((p.S_deriv hy.1).continuousAt.mul (continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hy.2).ne'))).continuousWithinAt
  apply hc.comp (e.cont.mono (Icc_subset_Icc_right hx.2.le))
  intro u hu
  rcases hu.1.eq_or_lt with rfl | hv
  · rw [e.start]; exact ⟨zero_lt_one,s.hp.1⟩
  exact hy u ⟨hv,hu.2.trans_lt hx.2⟩

end Range

namespace Linked
variable {e i : Profile p r} (b : Linked e i)
include b

theorem ex (hx : x ∈ Ioo 0 e.obs.v.h) : e.y x ∈ Ioo 0 p.K :=
  ⟨b.epos hx,(b.ep _ hx).2.trans b.range.hp.1⟩

theorem ix (hx : x ∈ Ioo 0 i.obs.v.h) : i.y x ∈ Ioo 0 p.K :=
  ⟨zero_lt_one.trans (b.ip _ hx).1,(b.ip _ hx).2⟩

theorem esplit (hx : x ∈ Ioo 0 e.obs.v.h) :
    e.obs.W x < p.γ*(x-p.F 1) + f p (e.y x) := by
  have he := b.ep _ hx
  have hy := b.ex hx
  rw [e.eq _ hx,p.D_eq b.range.hp hy.1.ne' he.2.ne hy.2.ne]
  have hh := e.row _ hx
  have hg := mul_pos (p.S_pos hy.1) (div_pos_of_neg_of_neg b.range.hu (sub_neg.mpr he.2))
  unfold height at hh
  rw [show p.F (e.y x) = p.F 1-x by linarith only [hh],f,show e.y x-p.K=-(p.K-e.y x) by ring,div_neg]
  linarith only [hg]

theorem isplit (hx : x ∈ Ioo 0 i.obs.v.h) :
    p.γ*(x-p.F 1) + f p (i.y x) < i.obs.W x := by
  have he := b.ip _ hx
  have hy := b.ix hx
  rw [i.eq _ hx,p.D_eq b.range.hp hy.1.ne' he.1.ne' hy.2.ne]
  have hh := i.row _ hx
  have hg := mul_neg_of_pos_of_neg (p.S_pos hy.1) (div_neg_of_neg_of_pos b.range.hu (sub_pos.mpr he.1))
  unfold height at hh
  rw [show p.F (i.y x) = p.F 1-x by linarith only [hh],f,show i.y x-p.K=-(p.K-i.y x) by ring,div_neg]
  linarith only [hg]

variable (hj : J p < 0) (hc : 3/2 < δ p)
include hj hc

theorem earlier (h : TimedFlight.Last e.obs i.obs t) :
    ∃ u ∈ Ioo 0 (min (e.obs.x t) (i.obs.x t)), RS p (δ p-1) (i.y u) < RS p (δ p-1) (e.y u) ∧
      (1-e.obs.ratio i.obs t)*u < e.obs.x t-e.obs.ratio i.obs t*i.obs.x t := by
  have he := e.obs.inside h.ht
  have hi := i.obs.inside h.ht
  have ed (x : ℝ) (hx : x ∈ Ioo 0 e.obs.v.h) := b.range.regular_d e hx (b.ex hx) (b.ep _ hx).2.ne
  have id (x : ℝ) (hx : x ∈ Ioo 0 i.obs.v.h) := b.range.regular_d i hx (b.ix hx) (b.ip _ hx).1.ne'
  have hm : StrictAntiOn (f p ∘ e.y) (Ioo 0 e.obs.v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun x hx => (ed x hx).continuousAt.continuousWithinAt)
    intro x hx
    have hu := interior_subset hx
    rw [(ed x hu).deriv]
    exact (b.range.low_neg hj hc ⟨b.epos hu,(b.ep _ hu).2⟩).1
  have ea : Ioo 0 (min (e.obs.x t) (i.obs.x t)) ⊆ Ioo 0 e.obs.v.h :=
    Ioo_subset_Ioo_right ((min_le_left _ _).trans he.2.le)
  have ia : Ioo 0 (min (e.obs.x t) (i.obs.x t)) ⊆ Ioo 0 i.obs.v.h :=
    Ioo_subset_Ioo_right ((min_le_right _ _).trans hi.2.le)
  obtain ⟨u,hu,hg,hs⟩ := h.earlier (b.pair (h.ht.1.trans h.ht.2)) (fun _ hx => b.ipos hx)
    (b.range.regular_c e he (fun _ hx => b.ex hx)) (b.range.regular_c i hi (fun _ hx => b.ix hx))
    (fun x hx => (ed x (Ioo_subset_Ioo_right he.2.le hx)).differentiableAt)
    (fun x hx => (id x (Ioo_subset_Ioo_right hi.2.le hx)).differentiableAt)
    (by rw [Function.comp_apply,Function.comp_apply,e.start,i.start]) (by
      intro x hx hh y hy
      have hv : y ∈ Ioo 0 e.obs.v.h := ⟨hx.1.trans_le hy.1,hy.2.trans he.2⟩
      have h₁ : f p (e.y y) ≤ f p (i.y x) := (hm.antitoneOn (ea hx) hv hy.1).trans hh
      linarith only [b.esplit hv,b.isplit (ia hx),h₁,
        mul_le_mul_of_nonneg_right (p.gamma_lt b.range.hp).le (sub_nonneg.mpr hy.1)])
  rw [(ed _ (ea hu)).deriv,(id _ (ia hu)).deriv] at hg
  exact ⟨u,hu,hg,hs⟩

theorem low_secant {u : ℝ} (hu : 0 < u) (hx : u < x) (hh : x < e.obs.v.h) :
    0 < RC p (δ p-1) (e.y x) ∧
    RC p (δ p-1) (e.y x)*(x-u) < RS p (δ p-1) (e.y x)-RS p (δ p-1) (e.y u) := by
  have h : Icc u x ⊆ Ioo 0 e.obs.v.h := fun _ hy => ⟨hu.trans_le hy.1,hy.2.trans_lt hh⟩
  have hd (y : ℝ) (hy : y ∈ Icc u x) :=
    b.range.Rsd_height e (δ p-1) (h hy) (b.ex (h hy)) (b.ep _ (h hy)).2.ne
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (RS p (δ p-1) ∘ e.y) (RC p (δ p-1) ∘ e.y) hx
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have hv' := h (Ioo_subset_Icc_self hv)
  have hx' := h (right_mem_Icc.mpr hx.le)
  have hp : e.y x ∈ Ioo 0 1 := ⟨b.epos hx',(b.ep _ hx').2⟩
  refine ⟨(b.range.low_neg hj hc hp).2,?_⟩
  have ht := b.range.low_growth hj hc hp ⟨b.epos hv',(b.ep _ hv').2⟩
    (b.anti (Ioo_subset_Icc_self hv') (Ioo_subset_Icc_self hx') hv.2)
  exact (lt_div_iff₀ (sub_pos.mpr hx)).mp (ht.trans_eq he)

theorem high_secant {u : ℝ} (hu : 0 < u) (hx : u < x) (hh : x < i.obs.v.h)
    (hn : RS p (δ p-1) (i.y u) < 0) (hs : RS p (δ p-1) (i.y u) < p.slope (i.y x)-p.γ) :
    p.slope (i.y x)-p.γ-RS p (δ p-1) (i.y u) < curv p (i.y x)*(x-u) := by
  have h : Icc u x ⊆ Ioo 0 i.obs.v.h := fun _ hy => ⟨hu.trans_le hy.1,hy.2.trans_lt hh⟩
  have hu' := h (left_mem_Icc.mpr hx.le)
  have hx' := h (right_mem_Icc.mpr hx.le)
  obtain ⟨hp,he,hd'⟩ := b.range.high_freeze (b.ip _ hx')
  let c := δ p-1-Φ p (i.y x)
  have hc' : 1/2 < c := by unfold c; linarith only [hc,hp]
  have he' : RS p c (i.y u) ≤ RS p (δ p-1) (i.y u) := by
    unfold RS Regular.S
    apply mul_le_mul_of_nonneg_left _ b.range.ap.le
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold c
    linarith only [hp]
  have hd (y : ℝ) (hy : y ∈ Icc u x) := b.range.Rsd_height i c (h hy) (b.ix (h hy)) (b.ip _ (h hy)).1.ne'
  obtain ⟨v,hv,heq⟩ := exists_hasDerivAt_eq_slope (RS p c ∘ i.y) (RC p c ∘ i.y) hx
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y (Ioo_subset_Icc_self hy))
  have hv' := h (Ioo_subset_Icc_self hv)
  have hz : 0 < RC p c (i.y v) := (div_pos (sub_pos.mpr ((he'.trans_lt hs).trans_eq he.symm))
    (sub_pos.mpr hx)).trans_eq heq.symm
  have hr := (b.range.middle_growth hj hc' (b.ip _ hu').1
    (b.inc (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hv') hv.1)
    (b.inc (Ioo_subset_Icc_self hv') (Ioo_subset_Icc_self hx') hv.2) (b.ip _ hx').2 (he'.trans_lt hn) hz).trans hd'
  have hr' : RS p c (i.y x)-RS p c (i.y u) < curv p (i.y x)*(x-u) :=
    (div_lt_iff₀ (sub_pos.mpr hx)).mp (heq.symm.trans_lt hr)
  exact (sub_le_sub he.ge he').trans_lt hr'

theorem negative_compare (h : TimedFlight.Last e.obs i.obs t) :
    TimedFlight.Comparison e.obs i.obs t := by
  have he : Ioo (e.obs.x t) e.obs.v.h ⊆ Ioo 0 e.obs.v.h := Ioo_subset_Ioo_left (e.obs.inside h.ht).1.le
  have hi : Ioo (i.obs.x t) i.obs.v.h ⊆ Ioo 0 i.obs.v.h := Ioo_subset_Ioo_left (i.obs.inside h.ht).1.le
  obtain ⟨u,hu,hu',hk⟩ := b.earlier hj hc h
  have he' := hu.2.trans_le (min_le_left _ _)
  have hi' := hu.2.trans_le (min_le_right _ _)
  have hu₀ : u ∈ Ioo 0 e.obs.v.h := ⟨hu.1,he'.trans (e.obs.inside h.ht).2⟩
  have hn := hu'.trans ((b.range.low_neg hj hc ⟨b.epos hu₀,(b.ep _ hu₀).2⟩).1)
  refine ⟨fun _ hx => (e.d _ hx).differentiableAt,fun _ hx => (i.d _ hx).differentiableAt,
    fun _ hx => (e.dd _ (he hx)).differentiableAt,fun _ hx => (i.dd _ (hi hx)).differentiableAt,
    fun _ hx => b.after h hx,fun _ hx => b.down (.inr hc) (he hx),?_,?_⟩
  · intro x hx hg
    rw [(i.dd _ (hi hx)).deriv]
    rw [(i.d _ (hi hx)).deriv] at hg
    have hd := hn.trans (sub_pos.mpr ((p.gamma_lt b.range.hp).trans_le hg))
    have ht := b.high_secant hj hc hu.1 (hi'.trans hx.1) hx.2 hn hd
    exact pos_of_mul_pos_left ((sub_pos.mpr hd).trans ht) (sub_pos.mpr (hi'.trans hx.1)).le
  · intro x hx y hy hf hg
    rw [(e.dd _ (he hx)).deriv,(i.dd _ (hi hy)).deriv]
    rw [(e.d _ (he hx)).deriv,(i.d _ (hi hy)).deriv] at hg
    obtain ⟨hf₁,hf₂⟩ := b.range.low_freeze (b.ep _ (he hx))
    obtain ⟨hp,ht⟩ := b.low_secant hj hc hu.1 (he'.trans hx.1) hx.2
    have hpos := (mul_pos hp (sub_pos.mpr (he'.trans hx.1))).trans ht
    have hlt := (hu'.trans (sub_pos.mp hpos)).trans hf₁
    rw [hg] at hlt hf₁
    have hd := b.high_secant hj hc hu.1 (hi'.trans hy.1) hy.2 hn hlt
    apply (mul_lt_mul_of_pos_left hf₂ h.pos).trans
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hi'.trans hy.1)).le
    have hy' : e.obs.ratio i.obs t*(y-u) < x-u := by linarith only [hk,hf]
    linarith only [mul_lt_mul_of_pos_left hy' hp,ht,hf₁,hu',hd]

theorem negative_order (ht : t ∈ Ioo 0 r) : e.obs.z t < i.obs.z t :=
  (b.pair (ht.1.trans ht.2)).order b.duration b.turn (fun _ h => b.negative_compare hj hc h) ht

end Linked
end
end FourCycles.DoubleParams.Below
