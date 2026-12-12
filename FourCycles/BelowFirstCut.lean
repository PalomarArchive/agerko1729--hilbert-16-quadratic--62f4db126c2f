module

public import FourCycles.BelowModification

@[expose] public section

/-!
# An earlier slope reversal for modified forces (§6.3)

The section pole has opposite signs on the two wings. An earlier
reversal for their regular parts must occur past the interior cut.
-/
namespace FourCycles.DoubleParams.Below
open Set Filter Excursion
open scoped Topology
noncomputable section
variable {p : DoubleParams} {y t x r l k : ℝ} {bad : Set ℝ}

theorem shifted_split (hp : p.regular) (hy : y ∈ Ioo 0 p.K) (hn : y ≠ 1) :
    p.D y=p.γ*(height p y-p.F 1)+f p y-p.S y*(p.U/(y-1)) := by
  rw [p.D_eq hp hy.1.ne' hn hy.2.ne,f,height,show y-p.K= -(p.K-y) by ring,div_neg]
  ring

namespace Transition
variable (v : Transition p) (s : Range p)
include s

theorem outer_split (l : ℝ) (hy : y ∈ Ioo (floor p) 1) :
    (v.outgoing l 0).W y<p.γ*(height p y-p.F 1)+v.part l y := by
  have hx := (floor_pos p s.hq).trans hy.1
  have he := mul_pos (p.S_pos hx) (div_pos_of_neg_of_neg s.hu (sub_neg.mpr hy.2))
  change p.D y+v.bump l y+0 < _
  rw [shifted_split s.hp ⟨hx,hy.2.trans s.hp.1⟩ hy.2.ne,part,move,cut,ite_eq_left (hy.2.trans v.Yp).le]
  linarith only [he]

theorem inner_split (l : ℝ) (hy : y ∈ Ioo 1 p.K) :
    p.γ*(height p y-p.F 1)+v.part l y < (v.incoming l).W y := by
  have hx := zero_lt_one.trans hy.1
  have he := mul_neg_of_pos_of_neg (p.S_pos hx) (div_neg_of_neg_of_pos s.hu (sub_pos.mpr hy.1))
  rw [v.incoming_W,shifted_split s.hp ⟨hx,hy.2⟩ hy.1.ne',part]
  linarith only [he]

theorem part_mono (hj : J p<0) (hc : 3/2<δ p) (hl : l≤1) : MonotoneOn (v.part l) (Ioc 0 v.Y) := by
  intro x hx y hy hxy
  have hh : f p x ≤ f p y := by
    have he := (s.regular_rise hj hc).monotoneOn
    have hi := (v.increasing s).monotoneOn
    rcases le_total y 1 with h|h
    · exact he ⟨hx.1,hxy.trans h⟩ ⟨hy.1,h⟩ hxy
    rcases le_total 1 x with hr|hr
    · exact hi ⟨hr,hx.2⟩ ⟨h,hy.2⟩ hxy
    exact (he ⟨hx.1,hr⟩ ⟨zero_lt_one,le_rfl⟩ hr).trans (hi ⟨le_rfl,v.Yp.le⟩ ⟨h,hy.2⟩ h)
  simp only [part,move,cut,bump,ite_eq_left hx.2,ite_eq_left hy.2]
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hl)]

theorem equal_height (hj : J p<0) (hc : 3/2<δ p) (hl : l≤1)
    (hx : x ∈ Ioo (floor p) 1) (hy : y ∈ Ioc 1 v.Y) (h : height p x = height p y) :
    (v.outgoing l 0).W x < (v.incoming l).W y := by
  have he := v.outer_split s l hx
  rw [h] at he
  have hi := v.inner_split s l ⟨hy.1,hy.2.trans_lt v.Yk⟩
  have hm := v.part_mono s hj hc hl ⟨(floor_pos p s.hq).trans hx.1,(hx.2.trans v.Yp).le⟩
    ⟨zero_lt_one.trans hy.1,hy.2⟩ (hx.2.trans hy.1).le
  linarith only [he,hi,hm]

theorem part_height {G P Q : ℝ → ℝ} (e : Profile p r G P Q bad) (l : ℝ) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hy : e.y x ∈ Ioo 0 p.K) (hn : e.y x ≠ 1) (hf : p.Fd (e.y x) ≠ 0) :
    HasDerivAt (v.part l ∘ e.y) (v.factor l (e.y x)*RS p (δ p-1) (e.y x)) x :=
  ((v.part_d s l hy hn).comp x (e.pos_d _ hx)).congr_deriv (by field_simp)

theorem part_height_cont {G P Q : ℝ → ℝ} (e : Profile p r G P Q bad) (l : ℝ) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hy : ∀ u ∈ Ioo 0 e.obs.v.h, e.y u ∈ Ioo 0 p.K) :
    ContinuousOn (v.part l ∘ e.y) (Icc 0 x) := by
  have hu : ContinuousOn (v.part l) (Ioo 0 p.K) := fun _ h => (v.part_cont l h).continuousWithinAt
  apply hu.comp (e.cont.mono (Icc_subset_Icc_right hx.2.le))
  intro u hu
  rcases hu.1.eq_or_lt with rfl|h
  · rw [e.start]; exact ⟨zero_lt_one,s.hp.1⟩
  exact hy u ⟨h,hu.2.trans_lt hx.2⟩

end Transition

namespace Coupled
variable {s : Shape} {w : Shape bad} {e : s.Sample p r} {i : w.Sample p r} (b : Coupled e i)
include b

theorem ex (hx : x ∈ Ioo 0 e.obs.v.h) : e.y x ∈ Ioo 0 p.K :=
  ⟨b.epos hx,(b.ep _ hx).2.trans b.range.hp.1⟩

theorem ix (hx : x ∈ Ioo 0 i.obs.v.h) : i.y x ∈ Ioo 0 p.K :=
  ⟨zero_lt_one.trans (b.ip _ hx).1,(b.ip _ hx).2⟩

variable (hj : J p < 0) (hc : 3/2 < δ p)
include hj hc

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

end Coupled

namespace Coupled
variable {v : Transition p} {e : (v.outgoing l 0).Sample p r} {i : (v.incoming l).Sample p r}
  (b : Coupled e i)
include b

theorem earlier (hj : J p<0) (hc : 3/2<δ p) (hl : l≤1) (h : TimedFlight.Last e.obs i.obs t) :
    ∃ u ∈ Ioo 0 (min (e.obs.x t) (i.obs.x t)), v.Y < i.y u ∧
      RS p (δ p-1) (i.y u) < (1-l)*RS p (δ p-1) (e.y u) ∧
      (1-e.obs.ratio i.obs t)*u < e.obs.x t-e.obs.ratio i.obs t*i.obs.x t := by
  have he := e.obs.inside h.ht
  have hi := i.obs.inside h.ht
  have ed (x : ℝ) (hx : x ∈ Ioo 0 e.obs.v.h) :=
    v.part_height b.range e l hx (b.ex hx) (b.ep _ hx).2.ne (b.ed hx).ne'
  have id (x : ℝ) (hx : x ∈ Ioo 0 i.obs.v.h) :=
    v.part_height b.range i l hx (b.ix hx) (b.ip _ hx).1.ne' (b.id hx).ne
  have ea : Ioo 0 (min (e.obs.x t) (i.obs.x t)) ⊆ Ioo 0 e.obs.v.h :=
    Ioo_subset_Ioo_right ((min_le_left _ _).trans he.2.le)
  have ia : Ioo 0 (min (e.obs.x t) (i.obs.x t)) ⊆ Ioo 0 i.obs.v.h :=
    Ioo_subset_Ioo_right ((min_le_right _ _).trans hi.2.le)
  obtain ⟨u,hu,hg,hs⟩ := h.earlier b.pair b.pos
    (v.part_height_cont b.range e l he (fun _ hx => b.ex hx))
    (v.part_height_cont b.range i l hi (fun _ hx => b.ix hx))
    (fun x hx => (ed x (Ioo_subset_Ioo_right he.2.le hx)).differentiableAt)
    (fun x hx => (id x (Ioo_subset_Ioo_right hi.2.le hx)).differentiableAt)
    (by rw [Function.comp_apply,Function.comp_apply,e.start,i.start]) (by
      intro x hx hh y hy
      have hv : y ∈ Ioo 0 e.obs.v.h := ⟨hx.1.trans_le hy.1,hy.2.trans he.2⟩
      have hw (z : ℝ) (hz : z ∈ Ioo 0 e.obs.v.h) : e.y z ∈ Ioc 0 v.Y :=
        ⟨b.epos hz,((b.ep _ hz).2.trans v.Yp).le⟩
      have hmono := b.anti.antitoneOn (Ioo_subset_Icc_self (ea hx)) (Ioo_subset_Icc_self hv) hy.1
      have h₁ : v.part l (e.y y) ≤ v.part l (i.y x) :=
        (v.part_mono b.range hj hc hl (hw _ hv) (hw _ (ea hx)) hmono).trans hh
      have h₂ := v.outer_split b.range l (b.ep _ hv)
      have h₃ := v.inner_split b.range l (b.ip _ (ia hx))
      rw [e.row _ hv] at h₂
      rw [i.row _ (ia hx)] at h₃
      rw [e.eq _ hv,i.eq _ (ia hx)]
      linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right (p.gamma_lt b.range.hp).le (sub_nonneg.mpr hy.1)])
  rw [(ed _ (ea hu)).deriv,(id _ (ia hu)).deriv] at hg
  have hf : v.factor l (e.y u)=1-l := ite_eq_left ((b.ep _ (ea hu)).2.trans v.Yp).le
  rw [hf] at hg
  have hx := (b.range.low_neg hj hc ⟨b.epos (ea hu),(b.ep _ (ea hu)).2⟩).1
  have ht := v.above_of_negative hl (b.ip _ (ia hu)).1
    (hg.trans_le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hx.le))
  rw [Transition.factor,ite_eq_right ht.not_ge,one_mul] at hg
  exact ⟨u,hu,ht,hg,hs⟩

end Coupled
end
end FourCycles.DoubleParams.Below
