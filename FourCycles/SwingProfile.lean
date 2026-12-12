module

public import FourCycles.BelowReturn
public import FourCycles.SwingEscape

@[expose] public section

/-!
# Sampling modified forces in the lower primitive

The sample coordinate depends only on the damping. The divided
force, its slope and its curvature may vary independently of
the quadratic field used to define that coordinate.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Response Shooting Excursion
variable {p : DoubleParams} {M τ : ℝ → ℝ} {E : ℝ} {test : ℝ → Prop}
  {v : Traversal M τ E test} {X : ℝ → ℝ} {r x : ℝ}

/-- The divided force and its two height derivatives, expressed in
the position coordinate of the original field. -/
structure Shape (bad : Set ℝ := ∅) where
  W : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ

variable {bad : Set ℝ}

structure Shape.Valid (s : Shape bad) (p : DoubleParams) (I : Set ℝ) : Prop where
  d : ∀ y ∈ I, HasDerivAt s.W (-p.Fd y*s.P y) y
  pc : ∀ y ∈ I, ContinuousAt s.P y
  ddAway : ∀ y ∈ I, y ∉ bad → HasDerivAt s.P (-p.Fd y*s.Q y) y

theorem Shape.Valid.dd {s : Shape} {I : Set ℝ} (h : s.Valid p I) (y : ℝ) (hy : y ∈ I) :
    HasDerivAt s.P (-p.Fd y*s.Q y) y := h.ddAway _ hy (by simp)

def Shape.shift (p : DoubleParams) (k : ℝ) : Shape := ⟨fun y => p.D y+k,p.slope,curv p⟩

theorem Shape.base (p : DoubleParams) (hp : p.regular) (hv : p.V ≠ 0) (k : ℝ) {I : Set ℝ}
    (hI : ∀ y ∈ I, y ∈ Ioo 0 p.K ∧ y ≠ 1) : (shift p k).Valid p I := by
  constructor
  · intro y hy
    obtain ⟨⟨h,hK⟩,hn⟩ := hI _ hy
    exact ((p.D_deriv hp h hn hK.ne).add_const k).congr_deriv (by unfold shift; ring)
  · intro y hy
    exact (sd p hp hv (hI _ hy).2 (hI _ hy).1.2).continuousAt
  intro y hy _
  obtain ⟨⟨h,hK⟩,hn⟩ := hI _ hy
  have hu : p.Fd y ≠ 0 := by
    rcases lt_or_gt_of_ne hn with he | he
    · exact (p.Fd_pos h (p.A_low hp.1 he)).ne'
    exact (p.Fd_neg h (p.A_middle ⟨he,hK⟩)).ne
  exact (sd p hp hv hn hK).differentiableAt.hasDerivAt.congr_deriv (by unfold shift curv; field_simp)

def left (p : DoubleParams) := (lowerSide p.chart.back 1).unfolded
abbrev right := BelowData.wing

theorem left_y (p : DoubleParams) (x : ℝ) : (left p).y x = 1-x := by
  change 1+(-1)*x = _; ring

theorem left_a (hp : p.regular) (hx : x < 1) : (left p).a x = p.Fd (1-x) := by
  rw [p.drag_eq _ hp (by rw [left_y]; exact sub_pos.mpr hx),left_y]
  change (-1)*(-1)*_ = _
  ring

theorem left_pos (hp : p.regular) (hx : x ∈ Ioo 0 1) : 0 < (left p).a x := by
  rw [left_a hp hx.2]
  exact p.Fd_pos (sub_pos.mpr hx.2) (p.A_low hp.1 (sub_lt_self _ hx.1))

theorem divided (s : Side p.chart) (hp : p.regular) (hs : s.k = -1)
    (h : 0 < s.y x) (h₁ : s.y x ≠ 1) (hK : s.y x ≠ p.K) :
    -s.b x = p.D (s.y x)*s.a x := by
  rw [p.restoring_eq _ h,p.drag_eq _ hp h,hs,p.force_eq h₁ hK]; ring

abbrev Shape.Sample (s : Shape bad) (p : DoubleParams) (r : ℝ) := Profile p r s.W s.P s.Q bad

namespace Projection
variable {w : Window v X} {B : (ℝ → ℝ) → ℝ → ℝ} (q : Projection p w B)
  {s : Shape bad} {I : Set ℝ}

def sample (h : s.Valid p I) (hr : r = τ E)
    (hrange : ∀ x ∈ Ioo 0 w.c, q.side.y x ∈ I)
    (he : ∀ x ∈ Ioo 0 w.c, -v.b x = s.W (q.side.y x)*v.a x) : s.Sample p r := by
  have eq (x : ℝ) (hx : x ∈ Ioo 0 q.g.flight.h) : q.g.W x = s.W (q.y x) :=
    (div_eq_iff (w.pos _ (q.g.inv.interior hx)).ne').mpr (he _ (q.g.inv.interior hx))
  have first (x : ℝ) (hx : x ∈ Ioo 0 q.g.flight.h) : HasDerivAt q.g.W (s.P (q.y x)) x := by
    have hy : q.y x ∈ I := hrange _ (q.g.inv.interior hx)
    have hd := (h.d _ hy).comp x (q.position_d hx)
    have he : q.g.W =ᶠ[𝓝 x] s.W ∘ q.y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact eq y hy
    exact (hd.congr_of_eventuallyEq he).congr_deriv (by field_simp [q.regular_row hx])
  have he (x : ℝ) (hx : x ∈ Ioo 0 q.g.flight.h) : _root_.deriv q.g.W =ᶠ[𝓝 x] s.P ∘ q.y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (first y hy).deriv
  refine ⟨q.g.timed hr,q.y,q.start,q.yc,fun _ h => q.row h,fun _ h => q.position_d h,eq,first,?_,?_⟩
  · intro x hx
    have hy : q.y x ∈ I := hrange _ (q.g.inv.interior hx)
    exact ((h.pc _ hy).comp (q.position_d hx).continuousAt).congr_of_eventuallyEq (he x hx)
  intro x hx hbad
  have hy : q.y x ∈ I := hrange _ (q.g.inv.interior hx)
  have hd := (h.ddAway _ hy hbad).comp x (q.position_d hx)
  exact (hd.congr_of_eventuallyEq (he x hx)).congr_deriv (by field_simp [q.regular_row hx])

end Projection

structure Coupled {s : Shape} {t : Shape bad} (e : s.Sample p r) (i : t.Sample p r) : Prop where
  range : Range p
  ep : ∀ x ∈ Ioo 0 e.obs.v.h, e.y x ∈ Ioo (floor p) 1
  ip : ∀ x ∈ Ioo 0 i.obs.v.h, i.y x ∈ Ioo 1 p.K
  pos : ∀ x ∈ Ioo 0 i.obs.v.h, 0 < i.obs.W x
  rising : ∀ x ∈ Ioo 0 e.obs.v.h, 0 < e.obs.W x → ∀ y ∈ Ioo x e.obs.v.h, 0 < e.obs.W y
  pair : TimedFlight.Pair e.obs i.obs
  duration : e.obs.v.duration = r
  turn : e.obs.v.n.speed e.obs.v.h = 0 ∧ e.obs.v.p.speed e.obs.v.h = 0

namespace Coupled
variable {s : Shape} {t : Shape bad} {e : s.Sample p r} {i : t.Sample p r} (b : Coupled e i) {u : ℝ}
include b

theorem epos (hx : x ∈ Ioo 0 e.obs.v.h) : 0 < e.y x :=
  (floor_pos p b.range.hq).trans (b.ep _ hx).1

theorem ed (hx : x ∈ Ioo 0 e.obs.v.h) : 0 < p.Fd (e.y x) :=
  p.Fd_pos (b.epos hx) (p.A_low b.range.hp.1 (b.ep _ hx).2)

theorem id (hx : x ∈ Ioo 0 i.obs.v.h) : p.Fd (i.y x) < 0 :=
  p.Fd_neg (zero_lt_one.trans (b.ip _ hx).1) (p.A_middle (b.ip _ hx))

theorem anti : StrictAntiOn e.y (Icc 0 e.obs.v.h) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) e.cont
  rw [interior_Icc]
  intro x hx
  rw [(e.pos_d _ hx).deriv]
  exact div_neg_of_neg_of_pos neg_one_lt_zero (b.ed hx)

theorem inc : StrictMonoOn i.y (Icc 0 i.obs.v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) i.cont
  rw [interior_Icc]
  intro x hx
  rw [(i.pos_d _ hx).deriv]
  exact div_pos_of_neg_of_neg neg_one_lt_zero (b.id hx)


theorem after (h : TimedFlight.Last e.obs i.obs u) (hx : x ∈ Ioo (e.obs.x u) e.obs.v.h) :
    0 < e.obs.W x :=
  b.rising _ (e.obs.inside h.ht) ((mul_pos h.pos (b.pos _ (i.obs.inside h.ht))).trans_le h.force) _ hx

end Coupled

def Test (p : DoubleParams) (s : Shape) (t : Shape bad) : Prop :=
  (∀ y ∈ Ioo (floor p) 1, 1/4 ≤ s.P y → s.Q y < 0) ∧
  ∀ {r : ℝ} (e : s.Sample p r) (i : t.Sample p r), Coupled e i → ∀ x ∈ Ioo 0 r, e.obs.z x < i.obs.z x

theorem Range.nonnegative (h : Range p) (hj : 0 ≤ J p) (k l : ℝ) :
    Test p (Shape.shift p k) (Shape.shift p l) := by
  have down (y : ℝ) (hy : y ∈ Ioo (floor p) 1) (hg : 1/4 ≤ p.slope y) : curv p y < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (h.exterior_cross (.inl hj) hy ((p.gamma_lt h.hp).le.trans hg)))
      (p.Fd_pos ((floor_pos p h.hq).trans hy.1) (p.A_low h.hp.1 hy.2))
  refine ⟨down,?_⟩
  intro r e i b x hx
  apply b.pair.order b.duration b.turn _ hx
  intro t h
  have he : Ioo (e.obs.x t) e.obs.v.h ⊆ Ioo 0 e.obs.v.h := Ioo_subset_Ioo_left (e.obs.inside h.ht).1.le
  have hi : Ioo (i.obs.x t) i.obs.v.h ⊆ Ioo 0 i.obs.v.h := Ioo_subset_Ioo_left (i.obs.inside h.ht).1.le
  refine ⟨fun _ hx => (e.d _ hx).differentiableAt,fun _ hx => (i.d _ hx).differentiableAt,
    fun _ hx => (e.dd _ (he hx)).differentiableAt,fun _ hx => (i.dd _ (hi hx)).differentiableAt,
    fun _ hx => b.after h hx,?_,?_,?_⟩
  · intro x hx hg
    rw [(e.dd _ (he hx)).deriv]
    rw [(e.d _ (he hx)).deriv] at hg
    exact down _ (b.ep _ (he hx)) hg
  · intro x hx hg
    rw [(i.dd _ (hi hx)).deriv]
    rw [(i.d _ (hi hx)).deriv] at hg
    change 1/4 ≤ p.slope _ at hg
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (b.range.middle_cross hj (b.ip _ (hi hx))
      (by linarith only [hg,p.gamma_lt b.range.hp,b.range.ap]))) (b.id (hi hx))
  · intro u hu v hv hf hg
    rw [(e.dd _ (he hu)).deriv,(i.dd _ (hi hv)).deriv]
    rw [(e.d _ (he hu)).deriv,(i.d _ (hi hv)).deriv] at hg
    apply b.range.scaled hj (b.ep _ (he hu)) (b.ip _ (hi hv))
      ⟨h.pos,(h.small b.pair).le⟩ _ hg
    rw [e.row _ (he hu),i.row _ (hi hv)]
    linarith only [hf,h.height]

/-- A pair of force profiles on a common bounded projection. -/
structure Landscape (p : DoubleParams) (A B : ℝ) (f g : ℝ → ℝ) (bad : Set ℝ := ∅) where
  range : Range p
  width : A < 1-floor p
  signs : Signs (left p).a f A
  first : 0 < f 0
  restoring : ∀ x ∈ Icc 0 B, g x < 0
  e : Shape
  i : Shape bad
  ev : e.Valid p (Ioo (floor p) 1)
  iv : i.Valid p (Ioo 1 p.K)
  exterior : ∀ x ∈ Ioo 0 A, -f x = e.W ((left p).y x)*(left p).a x
  interior : ∀ x ∈ Ioo 0 B, x < p.K-1 → -g x = i.W ((right p).y x)*(right p).a x
  test : Test p e i

namespace Landscape
variable {A B : ℝ} {f g : ℝ → ℝ} (z : Landscape p A B f g bad) {D : ℝ}
  (w : Data (left p).a f E D) (hw : D ≤ A)

include z in
theorem narrow : A < 1 := z.width.trans (sub_lt_self _ (floor_pos p z.range.hq))

include z in
theorem ep (hx : x ∈ Ioo 0 A) : (left p).y x ∈ Ioo (floor p) 1 := by
  rw [left_y]
  exact ⟨by linarith only [hx.2,z.width],sub_lt_self _ hx.1⟩

def projection : Projection p w.v.window (fun _ => f) where
  side := left p
  root := rfl
  scale := rfl
  drag := w.drag
  force := w.force
  within x hx := by
    rw [left_y]
    exact sub_pos.mpr ((hx.2.trans (w.height.le.trans hw)).trans_lt z.narrow)
  below x hx := (z.ep ⟨hx.1,hx.2.trans_le (w.height.le.trans hw)⟩).2.trans z.range.hp.1
  regular := z.range.hp

def sample : z.e.Sample p (Shooting.clock (left p).a f E) :=
  (z.projection w hw).sample z.ev rfl
    (fun _ hx => z.ep ⟨hx.1,hx.2.trans_le (w.height.le.trans hw)⟩)
    (fun _ hx => by rw [w.drag,w.force]; exact z.exterior _ ⟨hx.1,hx.2.trans_le (w.height.le.trans hw)⟩)

include hw in
theorem slope (hx : x ∈ Ioo 0 w.v.h) : w.v.slope x = z.e.P (1-x) := by
  have hu := w.height.le.trans hw
  have hp := z.ep (Ioo_subset_Ioo_right hu hx)
  rw [left_y] at hp
  have hd := (z.ev.d _ hp).comp x ((hasDerivAt_id' x).const_sub 1)
  have he : w.v.force =ᶠ[𝓝 x] z.e.W ∘ (fun t => 1-t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    unfold Traversal.force
    apply (div_eq_iff (w.v.damping _ (Ioo_subset_Ioc_self ht)).ne').mpr
    rw [w.force,w.drag,z.exterior _ (Ioo_subset_Ioo_right hu ht),left_y,Function.comp_apply]
  unfold Traversal.slope
  rw [(hd.congr_of_eventuallyEq he).deriv,w.drag,left_a z.range.hp ((hx.2.trans_le hu).trans z.narrow)]
  have hn := (p.Fd_pos ((floor_pos p z.range.hq).trans hp.1) (p.A_low z.range.hp.1 hp.2)).ne'
  field_simp

include z hw in
theorem upward : w.curve.Upward := by
  intro x y hx hxy hy a ha hs
  have tx : x ∈ Ioo 0 (Shooting.clock (left p).a f E) := ⟨hx,hxy.trans hy⟩
  have ty : y ∈ Ioo 0 (Shooting.clock (left p).a f E) := ⟨hx.trans hxy,hy⟩
  have h₁ := w.v.X_interior tx
  have h₂ := w.v.X_interior ty
  change a < w.v.slope (w.v.X x) at hs
  change a ≤ w.v.slope (w.v.X y)
  rw [z.slope w hw h₁] at hs
  rw [z.slope w hw h₂]
  have h : 1-w.v.X x < 1-w.v.X y := by
    apply sub_lt_sub_left
    apply (w.v.decreasing.lt_iff_gt (Ioo_subset_Icc_self h₁) (Ioo_subset_Icc_self h₂)).mp
    rw [w.v.TX (Ioo_subset_Icc_self tx),w.v.TX (Ioo_subset_Icc_self ty)]
    exact hxy
  have hm : Icc (1-w.v.X x) (1-w.v.X y) ⊆ Ioo (floor p) 1 := by
    intro u hu
    exact ⟨by linarith only [z.width,w.height,hw,h₁.2,hu.1],hu.2.trans_lt (sub_lt_self _ h₂.1)⟩
  let k := fun t => z.e.P t - a
  have hd (t : ℝ) (ht : t ∈ Icc (1-w.v.X x) (1-w.v.X y)) := (z.ev.dd t (hm ht)).sub_const a
  have hh : 0 < k (1-w.v.X y) := Excursion.upcross h (fun t ht => (hd t ht).differentiableAt)
    (fun t ht he => by
      rw [(hd t ht).deriv]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (p.Fd_pos ((floor_pos p z.range.hq).trans (hm ht).1)
        (p.A_low z.range.hp.1 (hm ht).2))) (z.test.1 _ (hm ht) (ha.trans_eq (sub_eq_zero.mp he).symm)))
    (sub_nonneg.mpr hs.le)
  exact (sub_pos.mp hh).le

end Landscape

namespace Landscape
variable {A B : ℝ} {f g : ℝ → ℝ} (z : Landscape p A B f g bad) {D : ℝ}
  (w : Data (left p).a f E D) (hw : D ≤ A)
  {v : Traversal M τ E test} (u : Window v X) (hu : u.c ≤ B) (hK : u.c ≤ p.K-1)
  (ha : v.a = (right p).a) (hb : v.b = g)

def inner : Projection p u (fun _ => g) where
  side := right p
  root := rfl
  scale := rfl
  drag := ha
  force := hb
  within x hx := by rw [right,BelowData.wing_y]; linarith only [hx.1]
  below x hx := by rw [right,BelowData.wing_y]; linarith only [hx.2,hK]
  regular := z.range.hp

include hK in
theorem ip (hx : x ∈ Ioo 0 u.c) : (right p).y x ∈ Ioo 1 p.K := by
  rw [right,BelowData.wing_y]; constructor <;> linarith only [hx.1,hx.2,hK]

def inside (hr : r = τ E) : z.i.Sample p r :=
  (z.inner u hK ha hb).sample z.iv hr
    (fun _ hx => ip u hK hx)
    (fun _ hx => by rw [ha,hb]; exact z.interior _ (Ioo_subset_Ioo_right hu hx) (hx.2.trans_le hK))

theorem paired (i : z.i.Sample p (Shooting.clock (left p).a f E))
    (hip : ∀ x ∈ Ioo 0 i.obs.v.h, i.y x ∈ Ioo 1 p.K)
    (hi : ∀ x ∈ Ioo 0 i.obs.v.h, 0 < i.obs.W x)
    (hc : i.obs.p (Shooting.clock (left p).a f E) = Real.sqrt (2*E) ∧
      i.obs.n (Shooting.clock (left p).a f E) = Real.sqrt (2*output (left p).a f E)) :
    Coupled (z.sample w hw) i := by
  let e := (z.projection w hw).g
  have hh : w.v.window.c ≤ A := w.height.le.trans hw
  have he := e.launch (show Shooting.clock (left p).a f E = _ from rfl)
  refine ⟨z.range,fun _ h => z.ep (Ioo_subset_Ioo_right hh (e.inv.interior h)),
    hip,hi,?_,⟨he.1.trans hc.1.symm,he.2.trans hc.2.symm,?_⟩,?_,e.rest rfl⟩
  · intro x hx hp y hy
    have hx' := e.inv.interior hx
    have hy' := e.inv.interior (Ioo_subset_Ioo_left hx.1.le hy)
    have hxy : e.inv.x x < e.inv.x y := by
      apply (e.inc.lt_iff_lt (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hy')).mp
      rw [e.inv.right _ (Ioo_subset_Icc_self hx),e.inv.right _ (Ioo_subset_Icc_self (Ioo_subset_Ioo_left hx.1.le hy))]
      exact hy.1
    have hf : f (e.inv.x x) < 0 := by
      rw [←congrFun w.force (e.inv.x x)]
      exact neg_pos.mp ((div_pos_iff_of_pos_right (w.v.window.pos _ hx')).mp hp)
    have hg : f (e.inv.x y) < 0 := lt_of_not_ge fun hn =>
      hf.not_ge (z.signs.before _ ⟨hy'.1,hy'.2.le.trans hh⟩ hn _ ⟨hx'.1,hxy⟩).2
    exact div_pos (neg_pos.mpr ((congrFun w.force (e.inv.x y)).trans_lt hg)) (w.v.window.pos _ hy')
  · let r := Shooting.clock (left p).a f E
    have hp : 0 < r := w.v.duration_pos
    let q := e.timed (show r = _ from rfl)
    have hq : (e.inv.x ∘ q.x) r = 0 := by rw [Function.comp_apply,q.endpoint,e.i₀]
    have hlim := (e.inv.cont.comp q.cont q.closed _ (right_mem_Ioc.mpr hp)).tendsto
    rw [hq] at hlim
    have hb := (w.v.cb _ (left_mem_Icc.mpr w.v.pos.le)).continuousAt
    have hf : 0 < w.v.b 0 := by rw [w.force]; exact z.first
    have ht : ∀ᶠ t in 𝓝[Ioc 0 r] r, 0 < w.v.b (e.inv.x (q.x t)) :=
      hlim.eventually (hb (Ioi_mem_nhds hf))
    have hh : 𝓝[<] r ≤ 𝓝[Ioc 0 r] r := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hp) Ioo_subset_Ioc_self))
    filter_upwards [hh ht,Ioo_mem_nhdsLT hp] with x hx ht
    exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hx) (w.v.window.pos _ (e.inv.interior (q.inside ht))),
      hi _ (i.obs.inside ht)⟩
  · change e.flight.duration = _
    rw [e.duration]
    change _-w.v.t w.v.h = _
    rw [w.v.stop,sub_zero]

include hu in
theorem coupled (hr : Shooting.clock (left p).a f E = τ E) (hl : output (left p).a f E = M E) :
    Coupled (z.sample w hw) (z.inside u hu hK ha hb hr) := by
  let i := (z.inner u hK ha hb).g
  have hi (x : ℝ) (hx : x ∈ Ioo 0 i.flight.h) : 0 < i.W x := by
    have hx := i.inv.interior hx
    exact div_pos (neg_pos.mpr (hb ▸ z.restoring _ ⟨hx.1.le,hx.2.le.trans hu⟩)) (u.pos _ hx)
  have hc := i.launch hr
  rw [←hl] at hc
  exact z.paired w hw _ (fun _ h => ip u hK (i.inv.interior h)) hi hc

include z hw hu hK ha hb in
theorem ratio (hr : Shooting.clock (left p).a f E = τ E) (hl : output (left p).a f E = M E)
    (hx : x ∈ Ioo 0 (Shooting.clock (left p).a f E)) : w.curve.z x < Response.ratio v.f v.g (E,X x) := by
  have he : (z.sample w hw).obs.z x = w.curve.z x :=
    (z.projection w hw).g.ratio_eq rfl (Ioo_subset_Ioc_self hx)
  have hi : (z.inside u hu hK ha hb hr).obs.z x = Response.ratio v.f v.g (E,X x) :=
    (z.inner u hK ha hb).g.ratio_eq hr (Ioo_subset_Ioc_self hx)
  rw [←he,←hi]
  exact z.test.2 _ _ (z.coupled w hw u hu hK ha hb hr hl) _ hx

end Landscape

end
end FourCycles.DoubleParams.Below
