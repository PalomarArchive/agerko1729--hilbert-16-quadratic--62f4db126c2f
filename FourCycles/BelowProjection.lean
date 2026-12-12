module

public import FourCycles.KineticWindow
public import FourCycles.CutComparison
public import FourCycles.BelowCurvature

@[expose] public section

/-!
# Sampling the lower-root physical profiles in common remaining time

The inverse of the primitive is used only in the open primary
projection. It has no derivative requirement at either endpoint.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.Below
noncomputable section
open Response Excursion
variable {p : DoubleParams} {M τ : ℝ → ℝ} {E : ℝ} {test : ℝ → Prop}
  {v : Traversal M τ E test} {X : ℝ → ℝ}

structure Projection (p : DoubleParams) (w : Window v X) (forceMap : (ℝ → ℝ) → ℝ → ℝ := id) where
  side : Side p.chart
  root : side.m = 1
  scale : side.k = -1
  drag : v.a = side.a
  force : v.b = forceMap side.b
  within : ∀ x ∈ Icc 0 w.c, 0 < side.y x
  below : ∀ x ∈ Ioo 0 w.c, side.y x < p.K
  regular : p.regular

namespace Projection
variable {w : Window v X}
section Coordinates
variable {B : (ℝ → ℝ) → ℝ → ℝ} (q : Projection p w B)

theorem yd (x : ℝ) : HasDerivAt q.side.y q.side.e x :=
  (((hasDerivAt_id' x).const_mul q.side.e).const_add q.side.m).congr_deriv (mul_one _)

theorem ys : q.side.y 0 = 1 := by simp [Side.y,q.root]

theorem away {x : ℝ} (hx : 0 < x) : q.side.y x ≠ 1 := by
  have he : q.side.e ≠ 0 := by
    intro h
    have he := q.side.unit
    rw [h] at he
    norm_num at he
  unfold Side.y
  rw [q.root]
  exact add_ne_left.mpr (mul_ne_zero he hx.ne')

def g : Window.Height w where
  H := height p ∘ q.side.y
  zero := by simp [height,q.ys]
  cont x hx := (continuousAt_const.sub ((p.F_deriv q.regular (q.within x hx)).continuousAt.comp
    (q.yd x).continuousAt)).continuousWithinAt
  deriv x hx := by
    have h := q.within x (Ioo_subset_Icc_self hx)
    apply (((p.F_deriv q.regular h).const_sub (p.F 1)).comp x (q.yd x)).congr_deriv
    rw [q.drag,p.drag_eq _ q.regular h,q.scale]; ring

def y := q.side.y ∘ q.g.inv.x

theorem yc : ContinuousOn q.y (Icc 0 q.g.flight.h) :=
  (continuous_iff_continuousAt.mpr (fun t => (q.yd t).continuousAt)).comp_continuousOn q.g.inv.cont

theorem start : q.y 0 = 1 := by rw [y,Function.comp_apply,q.g.i₀,q.ys]

theorem range {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : q.y x ∈ Ioo 0 p.K ∧ q.y x ≠ 1 := by
  have he := q.g.inv.interior hx
  exact ⟨⟨q.within _ (Ioo_subset_Icc_self he),q.below _ he⟩,q.away he.1⟩

theorem row {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : height p (q.y x) = x :=
  q.g.inv.right _ (Ioo_subset_Icc_self hx)

theorem damping {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) :
    v.a (q.g.inv.x x) = -(q.side.e*p.Fd (q.y x)) := by
  rw [q.drag,p.drag_eq _ q.regular (q.range hx).1.1,q.scale]
  dsimp only [y,Function.comp_apply]
  ring

theorem regular_row {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : p.Fd (q.y x) ≠ 0 :=
  right_ne_zero_of_mul (neg_ne_zero.mp ((q.damping hx) ▸ (w.pos _ (q.g.inv.interior hx)).ne'))

theorem position_d {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : HasDerivAt q.y (-1/p.Fd (q.y x)) x := by
  apply ((q.yd _).comp x (q.g.ideriv hx)).congr_deriv
  have hv := (w.pos _ (q.g.inv.interior hx)).ne'
  have hy := q.regular_row hx
  field_simp
  linarith only [q.damping hx]

end Coordinates
variable (q : Projection p w)

theorem eq {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : q.g.W x = p.D (q.y x) := by
  obtain ⟨hy,h₁⟩ := q.range hx
  have hv := (w.pos _ (q.g.inv.interior hx)).ne'
  unfold Window.Height.W
  apply (div_eq_iff hv).mpr
  rw [q.damping hx,q.force,id_eq,p.restoring_eq _ hy.1,q.scale]
  change -(q.side.e*(-1)^2*p.force (q.y x)) = _
  rw [p.force_eq h₁ hy.2.ne]
  ring

theorem deriv {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) : HasDerivAt q.g.W (p.slope (q.y x)) x := by
  obtain ⟨hy,h₁⟩ := q.range hx
  have hd := (p.D_deriv q.regular hy.1 h₁ hy.2.ne).comp x (q.position_d hx)
  have he : q.g.W =ᶠ[𝓝 x] p.D ∘ q.y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact q.eq hy
  exact (hd.congr_of_eventuallyEq he).congr_deriv (by field_simp [q.regular_row hx])

theorem second (hv : p.V ≠ 0) {x : ℝ} (hx : x ∈ Ioo 0 q.g.flight.h) :
    HasDerivAt (_root_.deriv q.g.W) (curv p (q.y x)) x := by
  obtain ⟨hy,h₁⟩ := q.range hx
  have hs := (sd p q.regular hv h₁ hy.2).differentiableAt
  have hd := hs.hasDerivAt.comp x (q.position_d hx)
  have he : _root_.deriv q.g.W =ᶠ[𝓝 x] p.slope ∘ q.y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (q.deriv hy).deriv
  exact (hd.congr_of_eventuallyEq he).congr_deriv (by unfold curv; ring)

end Projection

variable {r t : ℝ}

/-- The primitive is inverted on the primary open height interval. -/
structure Profile (p : DoubleParams) (r : ℝ) (value : ℝ → ℝ := p.D)
    (first : ℝ → ℝ := p.slope) (second : ℝ → ℝ := curv p) (bad : Set ℝ := ∅) where
  obs : TimedFlight r
  y : ℝ → ℝ
  start : y 0 = 1
  cont : ContinuousOn y (Icc 0 obs.v.h)
  row : ∀ x ∈ Ioo 0 obs.v.h, height p (y x) = x
  pos_d : ∀ x ∈ Ioo 0 obs.v.h, HasDerivAt y (-1/p.Fd (y x)) x
  eq : ∀ x ∈ Ioo 0 obs.v.h, obs.W x = value (y x)
  d : ∀ x ∈ Ioo 0 obs.v.h, HasDerivAt obs.W (first (y x)) x
  pc : ∀ x ∈ Ioo 0 obs.v.h, ContinuousAt (deriv obs.W) x
  ddAway : ∀ x ∈ Ioo 0 obs.v.h, y x ∉ bad → HasDerivAt (deriv obs.W) (second (y x)) x

theorem Profile.dd {W P Q : ℝ → ℝ} (q : Profile p r W P Q) (x : ℝ) (hx : x ∈ Ioo 0 q.obs.v.h) :
    HasDerivAt (deriv q.obs.W) (Q (q.y x)) x := q.ddAway x hx (by simp)

def Projection.profile {w : Window v X} (q : Projection p w) (hv : p.V ≠ 0) (hr : r = τ E) :
    Profile p r :=
  ⟨q.g.timed hr,q.y,q.start,q.yc,fun _ h => q.row h,fun _ h => q.position_d h,
    fun _ h => q.eq h,fun _ h => q.deriv h,fun _ h => (q.second hv h).continuousAt,fun _ h _ => q.second hv h⟩

structure Linked (e i : Profile p r) : Prop where
  range : Range p
  ep : ∀ x ∈ Ioo 0 e.obs.v.h, e.y x ∈ Ioo (floor p) 1
  ip : ∀ x ∈ Ioo 0 i.obs.v.h, i.y x ∈ Ioo 1 p.K
  mark : ∃ m < 1, ∀ x ∈ Ioo 0 e.obs.v.h,
    (e.y x < m → 0 < p.R (e.y x)) ∧ (m < e.y x → p.R (e.y x) < 0)
  inside : ∀ x ∈ Ioo 0 i.obs.v.h, p.R (i.y x) < 0
  p_eq : e.obs.p r = i.obs.p r
  n_eq : e.obs.n r = i.obs.n r
  duration : e.obs.v.duration = r
  turn : e.obs.v.n.speed e.obs.v.h = 0 ∧ e.obs.v.p.speed e.obs.v.h = 0

namespace Linked
variable {e i : Profile p r} (b : Linked e i) {x : ℝ}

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

theorem ipos (hx : x ∈ Ioo 0 i.obs.v.h) : 0 < i.obs.W x := by
  rw [i.eq _ hx]
  exact mul_pos (p.S_pos (zero_lt_one.trans (b.ip _ hx).1))
    (div_pos_of_neg_of_neg (b.inside _ hx) (p.A_middle (b.ip _ hx)))

theorem eneg (hx : x ∈ Ioo 0 e.obs.v.h) (h : p.R (e.y x) < 0) : e.obs.W x < 0 := by
  rw [e.eq _ hx]
  exact mul_neg_of_pos_of_neg (p.S_pos (b.epos hx))
    (div_neg_of_neg_of_pos h (p.A_low b.range.hp.1 (b.ep _ hx).2))

theorem pair (hr : 0 < r) : TimedFlight.Pair e.obs i.obs := by
  obtain ⟨m,hm,hs⟩ := b.mark
  have hc := e.cont.comp e.obs.cont e.obs.closed
  have he : m < (e.y ∘ e.obs.x) r := by rwa [Function.comp_apply,e.obs.endpoint,e.start]
  have ht : ∀ᶠ t in 𝓝[Ioc 0 r] r, m < e.y (e.obs.x t) :=
    (hc _ (right_mem_Ioc.mpr hr)) (Ioi_mem_nhds he)
  refine ⟨b.p_eq,b.n_eq,?_⟩
  have hh : 𝓝[<] r ≤ 𝓝[Ioc 0 r] r := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ioc_self))
  filter_upwards [hh ht,Ioo_mem_nhdsLT hr] with t ht hr
  exact ⟨b.eneg (e.obs.inside hr) ((hs _ (e.obs.inside hr)).2 ht),b.ipos (i.obs.inside hr)⟩

theorem after (h : TimedFlight.Last e.obs i.obs t) (hx : x ∈ Ioo (e.obs.x t) e.obs.v.h) :
    0 < e.obs.W x := by
  obtain ⟨m,hm,hs⟩ := b.mark
  have ht := e.obs.inside h.ht
  have hv := Ioo_subset_Ioo_left ht.1.le hx
  have hw : 0 < e.obs.W (e.obs.x t) := (mul_pos h.pos (b.ipos (i.obs.inside h.ht))).trans_le h.force
  have hy : e.y (e.obs.x t) ≤ m := by
    by_contra! hn
    exact hw.not_ge (b.eneg ht ((hs _ ht).2 hn)).le
  rw [e.eq _ hv]
  exact mul_pos (p.S_pos (b.epos hv))
    (div_pos ((hs _ hv).1 ((b.anti (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hv) hx.1).trans_le hy))
      (p.A_low b.range.hp.1 (b.ep _ hv).2))

theorem down (hj : 0 ≤ J p ∨ 3/2 < δ p) (hx : x ∈ Ioo 0 e.obs.v.h)
    (hg : 1/4 ≤ deriv e.obs.W x) : deriv (deriv e.obs.W) x < 0 := by
  rw [(e.d _ hx).deriv] at hg
  rw [(e.dd _ hx).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (b.range.exterior_cross hj (b.ep _ hx)
    ((p.gamma_lt b.range.hp).le.trans hg))) (b.ed hx)

theorem compare (hj : 0 ≤ J p) (h : TimedFlight.Last e.obs i.obs t) :
    TimedFlight.Comparison e.obs i.obs t := by
  have he : Ioo (e.obs.x t) e.obs.v.h ⊆ Ioo 0 e.obs.v.h := Ioo_subset_Ioo_left (e.obs.inside h.ht).1.le
  have hi : Ioo (i.obs.x t) i.obs.v.h ⊆ Ioo 0 i.obs.v.h := Ioo_subset_Ioo_left (i.obs.inside h.ht).1.le
  refine ⟨fun _ hx => (e.d _ hx).differentiableAt,fun _ hx => (i.d _ hx).differentiableAt,
    fun _ hx => (e.dd _ (he hx)).differentiableAt,fun _ hx => (i.dd _ (hi hx)).differentiableAt,
    fun _ hx => b.after h hx,fun _ hx => b.down (.inl hj) (he hx),?_,?_⟩
  · intro x hx hg
    rw [(i.dd _ (hi hx)).deriv]
    rw [(i.d _ (hi hx)).deriv] at hg
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (b.range.middle_cross hj (b.ip _ (hi hx))
      (by linarith only [hg,p.gamma_lt b.range.hp,b.range.ap]))) (b.id (hi hx))
  · intro u hu v hv hf hg
    rw [(e.dd _ (he hu)).deriv,(i.dd _ (hi hv)).deriv]
    rw [(e.d _ (he hu)).deriv,(i.d _ (hi hv)).deriv] at hg
    apply b.range.scaled hj (b.ep _ (he hu)) (b.ip _ (hi hv))
      ⟨h.pos,(h.small (b.pair (h.ht.1.trans h.ht.2))).le⟩ _ hg
    rw [e.row _ (he hu),i.row _ (hi hv)]
    linarith only [hf,h.height]

theorem order (hj : 0 ≤ J p) (ht : t ∈ Ioo 0 r) : e.obs.z t < i.obs.z t :=
  (b.pair (ht.1.trans ht.2)).order b.duration b.turn (fun _ h => b.compare hj h) ht

end Linked

end
end FourCycles.DoubleParams.Below
