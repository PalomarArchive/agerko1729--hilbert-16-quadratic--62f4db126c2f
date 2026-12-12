module

public import FourCycles.JacobiJoins

@[expose] public section

/-!
# Comparison of oblique excursions by height, §§14–15

The analytic conditions on the rising branch are expressed in
height. This file transports the minimum, the modification cut and
any cutoff for additional stationary points to the two signed
projective legs.
-/

noncomputable section
namespace FourCycles.Jacobi

open Set Filter Response Motion
open scoped Topology

variable {a : Angular} {p : DoubleParams} {M τ : ℝ → ℝ} {E T d ε B : ℝ}

/-- A physical traversal read in a projected oblique chart. -/
structure Stage (p : DoubleParams) (a : Angular) (ε B : ℝ) (M τ : ℝ → ℝ) (E T d : ℝ) where
  s : Side p.chart
  b : Band a s ε B
  H : ℝ
  v : s.Data M τ E H
  within : v.v.h < a.row ε B
  time : τ E = T
  variation : deriv τ E = d
  positive : 0 < d

namespace Stage

variable (o : Stage p a ε B M τ E T d)

def leg := o.b.leg o.v o.within o.time o.variation o.positive
def law := o.b.law o.v o.within o.leg rfl
def Y := o.leg.visits.heightAt

theorem reach {x : ℝ} (hx : x ∈ Ioc 0 o.leg.fold.H) : x ∈ Ioo 0 (o.b.ω B) :=
  o.b.lifted o.v o.within hx

theorem turn : o.leg.F.C.a o.leg.F.C.τ = o.law.l o.leg.fold.H :=
  o.leg.turn_slope.trans (o.law.along_slope (right_mem_Ioc.mpr o.v.v.pos))

theorem input {x : ℝ} (hx : x ∈ Ioo 0 T) :
    o.leg.visits.input x = o.law.l (o.leg.fold.Y (o.leg.visits.s x)) :=
  o.law.a (o.leg.visits.out_mem hx)

theorem deficit {σ x : ℝ} (hx : point σ x ∈ Ioo (0:ℝ) 1) :
    deficitAt o.leg.F (point σ x) = 1/4-o.law.l (o.Y σ x) := by
  have ht := o.leg.F.time_open hx
  have he := o.leg.F.rate.slope ht
  rw [show o.leg.F.C.r (o.leg.F.time σ x) = _ from o.leg.F.C.r_time (Ioo_subset_Icc_self hx),
    o.law.a ht] at he
  rw [deficitAt,←he]; rfl

theorem nonpos {σ x : ℝ} (hx : point σ x ∈ Ioo (0:ℝ) 1) (hn : deriv o.law.l (o.Y σ x) ≤ 0) :
    o.leg.F.Z (point σ x) ≤ 0 := by
  have ht := o.leg.F.time_open hx
  have he := o.leg.F.rate.eqCurvature _ ht
  rw [show o.leg.F.C.r (o.leg.F.time σ x) = _ from o.leg.F.C.r_time (Ioo_subset_Icc_self hx),
    o.law.b ht] at he
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn) (o.leg.F.C.y_pos (Ioo_subset_Icc_self ht)).le)
    (sq_nonneg _)

theorem anti {σ : ℝ} (hs : σ = -1 ∨ σ = 1) : StrictAntiOn (o.Y σ) (Icc 0 (1/2)) :=
  o.leg.visits.heightAt_anti hs o.leg.fold.Y_cont

def Restoring := ∀ y ∈ Ioc 0 o.leg.fold.H, 0 < o.leg.fold.W y

theorem of_force (hf : ∀ x ∈ Ioc 0 o.v.v.h, o.v.v.b x < 0) : o.Restoring := by
  intro x hx
  let f := o.leg.fold
  have hm := f.X_mem (Ioc_subset_Icc_self hx)
  have hi := f.f_X (Ioc_subset_Icc_self hx)
  have hp : 0 < f.X x := hm.1.lt_of_ne (by intro hz; rw [←hz,f.start] at hi; exact hx.1.ne hi)
  have hu : f.X x ∈ Ioc 0 o.v.v.h := ⟨hp,hm.2⟩
  exact div_pos (neg_pos.mpr (hf _ hu)) (o.v.v.damping _ hu)

variable {Mi Me ti te : ℝ → ℝ} (i : Stage p a (-1) B Mi ti E (te E) d)
  (e : Stage p a 1 a.cap Me te E (te E) d) (g : a.Regular)

def slopes : ProjectedSlopes e.leg.F i.leg.visits := by
  let w := e.b.w e.leg.fold.H
  have hw := e.b.outer_w (e.reach (right_mem_Ioc.mpr e.leg.fold.pos))
  have he : e.leg.F.C.a e.leg.F.C.τ = a.slope w := e.turn
  refine ⟨a.D,a.σ,a.j,w,a.B,g.domainAt hw,g.cubic,?_,?_,?_⟩
  · rw [he]; exact (g.margin hw).2.1.le
  · rw [←a.param,he]; exact (g.exterior_cubic hw).le
  · intro t ht
    have hv := i.leg.visits.out_mem ht
    have hu := i.reach (i.leg.fold.Y_mem hv)
    let r := i.b.w (i.leg.fold.Y (i.leg.visits.s t))
    have hr : r < 0 := by dsimp only [r,Band.w]; rw [neg_one_mul]; exact neg_neg_of_pos (i.b.rev.interior hu).1
    refine ⟨a.Z r,(mul_pos a.jPos (by linarith)).le,?_⟩
    rw [←a.param]
    exact (congrArg (fun u => gamma a.P-u) (i.input ht)).trans_le (g.interior_cubic hr).le

end Stage

namespace Stage

variable (o : Stage p a ε B M τ E T d) {σ x y z : ℝ}

def cut (σ : ℝ) := Function.invFunOn (o.Y σ) (Icc 0 (1/2))

theorem rangeY (hs : σ = -1 ∨ σ = 1) : SurjOn (o.Y σ) (Icc 0 (1/2)) (Icc 0 o.leg.fold.H) := by
  have he := intermediate_value_Icc' (show (0:ℝ) ≤ 1/2 by norm_num)
    (o.leg.visits.heightAt_cont hs o.leg.fold.Y_cont)
  rwa [o.leg.height_turn,o.leg.height_end hs] at he

theorem cut_mem (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Icc 0 o.leg.fold.H) :
    o.cut σ x ∈ Icc 0 (1/2) := (o.rangeY hs).mapsTo_invFunOn hx

theorem Y_cut (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Icc 0 o.leg.fold.H) :
    o.Y σ (o.cut σ x) = x := (o.rangeY hs).rightInvOn_invFunOn hx

theorem cut_anti (hs : σ = -1 ∨ σ = 1) : StrictAntiOn (o.cut σ) (Icc 0 o.leg.fold.H) := by
  intro x hx y hy hh
  by_contra! hn
  have hu := (o.anti hs).antitoneOn (o.cut_mem hs hx) (o.cut_mem hs hy) hn
  rw [o.Y_cut hs hy,o.Y_cut hs hx] at hu
  exact hh.not_ge hu

theorem cut_open (hs : σ = -1 ∨ σ = 1) (hx : x ∈ Ioo 0 o.leg.fold.H) :
    o.cut σ x ∈ Ioo 0 (1/2) := by
  have hd := Ioo_subset_Icc_self hx
  have h₀ := left_mem_Icc.mpr o.leg.fold.pos.le
  have h₁ := right_mem_Icc.mpr o.leg.fold.pos.le
  exact ⟨(o.cut_mem hs h₁).1.trans_lt (o.cut_anti hs hd h₁ hx.2),
    (o.cut_anti hs h₀ hd hx.1).trans_le (o.cut_mem hs h₀).2⟩

theorem cut_zero (hs : σ=-1 ∨ σ=1) : o.cut σ 0 = 1/2 := by
  apply (o.anti hs).injOn (o.cut_mem hs (left_mem_Icc.mpr o.leg.fold.pos.le)) (by norm_num)
  exact (o.Y_cut hs (left_mem_Icc.mpr o.leg.fold.pos.le)).trans (o.leg.height_end hs).symm

theorem before_cut (hs : σ = -1 ∨ σ = 1) (hy : y ∈ Icc 0 o.leg.fold.H)
    (hx : x ∈ Ico 0 (o.cut σ y)) : y < o.Y σ x := by
  have ht := o.cut_mem hs hy
  exact (o.Y_cut hs hy).symm.trans_lt (o.anti hs ⟨hx.1,hx.2.le.trans ht.2⟩ ht hx.2)

theorem between_cuts (hs : σ = -1 ∨ σ = 1) (hy : y ∈ Icc 0 o.leg.fold.H)
    (hz : z ∈ Icc 0 o.leg.fold.H) (hx : x ∈ Icc (o.cut σ z) (o.cut σ y)) : o.Y σ x ∈ Icc y z := by
  have ht := o.cut_mem hs hy
  have hu := o.cut_mem hs hz
  have hm : x ∈ Icc 0 (1/2) := ⟨hu.1.trans hx.1,hx.2.trans ht.2⟩
  exact ⟨(o.Y_cut hs hy).symm.trans_le ((o.anti hs).antitoneOn hm ht hx.2),
    ((o.anti hs).antitoneOn hu hm hx.1).trans_eq (o.Y_cut hs hz)⟩

theorem at_cut (hs : σ = -1 ∨ σ = 1) (hy : y ∈ Icc 0 o.leg.fold.H)
    (hx : x ∈ Icc 0 (o.cut σ y)) : y ≤ o.Y σ x := by
  have ht := o.cut_mem hs hy
  exact (o.Y_cut hs hy).symm.trans_le ((o.anti hs).antitoneOn ⟨hx.1,hx.2.trans ht.2⟩ ht hx.2)

theorem after_cut (hs : σ = -1 ∨ σ = 1) (hy : y ∈ Icc 0 o.leg.fold.H)
    (hx : x ∈ Icc (o.cut σ y) (1/2)) : o.Y σ x ≤ y := by
  have ht := o.cut_mem hs hy
  exact ((o.anti hs).antitoneOn ht ⟨ht.1.trans hx.1,hx.2⟩ hx.1).trans_eq (o.Y_cut hs hy)

end Stage

namespace Stage

variable {Mi Me ti te : ℝ → ℝ} (i : Stage p a (-1) B Mi ti E (te E) d)
  (e : Stage p a 1 a.cap Me te E (te E) d) (g : a.Regular)

def outerQ (σ : ℝ) := e.leg.visits.lift σ (e.b.path g).blend.M

include g in
theorem outer_curvature {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ e.leg.F.Z x :=
  (e.b.outer_Z g e.v e.within e.leg rfl hx).le

include g in
theorem lower_deficit {σ x : ℝ} (hx : point σ x ∈ Ioo (0:ℝ) 1) :
    e.leg.F.δ ≤ deficitAt e.leg.F (point σ x) := by
  have ht := e.leg.F.time_open hx
  have hm := Visits.slope_max (fun _ hu => e.outer_curvature g hu) ht
  rw [e.law.a ht] at hm
  rw [e.deficit hx]
  exact sub_le_sub_left hm _

/-- The descending branch may have extra stationary points
only in the part above the largest exterior slope. -/
structure Shape where
  r : Leg.Rising i.law
  high : e.leg.F.C.a e.leg.F.C.τ ≤ i.law.l r.cut
  cutoff : ℝ
  order : 0 ≤ cutoff ∧ cutoff ≤ r.low
  low : ∀ y ∈ Ioc 0 r.low, i.law.l r.low ≤ i.law.l y
  negative : ∀ y ∈ Ioc 0 r.low, cutoff ≤ y → deriv i.law.l y ≤ 0
  early : ∀ y ∈ Ioo 0 cutoff, e.leg.F.C.a e.leg.F.C.τ ≤ i.law.l y

namespace Shape

variable {i e} (j : Shape i e) (he : e.Restoring) {σ x : ℝ}

def H (σ : ℝ) := j.r.Q σ/e.outerQ g σ

theorem low_mem : j.r.low ∈ Ioo 0 i.leg.fold.H := ⟨j.r.positive,j.r.low_top⟩
theorem cut_mem : j.r.cut ∈ Ioo 0 i.leg.fold.H := ⟨j.r.positive.trans j.r.cuts,j.r.cut_top⟩
theorem stop_mem : j.cutoff ∈ Icc 0 i.leg.fold.H := ⟨j.order.1,j.order.2.trans j.r.low_top.le⟩

include he in
theorem probe (hs : σ=-1 ∨ σ=1) (hx : x ∈ Ico 0 (i.cut σ j.r.low)) :
    ContinuousAt (j.H g σ) x ∧ Nonempty (RootVisit i.leg.F e.leg.F σ x (j.r.k σ x) (j.H g σ)) := by
  have hu : x ∈ Ico (0:ℝ) (1/2) := ⟨hx.1,hx.2.trans (i.cut_open hs j.low_mem).2⟩
  have hz := i.before_cut hs (Ioo_subset_Icc_self j.low_mem) hx
  obtain ⟨w⟩ := j.r.probe hs hu hz
  have ho : σ^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have hv := open_leg hs hu
  let b := e.b.outerData g e.v e.within e.leg rfl ho hv
  exact ⟨w.cont.div b.diff.self_of_nhds.continuousAt b.pos.ne',⟨w.visit b
    (e.b.exterior g e.v e.within e.leg rfl he ho hv) (e.b.speed_bound g e.v e.within e.leg rfl he ho hv)
    (e.b.true_root g e.v e.within e.leg rfl ho hv)⟩⟩

def leg (σ : ℝ) (hs : σ = -1 ∨ σ = 1) : RootLeg i.leg.F e.leg.F σ := by
  have hn := Ioo_subset_Icc_self j.cut_mem
  have hl := Ioo_subset_Icc_self j.low_mem
  have hb := i.cut_open hs j.low_mem
  have ha := i.cut_open hs j.cut_mem
  have hc := i.cut_mem hs j.stop_mem
  have hnear (x : ℝ) (hx : x ∈ Icc 0 (i.cut σ j.r.cut)) : i.Y σ x ∈ Icc j.r.cut i.leg.fold.H :=
    ⟨i.at_cut hs hn hx,(i.leg.height_pos (open_leg hs ⟨hx.1,hx.2.trans_lt ha.2⟩)).2⟩
  refine ⟨j.H g σ,j.r.k σ,i.cut σ j.r.cut,i.cut σ j.r.low,i.cut σ j.cutoff,ha.1,
    i.cut_anti hs hl hn j.r.cuts,hb.2,(i.cut_anti hs).antitoneOn j.stop_mem hl j.order.2,hc.2,
    fun _ hx => (j.probe g he hs hx).1.continuousWithinAt,fun _ hx => (j.probe g he hs hx).2,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact j.r.antitone (hnear _ hy) (hnear _ hx)
      ((i.anti hs).antitoneOn ⟨hx.1,hx.2.trans ha.2.le⟩ ⟨hy.1,hy.2.trans ha.2.le⟩ hxy)
  · intro x hx
    exact j.r.unchanged (i.after_cut hs hn ⟨hx.1,(hx.2.trans hb.2).le⟩)
  · intro x hx
    rw [i.deficit (open_leg hs ⟨hx.1,hx.2.trans_lt ha.2⟩)]
    have hw := hnear x hx
    exact sub_le_sub_left (j.high.trans (j.r.rising.monotoneOn ⟨j.r.cuts.le,hn.2⟩
      ⟨j.r.cuts.le.trans hw.1,hw.2⟩ hw.1)) _
  · intro x hx
    have hz := open_leg hs ⟨hb.1.le.trans hx.1,hx.2⟩
    rw [i.deficit hz,i.deficit (open_leg hs (Ioo_subset_Ico_self hb)),i.Y_cut hs hl]
    exact sub_le_sub_left (j.low _ ⟨(i.leg.height_pos hz).1,i.after_cut hs hl ⟨hx.1,hx.2.le⟩⟩) _
  · intro x hx hr
    have hz := open_leg hs ⟨hb.1.le.trans hx.1,hr⟩
    have hm := i.between_cuts hs j.stop_mem hl hx
    exact i.nonpos hz (j.negative _ ⟨(i.leg.height_pos hz).1,hm.2⟩ hm.1)
  · intro x hx
    have hz := open_leg hs ⟨hc.1.trans hx.1.le,hx.2⟩
    have hlt := (i.anti hs hc ⟨hc.1.trans hx.1.le,hx.2.le⟩ hx.1).trans_eq (i.Y_cut hs j.stop_mem)
    rw [i.deficit hz]
    exact (sub_le_sub_left (j.early _ ⟨(i.leg.height_pos hz).1,hlt⟩) _).trans (e.lower_deficit g hz)

def roots : RootComparison i.leg.F e.leg.F where
  arc := (e.b.deficit g e.v e.within e.leg rfl he).arc
  exterior := fun _ hz => e.outer_curvature g hz
  leg := j.leg g he
  common := by
    intro σ hs
    change j.H g σ 0 = j.H g 1 0
    simp only [H,Leg.Rising.Q,outerQ,Pi.div_apply,Visits.lift,point,mul_zero,add_zero,
      SingularFlight.time_turn,Leg.height_turn]

end Shape

end Stage

namespace Stage
variable {Mi Me ti te : ℝ → ℝ} (i : Stage p a (-1) B Mi ti E (te E) d)
  (e : Stage p a 1 a.cap Me te E (te E) d) (g : a.Regular)

theorem early_w {x : ℝ} (hx : x ∈ Ioc 0 i.leg.fold.H) : i.b.w x < 0 := by
  rw [Band.w,neg_one_mul]
  exact neg_neg_of_pos (i.b.rev.interior (i.reach hx)).1

include g in
theorem early_slope : ∀ᶠ x in 𝓝[>] (0:ℝ), gamma a.P < i.law.l x := by
  have ht := (i.reach (right_mem_Ioc.mpr i.leg.fold.pos)).2
  have hh : 0 < i.b.ω B := i.leg.fold.pos.trans ht
  have hz : i.b.w 0 = 0 := by
    have he := i.b.rev.left 0 (left_mem_Icc.mpr i.b.width.le)
    rw [i.b.origin] at he
    rw [Band.w,he,mul_zero]
  have hw : ContinuousWithinAt i.b.w (Icc 0 (i.b.ω B)) 0 :=
    continuousWithinAt_const.mul (i.b.rev.cont 0 (left_mem_Icc.mpr hh.le))
  have hv : Continuous a.numerator := by unfold Angular.numerator Angular.N Angular.Z; fun_prop
  have h₀ := hv.continuousAt.comp_continuousWithinAt hw
  have hk := h₀.eventually (eventually_gt_nhds (show 0 < (a.numerator ∘ i.b.w) 0 by
    rw [Function.comp_apply,hz]; exact Angular.regular_origin g))
  filter_upwards [Ioo_mem_nhdsGT i.leg.fold.pos, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hk)] with x hx hu
  have hn := i.early_w (Ioo_subset_Ioc_self hx)
  have hnum : 0 < a.numerator (i.b.w x) := hu ⟨hx.1.le,(hx.2.trans ht).le⟩
  change gamma a.P < a.slope (i.b.w x)
  rw [Angular.slope,a.loss_eq hn.ne]
  have hp : i.b.w x^3 < 0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_neg hn) hn
  linarith only [div_neg_of_pos_of_neg hnum hp]

include g in
theorem distinct : ∃ x ∈ Ioo 0 (min i.leg.fold.H e.leg.fold.H), i.leg.fold.W x ≠ e.leg.fold.W x := by
  by_contra! hn
  have hh := lt_min i.leg.fold.pos e.leg.fold.pos
  obtain ⟨y,hy,hj⟩ := ((i.early_slope g).and (Ioo_mem_nhdsGT hh)).exists
  have hp : y ∈ Ioo 0 i.leg.fold.H := ⟨hj.1,hj.2.trans_le (min_le_left _ _)⟩
  have hq : y ∈ Ioo 0 e.leg.fold.H := ⟨hj.1,hj.2.trans_le (min_le_right _ _)⟩
  have he : i.leg.fold.W =ᶠ[𝓝 y] e.leg.fold.W := Eventually.mono (isOpen_Ioo.mem_nhds hj) hn
  have hm := (i.law.folded_deriv hp).unique ((e.law.folded_deriv hq).congr_of_eventuallyEq he)
  have hl : e.law.l y < gamma a.P := sub_pos.mp (e.b.deficit_pos g (e.reach (Ioo_subset_Ioc_self hq)))
  exact hy.not_ge (hm.trans_lt hl).le

namespace Shape
variable {i e} (j : Shape i e) (he : e.Restoring)

include j in
theorem upper : 1/4 < i.v.v.slope i.v.v.h := by
  rw [←i.leg.turn_slope,i.turn,←j.r.quarter]
  exact j.r.rising ⟨j.r.cuts.le.trans j.r.order,j.r.top.le⟩ ⟨j.r.low_top.le,le_rfl⟩ j.r.top

variable (hm : Mi E = Me E) (ho : Changes i.v.v e.v.v)
  (hd : e.leg.F.J (1/2) < i.leg.F.J (1/2) → ∀ t ∈ Ioo 0 (te E), deriv i.leg.visits.u t ≤ 0)

def comparison (hl : e.leg.F.J (1/2) < i.leg.F.J (1/2) → j.cutoff = 0) :
    Comparison i.leg e.leg where
  matched := hm
  upper := j.upper
  distinct := i.distinct e g
  incoming := e.b.incoming g e.v e.within e.leg rfl he
  inForce := rfl
  inHeight := rfl
  inSpeed := rfl
  roots := j.roots g he
  ordered := ho
  slopes := i.slopes e g
  sampled := fun s hs => Leg.Deficit.sampled (h := e.law) ⟨hs.1,hs.2.trans e.leg.F.C.turn.2⟩
  decrease := hd
  stop := by
    intro ht
    change (1:ℝ)/2 ≤ i.cut (-1) j.cutoff
    rw [hl ht,i.cut_zero (Or.inl rfl)]

include g he hm ho hd in
theorem sign (hl : e.leg.F.J (1/2) < i.leg.F.J (1/2) → j.cutoff = 0) :
    iteratedDeriv 3 (Me-Mi) E < 0 := (j.comparison g he hm ho hd hl).sign

/-- Quantitative constraints on additional stationary points used
in Lemma 15.16. -/
def Stationary : Prop :=
  0 < j.cutoff → 2/9 < e.leg.F.C.a e.leg.F.C.τ →
    ∃ b ∈ Ioo (0:ℝ) (2/25), e.leg.F.C.a e.leg.F.C.τ < Bump.l b ∧
      ∀ t ∈ Ioo 0 (te E), Bump.Deficit b t (i.leg.visits.input t)

include g hm ho hd in
theorem stop (hs : j.Stationary) (ht : e.leg.F.J (1/2) < i.leg.F.J (1/2)) : j.cutoff = 0 := by
  by_contra hn
  have he : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ e.leg.F.Z x := fun _ hx => e.outer_curvature g hx
  have h₁ := i.leg.terminal.1.trans e.leg.terminal.1.symm
  have h₂ := i.leg.terminal.2.trans (congrArg (fun r => Real.sqrt (2*r)) hm |>.trans e.leg.terminal.2.symm)
  let v := i.leg.visits
  let w := e.leg.visits
  obtain ⟨z,_⟩ := v.orderSwitch w (Motion.ordered i.leg e.leg ho)
  have hv := (v.early w z h₁ h₂ ht he (i.slopes e g).lower (hd ht)).2.1
  unfold SingularFlight.δ at hv
  obtain ⟨b,hb,hl,hdef⟩ := hs (j.order.1.lt_of_ne' hn) (by linarith only [hv])
  have hz : v.z (te E) = w.z (te E) := by
    rw [Visits.z,Visits.z,v.ends.1,w.ends.1,v.ends.2,w.ends.2,h₁,h₂]
  have hT := Bump.duration hb v.response w.response hz hdef
    (fun t ht => (Visits.slope_max he (w.out_mem ht)).trans_lt hl)
  exact ht.not_ge (Circle.short v w z h₁ h₂ he (hl.trans (Bump.slopes hb).2) (hd ht) hT)

include g he hm ho hd in
theorem sign_of_stationary (hs : j.Stationary) : iteratedDeriv 3 (Me-Mi) E < 0 :=
  j.sign g he hm ho hd (j.stop g hm ho hd hs)

end Shape
end Stage

end FourCycles.Jacobi
