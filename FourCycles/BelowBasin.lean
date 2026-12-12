module

public import FourCycles.SwingBend
public import FourCycles.BelowSelection

@[expose] public section

/-!
# The projection of the outermost selected orbit

On the near side of the restoring zero the exterior slope is
above a quarter. Adding any nonnegative nondecreasing divided
force preserves the sign condition for compact continuation.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting Response
variable {p : DoubleParams} {hp : p.regular} {m : Plane} {r : ℝ}

theorem swings (d : p.BelowData hp m r) :
    (∃ u : Swing (left p).a (left p).b d.v.E d.v.H, u.h = 1-d.graph.l) ∧
    (∃ v : Swing (right p).a (right p).b d.v.E d.v.H, v.h = d.graph.h-1) := by
  have he : (left p).b d.i.v.h < 0 := by
    have hh : (left p).y d.i.v.h = d.graph.l := by rw [left_y,d.i.height,d.bottom]; ring
    apply (left p).b_neg _ (hh.symm ▸ d.graph.lp)
    rw [hh]
    change (-1)*p.R d.graph.l < 0
    rw [neg_one_mul]
    exact neg_neg_of_pos (d.graph.below _ (left_mem_Ico.mpr d.graph.mark.1))
  have hi : (right p).b d.trial.v.h < 0 := by
    have hh : (right p).y d.trial.v.h = d.graph.h := by rw [right,BelowData.wing_y,d.trial.height,d.top]; ring
    apply (right p).b_neg _ (hh.symm ▸ d.graph.lp.trans d.graph.lh)
    rw [hh]
    change 1*p.R d.graph.h < 0
    rw [one_mul]
    exact d.graph.above _ (right_mem_Ioc.mpr d.graph.mark.2)
  have huo : ∃ u : Swing d.i.v.a d.i.v.b d.v.E (d.s.i.M d.v.E), u.h = 1-d.graph.l :=
    ⟨fromTraversal d.i.v (by rw [d.i.force]; exact he),d.i.height.trans (congrArg (1-·) d.bottom)⟩
  have hui : ∃ u : Swing d.trial.v.a d.trial.v.b d.v.E (d.s.o.M d.v.E), u.h = d.graph.h-1 :=
    ⟨fromTraversal d.trial.v (by rw [d.trial.force]; exact hi),d.trial.height.trans (congrArg (·-1) d.top)⟩
  rw [d.i.drag,d.i.force,d.s.i.landing] at huo
  rw [d.trial.drag,d.trial.force,d.s.o.landing] at hui
  exact ⟨huo,hui⟩

structure Basin (p : DoubleParams) where
  m : ℝ
  g : p.Graph m
  s : Range p
  hl : 0 < p.L
  low : floor p < g.l
  mark : m < 1
  crosses : 1 < g.h
  focus : 1/4 < p.slope m

def basin (d : p.BelowData hp m r) (hm : m ∈ p.field.good) (hq : 1 < p.q) (hL : 0 < p.L) (hv : 0 < p.V) :
    Basin p :=
  ⟨m.2,d.graph,⟨hp,hq,d.residue,hv⟩,hL,(d.floor hq).trans_eq d.bottom,d.mark,
    d.v.middle.2.trans_eq d.top,mark_slope hp hm (d.graph.lp.trans d.graph.mark.1) d.mark⟩

namespace Basin
variable (w : Basin p) {x y k : ℝ}

def A := 1-w.g.l
def B := w.g.h-1

theorem width : w.A < 1-floor p := sub_lt_sub_left w.low _
theorem narrow : w.A < 1 := sub_lt_self _ w.g.lp
theorem ep (hx : x ∈ Ioc 0 w.A) : 1-x ∈ Ico w.g.l 1 :=
  ⟨by unfold A at hx; linarith only [hx.2],sub_lt_self _ hx.1⟩

theorem drag (hx : x ∈ Ioc 0 w.A) : 0 < (left p).a x :=
  left_pos w.s.hp ⟨hx.1,hx.2.trans_lt w.narrow⟩
theorem cf (hx : x ∈ Icc 0 w.A) : ContDiffAt ℝ ω (left p).a x ∧ ContDiffAt ℝ ω (left p).b x := by
  have hh : 0 < (left p).y x := by rw [left_y]; exact sub_pos.mpr (hx.2.trans_lt w.narrow)
  exact ⟨(left p).smooth_a hh,(left p).smooth_b hh⟩

theorem tail : Tail p w.B (right p).b := by
  refine ⟨w.s.hp,?_,?_,fun x hx => (right_smooth p hx.1).2⟩
  · intro x hx
    have ht : (right p).y x ∈ Ioc w.m w.g.h := by
      rw [right,BelowData.wing_y]; unfold B at hx
      constructor <;> linarith only [hx.1,hx.2,w.mark]
    apply (right p).b_neg _ ((w.g.lp.trans w.g.mark.1).trans ht.1)
    change 1*p.R _ < 0
    rw [one_mul]
    exact w.g.above _ ht
  intro x hx
  have hy : p.K < (right p).y x := by rw [right,BelowData.wing_y]; linarith only [hx.1]
  have hi := w.s.hp.1.trans hy
  have hr := w.g.below_ratio w.s.hp w.s.hq w.hl w.s.hv.le w.mark
  have hs := (below_high w.s.hp w.s.hq w.hl w.s.hu hr hy).trans (p.gamma_lt w.s.hp)
  rw [p.slope_discriminant _ w.s.hp (zero_lt_one.trans hi) hi.ne' hy.ne']
  exact mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) (beyond w.s.hp hx.1)) (sub_pos.mpr hs)

include w in
theorem alternative : 0 ≤ J p ∨ 3/2 < δ p :=
  (necessary p w.s.hp w.s.hq w.s.hv w.g w.mark).imp_left le_of_lt

theorem critical (hy : y ∈ Ico w.m 1) : 1/4 < p.slope y := by
  rcases hy.1.eq_or_lt with he | he
  · rw [←he]; exact w.focus
  have hs : Icc w.m y ⊆ Ioo (floor p) 1 :=
    fun _ ht => ⟨(w.low.trans w.g.mark.1).trans_le ht.1,ht.2.trans_lt hy.2⟩
  let f := fun t => p.slope t-1/4
  have hd (u : ℝ) (hu : u ∈ Icc w.m y) : HasDerivAt f (deriv p.slope u) u :=
    (sd p w.s.hp w.s.hv.ne' (hs hu).2.ne ((hs hu).2.trans w.s.hp.1)).differentiableAt.hasDerivAt.sub_const _
  exact sub_pos.mp (Excursion.upcross (f := f) he (fun _ hu => (hd _ hu).differentiableAt) (by
    intro u hu h
    rw [(hd u hu).deriv]
    exact w.s.exterior_cross w.alternative (hs hu) ((p.gamma_lt w.s.hp).le.trans_eq (sub_eq_zero.mp h).symm))
    (sub_nonneg.mpr w.focus.le))

theorem near : StrictAntiOn p.D (Ico w.m 1) := by
  have hd (y : ℝ) (hy : y ∈ Ico w.m 1) := p.D_deriv w.s.hp ((w.g.lp.trans w.g.mark.1).trans_le hy.1)
    hy.2.ne (hy.2.trans w.s.hp.1).ne
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
  intro x hx
  have hh := interior_subset hx
  rw [(hd _ hh).deriv]
  have hs := w.critical hh
  have hf := p.Fd_pos ((w.g.lp.trans w.g.mark.1).trans_le hh.1) (p.A_low w.s.hp.1 hh.2)
  nlinarith only [hs,hf]

def addForce (p : DoubleParams) (k : ℝ → ℝ) (x : ℝ) := (left p).b x-k x*(left p).a x

theorem force_eq (k : ℝ → ℝ) (hx : x ∈ Ioc 0 w.A) :
    -addForce p k x = (p.D (1-x)+k x)*(left p).a x := by
  have hu := w.ep hx
  have he : (left p).y x ∈ Ico w.g.l 1 := by rwa [left_y]
  have h := divided (left p) w.s.hp rfl (w.g.lp.trans_le he.1) he.2.ne (he.2.trans w.s.hp.1).ne
  rw [left_y] at h
  unfold addForce
  linarith only [h]

include w in
theorem first (k : ℝ → ℝ) : 0 < addForce p k 0 := by
  have h : (left p).a 0 = 0 := by rw [left_a w.s.hp zero_lt_one]; simp [Fd,DoubleParams.A]
  have h₁ : (left p).y 0 = 1 := by rw [left_y,sub_zero]
  rw [addForce,h,mul_zero,sub_zero,p.restoring_eq _ (by rw [h₁]; exact zero_lt_one),h₁]
  change 0 < (-1)*(-1)^2*p.force 1
  have hr := w.g.above _ ⟨w.mark,w.crosses.le⟩
  have hs := p.S_pos (show (0:ℝ)<1 from zero_lt_one)
  simp only [force,one_pow,neg_one_sq,div_one,mul_one,neg_one_mul,neg_pos]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs) hr

theorem signs (k : ℝ → ℝ) (hk : ∀ x ∈ Ioc 0 w.A, 0 ≤ k x) (hr : MonotoneOn k (Ioc 0 w.A)) :
    Signs (left p).a (addForce p k) w.A := by
  refine ⟨?_,fun _ hx _ _ hy => (w.drag ⟨hx.1.trans hy.1,hy.2.le⟩).le⟩
  intro x hx hb y hy
  have hy' : y ∈ Ioc 0 w.A := ⟨hy.1,hy.2.le.trans hx.2⟩
  refine ⟨(w.drag hy').le,?_⟩
  have hh := w.ep hx
  have hl := w.ep hy'
  have hu : p.D (1-x)+k x ≤ 0 := nonpos_of_mul_nonpos_left
    ((w.force_eq k hx).symm.trans_le (neg_nonpos.mpr hb)) (w.drag hx)
  have h₁ : w.m ≤ 1-x := by
    by_contra! hn
    have hR := w.g.below _ ⟨hh.1,hn⟩
    have hp : 0 < p.D (1-x) := mul_pos (p.S_pos (w.g.lp.trans_le hh.1))
      (div_pos hR (p.A_low w.s.hp.1 hh.2))
    exact hu.not_gt (add_pos_of_pos_of_nonneg hp (hk _ hx))
  have hxy : 1-x < 1-y := sub_lt_sub_left hy.2 _
  have hd := w.near ⟨h₁,hh.2⟩ ⟨h₁.trans hxy.le,hl.2⟩ hxy
  have hv := (add_lt_add_of_lt_of_le hd (hr hy' hx hy.2.le)).trans_le hu
  exact (neg_nonpos.mp ((w.force_eq k hy').trans_le (mul_neg_of_neg_of_pos hv (w.drag hy')).le))

theorem varied {R : ℝ} (k : ℝ → ℝ → ℝ)
    (hs : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc 0 w.A, ContDiffAt ℝ ω (Function.uncurry k) (s,x))
    (hk : ∀ s ∈ Icc 0 R, ∀ x ∈ Ioc 0 w.A, 0 ≤ k s x)
    (hm : ∀ s ∈ Icc 0 R, MonotoneOn (k s) (Ioc 0 w.A)) :
    Shooting.Strip (left p).a (fun s => addForce p (k s)) R w.A := by
  refine ⟨fun s hu x hx => ?_,fun s hu => w.signs _ (hk s hu) (hm s hu)⟩
  obtain ⟨ha,hb⟩ := w.cf hx
  have ha' : ContDiffAt ℝ ω (fun y : Plane => (left p).a y.2) (s,x) := ha.comp (s,x) contDiffAt_snd
  have hb' : ContDiffAt ℝ ω (fun y : Plane => (left p).b y.2) (s,x) := hb.comp (s,x) contDiffAt_snd
  exact ⟨ha,hb'.sub ((hs s hu x hx).mul ha')⟩

theorem boosted (R : ℝ) : Shooting.Strip (left p).a (boost (left p).a (left p).b) R w.A :=
  w.varied (fun s _ => s) (fun _ _ _ _ => contDiffAt_fst) (fun _ h _ _ => h.1) (fun _ _ _ _ _ _ _ => le_rfl)

def landscape (hj : 0 ≤ J p) (hk : 0 ≤ k) :
    Landscape p w.A w.B (boost (left p).a (left p).b k) (right p).b where
  range := w.s
  width := w.width
  signs := (w.boosted k).signs _ (right_mem_Icc.mpr hk)
  first := w.first (fun _ => k)
  restoring := w.tail.sign
  e := Shape.shift p k
  i := Shape.shift p 0
  ev := Shape.base p w.s.hp w.s.hv.ne' _ (fun _ h => ⟨⟨(floor_pos p w.s.hq).trans h.1,h.2.trans w.s.hp.1⟩,h.2.ne⟩)
  iv := Shape.base p w.s.hp w.s.hv.ne' _ (fun _ h => ⟨⟨zero_lt_one.trans h.1,h.2⟩,h.1.ne'⟩)
  exterior x hx := by rw [left_y]; exact w.force_eq (fun _ => k) (Ioo_subset_Ioc_self hx)
  interior x hx he := by
    have hy : (right p).y x ∈ Ioo 1 p.K := by rw [right,BelowData.wing_y]; constructor <;> linarith only [hx.1,he]
    simp only [Shape.shift,add_zero]
    exact divided (right p) w.s.hp rfl (zero_lt_one.trans hy.1) hy.1.ne' hy.2.ne
  test := w.s.nonnegative hj _ _

end Basin
end
end FourCycles.DoubleParams.Below
