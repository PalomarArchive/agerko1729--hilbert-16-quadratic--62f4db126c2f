module

public import FourCycles.BelowInterior

@[expose] public section

/-!
# Exterior continuation and curvature throughout the two stages (§6.3)

The added divided force is nonnegative and nondecreasing
outward. The interior variation vanishes at the gluing point.
-/
namespace FourCycles.DoubleParams.Below
open Set Shooting
open scoped ContDiff
noncomputable section
variable {p : DoubleParams} {x y l k : ℝ}

namespace Transition
variable (t : Transition p)

@[simp] theorem ef_zero : t.ef 0 = (left p).b := by ext; simp [ef,Basin.addForce]

def raise (x : ℝ) := f p t.Y-f p (1-x)

theorem smooth_raise (w : Basin p) (hx : x ∈ Icc 0 w.A) : ContDiffAt ℝ ω t.raise x := by
  have hh : 1-x ∈ Ioo 0 p.K := ⟨sub_pos.mpr (hx.2.trans_lt w.narrow),(sub_le_self _ hx.1).trans_lt w.s.hp.1⟩
  exact contDiffAt_const.sub ((regular_f hh).comp x (contDiffAt_const.sub contDiffAt_id))

theorem positive_raise (w : Basin p) (hj : J p<0) (hc : 3/2<δ p)
    (hx : x ∈ Ioc 0 w.A) : 0<t.raise x := by
  obtain ⟨hv,hu⟩ := w.ep hx
  exact sub_pos.mpr (t.increase w.s hj hc ⟨w.g.lp.trans_le hv,hu⟩ ⟨t.Yp,le_rfl⟩)

theorem monotone_raise (w : Basin p) (hj : J p<0) (hc : 3/2<δ p) :
    MonotoneOn t.raise (Ioc 0 w.A) := by
  have hr (x : ℝ) (hx : x ∈ Ioc 0 w.A) : 1-x ∈ Ioc 0 1 :=
    ⟨w.g.lp.trans_le (w.ep hx).1,(w.ep hx).2.le⟩
  intro x hx y hy hxy
  exact sub_le_sub_left ((w.s.regular_rise hj hc).monotoneOn (hr y hy) (hr x hx) (sub_le_sub_left hxy _)) _

theorem boost_eq (l k : ℝ) :
    boost (left p).a (t.ef l) k = Basin.addForce p (fun x => l*t.raise x+k) := by
  ext x
  unfold boost ef raise Basin.addForce
  ring

theorem ib_eq (s : Range p) (l : ℝ) (hx : 0<x) (hk : x<p.K-1) :
    -t.ib l x=(t.incoming l).W ((right p).y x)*(right p).a x := by
  rw [show (right p).y x=1+x from BelowData.wing_y p x,ib,paste]
  rcases lt_trichotomy x (t.Y-1) with h|h|h
  · rw [ite_eq_left h]
    exact t.jf_eq s l ⟨hx,h.le⟩
  · subst x
    rw [ite_eq_right (lt_irrefl _),←t.jf_cut l]
    exact t.jf_eq s l ⟨hx,le_rfl⟩
  rw [ite_eq_right h.not_gt]
  have hi : (right p).y x ∈ Ioo 1 p.K := by
    rw [right,BelowData.wing_y]
    constructor <;> linarith only [hx,hk]
  have ht := divided (right p) s.hp rfl (zero_lt_one.trans hi.1) hi.1.ne' hi.2.ne
  simp only [incoming,ite_eq_right (show ¬1+x≤t.Y by linarith only [h])]
  exact (BelowData.wing_y p _ ▸ ht)

end Transition

namespace Basin
variable (w : Basin p) (hj : J p<0) (hc : 3/2<δ p) (t : Transition p)
include hj hc

theorem stage_strip : Shooting.Strip (left p).a t.ef 1 w.A := by
  apply w.varied (fun l x => l*t.raise x)
  · intro l _ x hx
    exact contDiffAt_fst.mul ((t.smooth_raise w hx).comp (l,x) (f := Prod.snd) contDiffAt_snd)
  · exact fun l hl x hx => mul_nonneg hl.1 (t.positive_raise w hj hc hx).le
  exact fun l hl x hx y hy hxy => mul_le_mul_of_nonneg_left (t.monotone_raise w hj hc hx hy hxy) hl.1

theorem end_strip (R : ℝ) : Shooting.Strip (left p).a (boost (left p).a (t.ef 1)) R w.A := by
  rw [funext (t.boost_eq 1)]
  simp only [one_mul]
  apply w.varied (fun l x => t.raise x+l)
  · intro l _ x hx
    exact ((t.smooth_raise w hx).comp (l,x) (f := Prod.snd) contDiffAt_snd).add contDiffAt_fst
  · exact fun l hl x hx => add_nonneg (t.positive_raise w hj hc hx).le hl.1
  exact fun l _ x hx y hy hxy => add_le_add_left (t.monotone_raise w hj hc hx hy hxy) _

def stage_landscape (hl : l ∈ Icc 0 1) : Landscape p w.A w.B (t.ef l) (t.ib l) {t.Y} where
  range := w.s
  width := w.width
  signs := (w.stage_strip hj hc t).signs _ hl
  first := w.first (fun x => l*t.raise x)
  restoring _ hx := t.ib_neg w hl.1 hx
  e := t.outgoing l 0
  i := t.incoming l
  ev := t.outgoing_valid w.s _ _
  iv := t.incoming_valid w.s _
  exterior _ hx := by rw [left_y]; exact t.ef_eq w l (Ioo_subset_Ioc_self hx)
  interior _ hx hk := t.ib_eq w.s l hx.1 hk
  test := w.s.negative_stage hj hc t hl

def end_landscape (hk : 0≤k) : Landscape p w.A w.B (boost (left p).a (t.ef 1) k) (t.ib 1) {t.Y} where
  range := w.s
  width := w.width
  signs := (w.end_strip hj hc t k).signs _ (right_mem_Icc.mpr hk)
  first := by rw [t.boost_eq]; exact w.first _
  restoring _ hx := t.ib_neg w zero_le_one hx
  e := t.outgoing 1 k
  i := t.incoming 1
  ev := t.outgoing_valid w.s _ _
  iv := t.incoming_valid w.s _
  exterior x hx := by
    rw [left_y,t.boost_eq,w.force_eq _ (Ioo_subset_Ioc_self hx)]
    unfold Transition.outgoing Transition.raise
    ring
  interior _ hx hk := t.ib_eq w.s 1 hx.1 hk
  test := w.s.negative_end hj hc t k

end Basin
end
end FourCycles.DoubleParams.Below
