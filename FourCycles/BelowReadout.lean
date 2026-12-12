module

public import FourCycles.BelowAxis
public import FourCycles.SwingVariation

@[expose] public section

/-! # Section labels on the two projections (§6.3) -/
namespace FourCycles.DoubleParams.Below
open Set Filter Shooting
open scoped Topology
noncomputable section
variable {p : DoubleParams} {t : Transition p} {x l E h W Z : ℝ}

structure Readout (t : Transition p) (l E h : ℝ) where
  w : Basin p
  hj : J p<0
  hc : 3/2<δ p
  hl : l≤1
  d : Shooting.Data (left p).a (t.ef l) E h
  hh : h≤w.A

namespace Readout

variable (q : Readout t l E h)

abbrev e := Axis.exterior q.w.s.hp q.d.v.pos (q.d.height.le.trans q.hh |>.trans_lt q.w.narrow)
abbrev i := Axis.inner q.w.s.hp t

def G (x : ℝ) := (t.outgoing l 0).W (1-x)
def H (x : ℝ) := (t.incoming l).W (1+x)

theorem force (hx : x ∈ Ioo 0 q.d.v.h) : -q.d.v.b x=G (t := t) (l := l) x*(left p).a x := by
  rw [q.d.force]
  exact t.ef_eq q.w l ⟨hx.1,hx.2.le.trans (q.d.height.le.trans q.hh)⟩

def outN : Balance 1 (G (t := t) (l := l) ∘ q.e.inv.x) (eHeight p q.d.v.h) :=
  q.e.roll q.d.v.energies.2 q.d.v.continuous_R (fun _ hx => (q.d.v.labels hx).2)
    (fun _ hx => ⟨(q.d.v.right (Ioo_subset_Ico_self hx)).1,rfl,(q.d.v.right (Ioo_subset_Ico_self hx)).2.symm⟩)
    (fun x => by rw [q.d.drag,one_mul]) (fun _ hx => q.force hx)

def outP : Balance (-1) (G (t := t) (l := l) ∘ q.e.inv.x) (eHeight p q.d.v.h) :=
  q.e.roll q.d.v.energies.1 q.d.v.continuous_U (fun _ hx => (q.d.v.labels hx).1)
    (fun _ hx => ⟨(q.d.v.left (Ioo_subset_Ico_self hx)).1,rfl,(q.d.v.left (Ioo_subset_Ico_self hx)).2.symm⟩)
    (fun x => by rw [q.d.drag,neg_one_mul]; rfl) (fun _ hx => q.force hx)

variable {j : Front (right p).a (t.jf l) (t.Y-1) W}
  {n : Front (-(right p).a) (t.jf l) (t.Y-1) Z}

def inN (v : Front.Data (g := t.jf) j) : Balance 1 (H (t := t) (l := l) ∘ q.i.inv.x) (iHeight p (t.Y-1)) :=
  q.i.roll j.c (fun _ hx => (v.law _ hx).label.continuousAt.continuousWithinAt) v.pos
    (fun _ hx => ⟨v.law _ (Ioo_subset_Icc_self hx),(v.ref _ (Ioo_subset_Icc_self hx)).symm,rfl⟩)
    (fun x => by rw [one_mul]) (fun _ hx => t.jf_eq q.w.s l (Ioo_subset_Ioc_self hx))

def inP (v : Front.Data (g := t.jf) n) : Balance (-1) (H (t := t) (l := l) ∘ q.i.inv.x) (iHeight p (t.Y-1)) :=
  q.i.roll n.c (fun _ hx => (v.law _ hx).label.continuousAt.continuousWithinAt) v.pos
    (fun _ hx => ⟨v.law _ (Ioo_subset_Icc_self hx),(v.ref _ (Ioo_subset_Icc_self hx)).symm,rfl⟩)
    (fun x => by rw [neg_one_mul]; rfl) (fun _ hx => t.jf_eq q.w.s l (Ioo_subset_Ioc_self hx))

theorem rows (hx : x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1)))) :
    1-q.e.inv.x x ∈ Ioo (floor p) 1 ∧ 1+q.i.inv.x x ∈ Ioo 1 t.Y := by
  have he := q.e.inv.interior (Ioo_subset_Ioo_right (min_le_left _ _) hx)
  have hi := q.i.inv.interior (Ioo_subset_Ioo_right (min_le_right _ _) hx)
  have hw := q.w.ep ⟨he.1,he.2.le.trans (q.d.height.le.trans q.hh)⟩
  exact ⟨⟨q.w.low.trans_le hw.1,hw.2⟩,by constructor <;> linarith only [hi.1,hi.2]⟩

theorem less : ∀ x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1))),
    (G (t := t) (l := l) ∘ q.e.inv.x) x < (H (t := t) (l := l) ∘ q.i.inv.x) x := by
  intro x hx
  obtain ⟨he,hi⟩ := q.rows hx
  apply t.equal_height q.w.s q.hj q.hc q.hl he (Ioo_subset_Ioc_self hi)
  exact (q.e.inv.right x ⟨hx.1.le,hx.2.le.trans (min_le_left _ _)⟩).trans
    (q.i.inv.right x ⟨hx.1.le,hx.2.le.trans (min_le_right _ _)⟩).symm

theorem U_start : q.d.v.U 0 = 1 := by
  have hd := q.d.v.left (left_mem_Ico.mpr q.d.v.pos)
  rw [←hd.2]
  exact (Response.derivative_D hd.1.smooth).unique ((hasDerivAt_id E).congr_of_eventuallyEq q.d.v.initial)

theorem agree (v : Front.Data (g := t.jf) j) (he : output (left p).a (t.ef l) E=j.u 0) :
    q.outN.u 0 = (q.inN v).u 0 := by
  change q.d.v.g (E,q.e.inv.x 0) = j.u (q.i.inv.x 0)
  rw [q.e.first,q.i.first]
  exact q.d.v.final.eq_of_nhds.trans he

theorem crosses (v : Front.Data (g := t.jf) j) (he : output (left p).a (t.ef l) E=j.u 0) :
    iHeight p (t.Y-1) < eHeight p q.d.v.h := by
  apply q.outN.past (q.inN v) (.inl rfl) (q.agree v he) q.less q.e.high
  · change q.d.v.g (E,q.e.inv.x (eHeight p q.d.v.h))=0
    rw [q.e.last,q.d.v.energy_g (right_mem_Icc.mpr q.d.v.pos.le),←q.d.v.turn,Response.energy,q.d.v.rest]
    norm_num
  exact fun _ hx => (j.pos _ (q.i.inv.closed hx)).le

theorem minimum (v : Front.Data (g := t.jf) j) (he : output (left p).a (t.ef l) E=j.u 0)
    (hx : x ∈ Ioo 0 (iHeight p (t.Y-1))) :
    x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1))) :=
  ⟨hx.1,lt_min (hx.2.trans (q.crosses v he)) hx.2⟩

theorem weightN (v : Front.Data (g := t.jf) j) (he : output (left p).a (t.ef l) E=j.u 0)
    (hx : x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1)))) :
    v.label 0/v.label (q.i.inv.x x) < q.d.v.R 0/q.d.v.R (q.e.inv.x x) := by
  have hh := q.outN.weights (q.inN v) (.inl rfl) (q.agree v he) q.less (Ioo_subset_Ioc_self hx)
  change 1*(v.label (q.i.inv.x 0)/v.label (q.i.inv.x x)) <
    1*(q.d.v.R (q.e.inv.x 0)/q.d.v.R (q.e.inv.x x)) at hh
  simpa only [q.i.first,q.e.first,one_mul] using hh

theorem weightP (v : Front.Data (g := t.jf) n) (he : E=n.u 0)
    (hx : x ∈ Ioo 0 (min (eHeight p q.d.v.h) (iHeight p (t.Y-1)))) :
    1/q.d.v.U (q.e.inv.x x) < v.label 0/v.label (q.i.inv.x x) := by
  have hv : q.outP.u 0=(q.inP v).u 0 := by
    change q.d.v.f (E,q.e.inv.x 0) = n.u (q.i.inv.x 0)
    rw [q.e.first,q.i.first]
    exact q.d.v.initial.eq_of_nhds.trans he
  have hh := q.outP.weights (q.inP v) (.inr rfl) hv q.less (Ioo_subset_Ioc_self hx)
  change (-1)*(v.label (q.i.inv.x 0)/v.label (q.i.inv.x x)) <
    (-1)*(q.d.v.U (q.e.inv.x 0)/q.d.v.U (q.e.inv.x x)) at hh
  simpa only [q.i.first,q.e.first,q.U_start,neg_one_mul,neg_lt_neg_iff] using hh

end Readout
end
end FourCycles.DoubleParams.Below
