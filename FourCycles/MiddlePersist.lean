module

public import FourCycles.MiddleVary
public import FourCycles.ShotMatches

@[expose] public section

/-! # Continuation of four physical matches to an affine gap (§8.3) -/

namespace FourCycles.Slide.Active
open Set
noncomputable section
variable {c : Perko.Chart} {s : Response.Side c} {x : ℝ} (u : Active s x)

include u in
theorem kinetic : ∃ z : Shooting.Swing s.a s.b ((graph s).E x) ((graph s).N x), z.h=x := by
  let d := u.datum
  have ht : d.v.b d.v.h < 0 := by
    rw [d.force,d.height,Response.Side.b,mul_right_comm]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos u.restoring (sq_pos_of_ne_zero (s.weight_ne _))) u.high
  have h : ∃ z : Shooting.Swing d.v.a d.v.b ((graph s).E x) (u.index.M ((graph s).E x)), z.h=x :=
    ⟨Shooting.fromTraversal d.v ht,d.height⟩
  rwa [d.drag,d.force,u.index.M_eq] at h

include u in
theorem drops : 0<(graph s).N x ∧ (graph s).N x < (graph s).E x := by
  obtain ⟨v,hv⟩ := u.kinetic
  have hd := v.loss_anti (fun y hy => u.damping y ⟨hy.1,hy.2.le.trans_eq hv⟩)
    (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rw [v.loss_start,v.loss_end] at hd
  exact ⟨u.energies.2,sub_pos.mp hd⟩

end
end FourCycles.Slide.Active

namespace FourCycles.Shooting.Wing
open Set Filter Slide
open scoped Topology ContDiff
noncomputable section

variable (w : Wing) {c : Perko.Chart} {s e : Response.Side c} {y H x t : ℝ}

theorem physical (he : w.a=e.a) (hf : w.b=e.b) (h : Active e y) (hy : y < w.L) :
    w.meets 1 ((graph e).E y) ((graph e).N y) 0 := by
  unfold meets
  rw [w.original,he,hf]
  obtain ⟨v,hv⟩ := h.kinetic
  exact ⟨v,hv.trans_lt hy⟩

def started (u : Matches s e y H) : Prop :=
  ∀ x ∈ ({u.L,u.b,u.d,u.R} : Set ℝ), w.meets 1 ((graph s).E x) ((graph s).N x) 0

theorem throughout (u : Matches s e y H) (hr : w.increasing) (hs : w.started u)
    (ht : t ∈ Icc 0 1) (hx : x ∈ Icc u.L u.R) : w.paired (graph s) t x := by
  have hh := (u.active u.L ⟨le_rfl,u.lt.le⟩).drops
  exact w.obtain_pair _ hr ⟨((1,(graph s).E u.L),(graph s).N u.L),
    ⟨⟨zero_le_one,le_rfl⟩,hh⟩,0,hs _ (by simp)⟩ ht (u.active x hx).drops

def bends (u : Matches s e y H) : Prop :=
  ∀ t ∈ Icc 0 1, ∀ x, ∀ hx : x ∈ Icc u.L u.R,
    let E := (graph s).E x
    let f := w.fixed (graph s) t x - (u.active x hx).index.M
    f E=0 → deriv f E=0 → iteratedDeriv 2 f E=0 → 0 < iteratedDeriv 3 f E

theorem persists (u : Matches s e y H) (hr : w.increasing) (ho : w.ordered)
    (hs : w.started u) (hb : w.bends u) : pattern (w.gap (graph s) 1) u.L u.R := by
  let q := graph s
  have hv (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℝ) (hx : x ∈ Icc u.L u.R) :=
    w.throughout u hr hs ht hx
  exact Flight.Implicit.four u.first u.middle u.last
    (fun t ht x hx => w.trial q (hv t ht x hx) hr (u.active x hx).regular)
    (fun t ht x hx => w.bend q (hv t ht x hx) (u.active x hx).regular
      (u.active x hx).index (hb t ht x hx))
    (fun t ht x hx _ => w.opens q hr ho ht (hv t (Ico_subset_Icc_self ht) x hx) (u.active x hx).regular)
    (fun x hx => w.initial q (hs x hx))

theorem starts {p : Params} {m : Plane} (hp : p.saddleRange) (hm : 0 < m.2)
    (h : 4 ≤ (p.field.hyperbolicNest m).encard)
    (he : w.a=(Saddle.Measure.lower p).a) (hf : w.b=(Saddle.Measure.lower p).b) (hl : w.L=p.A) :
    ∃ u : Matches (Saddle.Measure.upper p) (Saddle.Measure.lower p) (m.2-p.A) p.A,
      w.started u := by
  obtain ⟨u,hu⟩ := Saddle.source_matches hp hm h
  refine ⟨u,?_⟩
  intro x hx
  obtain ⟨_,_,v,rfl⟩ := hu x hx
  rw [v.launch,v.terminal]
  apply w.physical he hf v.low
  have ht := v.low.high
  change 0 < p.A+(-1)*v.lower at ht
  rw [hl]
  linarith

end
end FourCycles.Shooting.Wing
