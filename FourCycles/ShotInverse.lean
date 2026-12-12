module

public import FourCycles.ShotSign
public import FourCycles.DoubleGraph

@[expose] public section

/-! # Time of each crossing on a leg, parametrized by section distance -/
namespace FourCycles.Slide.sideShot
open Set
noncomputable section
variable {c : Perko.Chart} {s : Response.Side c} {k a : ℝ} (q : sideShot s k a)

def rowAt (t : ℝ) := s.x (q.z t)

theorem row_zero : rowAt q 0=a := by
  unfold rowAt
  rw [q.start]
  exact s.xy rfl

theorem row_end : rowAt q q.d=0 := by simp [rowAt,Response.Side.x,q.endrow]

theorem dec (ha : 0 < a) : StrictAntiOn (rowAt q) (Icc 0 q.d) := by
  have hm := Shot.travel q (direction (s := s) ha)
  intro x hx y hy hxy
  have he := hm hx hy hxy
  change -s.e*(q.z x).2 < -s.e*(q.z y).2 at he
  unfold rowAt Response.Side.x
  linarith

def inverse (ha : 0 < a) : DoubleParams.Pullback (rowAt q) 0 q.d 0 a :=
  (DoubleParams.Pullback.of_anti q.pos.le
    (fun _ ht => ((s.smooth_x _).continuousAt.comp (q.ode _ ht).continuousAt).continuousWithinAt)
    (dec q ha) (row_zero q) (row_end q)).some

def visit (ha : 0 < a) (x : ℝ) := (inverse q ha).x (max 0 (min a x))

variable (ha : 0 < a) {x : ℝ}

theorem visit_c : Continuous (visit q ha) :=
  (inverse q ha).cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _,max_le ha.le (min_le_left _ _)⟩)

theorem visit_eq (hx : x ∈ Icc 0 a) : visit q ha x=(inverse q ha).x x := by
  rw [visit,min_eq_right hx.2,max_eq_right hx.1]

theorem visit_zero : visit q ha 0=q.d := by
  have h := (inverse q ha).left q.d ⟨q.pos.le,le_rfl⟩
  rw [row_end] at h
  exact (visit_eq q ha ⟨le_rfl,ha.le⟩).trans h

theorem visit_top : visit q ha a=0 := by
  have h := (inverse q ha).left 0 ⟨le_rfl,q.pos.le⟩
  rw [row_zero] at h
  exact (visit_eq q ha ⟨ha.le,le_rfl⟩).trans h

theorem visit_range (hx : x ∈ Icc 0 a) : visit q ha x ∈ Icc 0 q.d := by
  rw [visit_eq q ha hx]
  exact (inverse q ha).closed hx

theorem visit_row (hx : x ∈ Icc 0 a) : (q.z (visit q ha x)).2 = s.y x := by
  rw [visit_eq q ha hx]
  have he := (inverse q ha).right x hx
  exact (s.yx _).symm.trans (congrArg s.y he)

theorem visit_pos (hx : x ∈ Ico 0 a) : visit q ha x ∈ Ioc 0 q.d := by
  rcases hx.1.eq_or_lt with rfl | h
  · rw [visit_zero]; exact ⟨q.pos,le_rfl⟩
  rw [visit_eq q ha ⟨h.le,hx.2.le⟩]
  exact Ioo_subset_Ioc_self ((inverse q ha).interior ⟨h,hx.2⟩)

end
end FourCycles.Slide.sideShot
