module

public import FourCycles.ShotBundle
public import FourCycles.SlideTurn

@[expose] public section

/-! # Physical inputs to the comparison of equal-duration graphs -/
namespace FourCycles.Slide
open Set Response.Order Cubic.Ordinary
noncomputable section

variable {c : Perko.Chart} {s : Response.Side c} {a r : ℝ}

structure Active (s : Response.Side c) (a : ℝ) : Prop extends Returning s a where
  unit : s.k=1
  shots : Nonempty (Passage s a)
  damping : ∀ x ∈ Ioc 0 a, 0 < s.a x

theorem Returning.rows (h : Returning s a) (x : ℝ) (hx : x ∈ Icc 0 a) : 0 < s.y x := by
  have he := h.high
  unfold Response.Side.y at he ⊢
  rcases pm s.unit with h₀ | h₀ <;> rw [h₀] at he ⊢ <;> linarith [h.positive,hx.1,hx.2]

theorem Returning.passage (h : Returning s a)
    (hh : ∀ x ∈ Icc 0 a, s.e*c.R (s.y x)<0) : Nonempty (Passage s a) := by
  have hv := sideShot.direction (s := s) h.pos
  have he (x : ℝ) (hx : x ∈ uIcc (s.y a) s.m) : 0 < x ∧ 0 < -s.e*c.R x := by
    have hc : Continuous s.y := by unfold Response.Side.y; fun_prop
    have hi : x ∈ uIcc (s.y 0) (s.y a) := by
      simpa only [Response.Side.y,mul_zero,add_zero,uIcc_comm] using hx
    obtain ⟨u,hu,rfl⟩ := intermediate_value_uIcc hc.continuousOn hi
    rw [uIcc_of_le h.pos.le] at hu
    exact ⟨h.rows _ hu,by linarith only [hh _ hu]⟩
  exact ⟨⟨(oriented_shot (Passage.rev_unit s) hv he).some,(oriented_shot s.unit hv he).some⟩⟩

namespace Active
variable (h : Active s a)
include h

theorem regular : (graph s).Regular a := h.shots.some.graph_regular h.toReturning

def index := h.regular.exists_local.some
def datum : s.Data h.index.M h.index.τ ((graph s).E a) a :=
  h.shots.some.data h.toReturning h.index h.unit h.toReturning.rows h.damping

theorem pos_time : 0 < (graph s).duration a := by
  rw [←h.index.τ_eq]
  exact h.datum.arc.duration_pos

def sample (f : h.datum.v.Folding) (hr : r=(graph s).duration a) : Sample (graph s) a r where
  regular := h.regular
  i := h.index
  arc := h.datum.arc
  wave := Profile.data h.datum f (hr.trans h.index.τ_eq.symm)
  τ := rfl
  actual := of_data h.datum f (hr.trans h.index.τ_eq.symm)

theorem wave (f : h.datum.v.Folding) (hr : r=(graph s).duration a) :
    (h.sample f hr).wave.toWave=h.datum.wave f (hr.trans h.index.τ_eq.symm) := rfl

end Active
end
end FourCycles.Slide
