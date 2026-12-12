module

public import FourCycles.ShotSign

@[expose] public section

/-! # Joining the two physical legs at a turn -/
namespace FourCycles.Slide
open Set
noncomputable section

variable {c : Perko.Chart} {s : Response.Side c} {a : ℝ}

structure Passage (s : Response.Side c) (a : ℝ) where
  launch : sideShot s (-s.e) a
  ret : sideShot s s.e a

namespace Passage

variable (p : Passage s a)

def Z (t : ℝ) := if t < 0 then p.launch.z (-t) else p.ret.z t
def z (t : ℝ) := p.Z (s.e*t-p.launch.d)
def duration := s.e*(p.launch.d+p.ret.d)
def when (t : ℝ) := s.e*(p.launch.d+t)

theorem rev_unit (s : Response.Side c) : (-s.e)^2=1 := by rw [neg_sq,s.unit]

theorem left : EqOn p.Z (fun t => p.launch.z (-t)) (Iic 0) := by
  intro t ht
  change t ≤ 0 at ht
  rcases ht.lt_or_eq with h | rfl
  · exact ite_eq_left h
  simp only [Z,lt_self_iff_false,if_false,neg_zero,p.ret.start,p.launch.start]

theorem right : EqOn p.Z p.ret.z (Ici 0) := fun _ h => ite_eq_right (not_lt.mpr h)

theorem joined : (oriented c.field s.e).ArcODE p.Z (-p.launch.d) p.ret.d := by
  intro t ht
  have hl (hh : t ≤ 0) : HasDerivWithinAt p.Z ((oriented c.field s.e).eval (p.Z t)) (Iic 0) t := by
    have hv := p.launch.ode (-t) ⟨neg_nonneg.mpr hh,by linarith [ht.1]⟩
    have hi := (hv.scomp t (hasDerivAt_neg t))
    have hd : HasDerivAt (fun u => p.launch.z (-u)) ((oriented c.field s.e).eval (p.Z t)) t := by
      apply hi.congr_deriv
      rw [orient_eval (rev_unit s),orient_eval s.unit,p.left hh,smul_smul,neg_one_mul,neg_neg]
    exact hd.hasDerivWithinAt.congr p.left (p.left hh)
  have hr (hh : 0 ≤ t) : HasDerivWithinAt p.Z ((oriented c.field s.e).eval (p.Z t)) (Ici 0) t := by
    rw [p.right hh]
    exact (p.ret.ode t ⟨hh,ht.2⟩).hasDerivWithinAt.congr p.right (p.right hh)
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl le_rfl).union (hr le_rfl)).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

theorem when_eq (t : ℝ) : s.e*p.when t-p.launch.d=t := by
  unfold when
  linear_combination (p.launch.d+t)*s.unit

theorem z_eq (t : ℝ) : p.z (p.when t) = p.Z t := by rw [z,p.when_eq]
theorem start : p.z 0 = p.launch.z p.launch.d := by
  simp only [z,mul_zero,zero_sub,p.left (neg_nonpos.mpr p.launch.pos.le),neg_neg]

theorem finish : p.z p.duration = p.ret.z p.ret.d := by
  change p.z (p.when p.ret.d)=_
  rw [p.z_eq,p.right p.ret.pos.le]

theorem time_span {t : ℝ} :
    t ∈ uIcc 0 p.duration ↔ s.e*t-p.launch.d ∈ Icc (-p.launch.d) p.ret.d := by
  have h := add_pos p.launch.pos p.ret.pos
  rcases pm s.unit with h₁ | h₁
  · simp only [duration,h₁,one_mul,uIcc_of_le h.le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · simp only [duration,h₁,neg_one_mul,uIcc_of_ge (neg_nonpos.mpr h.le),mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem ode {t : ℝ} (ht : t ∈ uIcc 0 p.duration) : HasDerivAt p.z (c.field.eval (p.z t)) t := by
  have he := p.joined _ (p.time_span.mp ht)
  have hd := ((hasDerivAt_id' t).const_mul s.e).sub_const p.launch.d
  apply (he.scomp t hd).congr_deriv
  rw [orient_eval s.unit,mul_one,smul_smul,← pow_two,s.unit,one_smul]
  rfl

end Passage
end
end FourCycles.Slide
