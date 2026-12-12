module

public import FourCycles.JacobiUpperForce

@[expose] public section

/-!
# Upper discriminant before the linear cut

A capped trial suffices when the curvature rate is large.
For smaller rates the force weight is at most 2/5, allowing
the two boundary estimates regardless of the sign of the
reference coefficient.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector
open Set

namespace Data
variable (s : Data ℝ)

def cap := 6*s.h/s.y
def weak := (4*s.y*s.u+s.H)/(s.y*s.u)
def strong := ((5*s.y+s.D)*s.u*s.v+2*s.e*s.z*s.y)/(s.y*s.u*s.v)
def low (i : Region) := match i with
  | .capped => s.cap
  | .far => s.weak
  | _ => s.strong

end Data

namespace Test.Certificate
variable {s : Data ℝ}

theorem small_bonus (h : Test.Certificate .smallPlus s (trial .smallPlus s)) :
    (s.t+(trial .smallPlus s).β)*(s.stock+s.u^2) ≤ s.mark*s.b := by
  have he : 0 ≤ gain .smallPlus s (trial .smallPlus s) := h.signs.R
  have hp := h.S.h
  simp only [gain,trial,h.S.normed] at he
  simp only [Data.stock,Data.mark,Trial.β,trial,h.S.normed]
  field_simp
  linarith only [he]

theorem large_bonus (h : Test.Certificate .largePlus s (trial .largePlus s)) :
    (s.t+2*(trial .largePlus s).β)*(s.h-1) ≤ s.mark := by
  have he : 0 ≤ gain .largePlus s (trial .largePlus s) := h.signs.R
  have hp := h.S.h
  simp only [gain,trial,h.S.normed] at he
  simp only [Data.mark,Trial.β,trial]
  field_simp
  linarith only [he]

end Test.Certificate

namespace SectorPoint
variable {a : Angular} {z : ℝ} (w : SectorPoint a z)
include w

theorem cap_pos : 0 < (box a z).cap := div_pos (mul_pos (by norm_num) w.valid.h) w.valid.y

theorem strong_pos : 0 < (box a z).strong := by
  have hd : 0 < (box a z).D := w.De.symm ▸ div_pos (by unfold Angular.D; linarith only [w.H,w.side]) a.jPos
  have hu := w.valid.u
  have hy := w.valid.y
  have hv := w.v_positive
  have hz := w.zsize
  have he : 0 < (box a z).e := w.erange.1
  unfold Data.strong
  positivity

theorem weak_pos (hu : 5/4 ≤ (box a z).u) : 0 < (box a z).weak := by
  have hd : 0 < (box a z).D := w.De.symm ▸ div_pos (by unfold Angular.D; linarith only [w.H,w.side]) a.jPos
  apply div_pos _ (mul_pos w.valid.y w.valid.u)
  let s := box a z
  change 0 < 4*s.y*s.u+((4*s.y+s.D)*s.u-s.y*s.z)
  rw [show s.z=1+s.u from z_eq]
  have hh : 0 < 7*s.u-1 := by change 5/4 ≤ s.u at hu; linarith only [hu]
  linarith only [mul_pos hd w.valid.u,mul_pos w.valid.y hh]

theorem trial_eq (i : Region) : (trial i (box a z)).g (box a z)=(box a z).low i := by
  have hu := w.valid.u
  have hy := w.valid.y
  cases i <;> simp only [trial,Trial.g,w.normed,mul_one,Data.low,Data.cap,Data.weak,Data.strong]
  field_simp

theorem trial_bounds (i : Region) :
    3 ≤ (trial i (box a z)).B ∧ 0 < (trial i (box a z)).T ∧ 0 < (trial i (box a z)).C := by
  have hv := w.v_positive
  cases i <;> simp only [trial,w.normed,mul_one] <;> constructor
  all_goals first | exact le_rfl | linarith only [hv] | constructor <;> positivity

theorem certificate {i : Region} (hr : i.pair (b a) (e a) (u a z)) (hl : 0 < (box a z).low i) :
    Test.Certificate i (box a z) (trial i (box a z)) := by
  obtain ⟨hb,ht,hc⟩ := w.trial_bounds i
  have hh := (w.trial_eq i).symm ▸ hl
  have hg := (div_pos_iff_of_pos_right (mul_pos (mul_pos w.valid.y w.valid.u) ht)).mp hh
  exact ⟨w.valid,⟨by linarith only [hb],hg,ht,hc⟩,i.signs w.erange.1 hr⟩

theorem weight {i : Region} (h : Test.Certificate i (box a z) (trial i (box a z)))
    (hl : (box a z).low i ≤ (box a z).cap) :
    (box a z).weight (trial i (box a z)).α ((trial i (box a z)).g (box a z)) ≤ 2/5 := by
  have ha : (trial i (box a z)).α ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (w.trial_bounds i).1
  have hg := (w.trial_eq i).trans_le hl
  have hh := mul_le_mul ha hg h.g.le (by norm_num)
  have hy := w.valid.y
  have ht := w.valid.h
  unfold Data.cap at hh
  unfold Data.weight
  field_simp at hh ⊢
  linarith only [hh]

theorem bonus {i : Region} (h : Test.Certificate i (box a z) (trial i (box a z)))
    (hr : i.pair (b a) (e a) (u a z)) (hl : (box a z).low i ≤ (box a z).cap) :
    let t := trial i (box a z)
    t.base (box a z) < (box a z).p^2*(a.lam z-6/25+t.α*t.g (box a z)*a.force z/5) := by
  apply w.gain h.α.1 h.g
  have hw := w.weight h hl
  have hc := h.coefficient.le
  by_cases h₁ : i=.largePlus
  · subst i
    have hb : 1/2 ≤ b a := hr.1.1
    have he : e a < (1-b a)/4 := hr.2.1.2
    have hu : u a z < (16*e a+4)/15 := hr.2.2.2
    exact w.large_gain hb (show u a z ≤ 2/5 by linarith only [hb,he,hu]) h.large_bonus hc hw
  apply w.ordinary_gain _ hc (hw.trans (by norm_num))
  by_cases h₂ : i=.smallPlus
  · subst i
    exact w.small_gain h.small_bonus
  have he : (trial i (box a z)).β=0 := by cases i <;> simp_all only [trial,Trial.β,zero_div,not_true_eq_false]
  rw [he]
  exact w.shifted.le

theorem choose (h : cut a z < 0) :
    ∃ i : Region, i.pair (b a) (e a) (u a z) ∧
      0 < (box a z).low i ∧ (box a z).low i ≤ a.f z ∧ (box a z).low i ≤ (box a z).cap := by
  have hb := w.brange
  have he := w.erange
  have hv : 0 < 3*u a z-2*e a := w.v_positive
  have hh : u a z < Region.high (e a) := sub_neg.mp h
  have hl : 2*e a/3 ≤ u a z := by linarith only [hv]
  rcases le_or_gt (box a z).cap (a.f z) with ht|ht
  · exact ⟨.capped,⟨⟨hb.1.le,hb.2⟩,⟨he.1.le,he.2⟩,hl,hh⟩,w.cap_pos,ht,le_rfl⟩
  rcases le_or_gt (5/4) (u a z) with hu|hu
  · have hq : u a z < (16*e a+4)/15 := hh
    have hr : Region.far.pair (b a) (e a) (u a z) :=
      ⟨⟨by change 2/3 ≤ b a; linarith only [hu,hq,he.2],hb.2⟩,
       ⟨by change 11/12 ≤ e a; linarith only [hu,hq],by change e a < 7/6; linarith only [he.2,hb.2]⟩,hu,hh⟩
    exact ⟨.far,hr,w.weak_pos hu,w.weakerF.le,(w.weakerF.trans ht).le⟩
  have hg : (box a z).strong ≤ a.f z := w.strongerF hu.le
  have hc := hg.trans ht.le
  rcases lt_or_ge (b a) (1/2) with h₁|h₁
  · rcases lt_or_ge (e a) (1/3-b a/2) with h₂|h₂
    · exact ⟨.smallPlus,⟨⟨hb.1.le,h₁⟩,⟨he.1.le,h₂⟩,hl,hh⟩,w.strong_pos,hg,hc⟩
    · exact ⟨.small,⟨⟨hb.1.le,h₁⟩,⟨h₂,he.2⟩,hl,hh⟩,w.strong_pos,hg,hc⟩
  · rcases lt_or_ge (e a) ((1-b a)/4) with h₂|h₂
    · exact ⟨.largePlus,⟨⟨h₁,hb.2⟩,⟨he.1.le,h₂⟩,hl,hh⟩,w.strong_pos,hg,hc⟩
    · exact ⟨.large,⟨⟨h₁,hb.2⟩,⟨h₂,he.2⟩,hl,hh⟩,w.strong_pos,hg,hc⟩

theorem discriminant {p : DoubleParams} (x : Bottom a p) (hx : x.z < z)
    (h : cut a z < 0) : a.Discriminant z := by
  obtain ⟨i,hi,hp,hf,hc⟩ := w.choose h
  let t := w.certificate hi hp
  have hv := t.discriminant ((w.trial_eq i).trans_le hf) (w.shape (x.c'pos hx))
    (w.bonus t hi hc) (w.reserve x hx.le)
  exact ⟨_,t.α.2,hv⟩

end SectorPoint
end FourCycles.Jacobi.Sector
