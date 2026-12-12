module

public import FourCycles.MidTail

@[expose] public section

/-!
# The exterior curvature inequality (§8.2)

The part of the height multiplier with its pole at i is absorbed
by the strict concavity of the slope. Near the other endpoint the
fast fall estimate controls the remaining term.
-/
open Set
noncomputable section
namespace FourCycles.Saddle.Middle.Model
variable (v : Model) {x r : ℝ}

theorem Ptail (hl : v.lip ≤ x) : v.P₂ x < v.P₁ x/(x-v.i) := by
  obtain ⟨hb,hc⟩ := max_le_iff.mp hl
  have hi := v.ib.trans_le hb
  have hd := sub_pos.mpr hi
  have hh : 0 < 2*v.m-5*v.i := sub_pos.mpr v.star
  have hu : v.prod*(x-v.i)^2 < 3*(x-v.i)^4+3*v.prod*v.i^2 := by
    rcases le_or_gt (x-v.i) v.i with he|he
    · have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le he 2) v.pp.le
      linarith only [hz,pow_pos hd 4,mul_nonneg v.pp.le (sq_nonneg v.i)]
    have he' : v.c-v.i ≤ 2*(x-v.i) := by linarith only [he,hc]
    have hk : v.prod ≤ (x-v.i)*(2*(x-v.i)) := mul_le_mul (sub_le_sub_right hb _) he'
      (sub_pos.mpr (v.ib.trans v.bc)).le hd.le
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (x-v.i)),pow_pos hd 4,
      mul_nonneg v.pp.le (sq_nonneg v.i)]
  have he : (v.P₁ x/(x-v.i)-v.P₂ x)*(x-v.i)^3 =
      3*(x-v.i)^4+3*v.prod*v.i^2-v.prod*(x-v.i)^2+v.i*(2*v.m-5*v.i)*(x-v.i)^2 := by
    unfold P₁ P₂
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (pow_pos hd 3).le
  rw [he]
  exact add_pos (sub_pos.mpr hu) (mul_pos (mul_pos v.ip hh) (sq_pos_of_pos hd))

theorem offset (hl : v.lip ≤ x) (ho : x < 1) : v.F₂ x < v.F₁ x/(x-v.i) := by
  have hd := v.ib.trans_le (le_trans (le_max_left _ _) hl)
  have ht := v.Tsign hd ho
  have he := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg v.pos ht.2.1) (sub_pos.mpr hd)
  rw [F₁,F₂,sub_div]
  linarith only [v.Ptail hl,he,mul_pos v.pos ht.2.2]

theorem test (hl : v.lip ≤ x) (ho : x < 1) (hs : v.F₁ x < 0)
    (hr : r ≤ v.radius/9) (hf : 0 < r+v.F x) :
    3*(r+v.F x)*bend (v.L x) v.F x < 5*(deriv v.F x)^2 := by
  have hi := v.ib.trans_le (le_trans (le_max_left _ _) hl)
  have hx := v.ip.trans hi
  have hu := sub_pos.mpr ho
  have ha : bend (v.L x) v.F x < (4-v.m/(1-x))/x*v.F₁ x := by
    rw [bend,v.d2 hi,(v.D₁ hi).deriv,L]
    have h := v.offset hl ho
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  rw [(v.D₁ hi).deriv]
  apply lt_trans (mul_lt_mul_of_pos_left ha (by positivity))
  rcases le_or_gt x (3/4) with hq|hq
  · have h : v.m/(1-x)<4 := (div_lt_iff₀ hu).mpr (by unfold m;linarith only [hq,v.small])
    exact (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr h) hx) hs)).trans_le (by positivity)
  have hd : 0 < 4*x-3 := by linarith only [hq]
  have h₁ : r+v.F x < x^2*(1-x) := by linarith only [hr,v.shallow hq ho]
  have h₂ : -(4-v.m/(1-x))/x < (4*x-3)/(x*(1-x)) := by
    unfold m
    field_simp
    linarith only [v.small]
  have hg := mul_lt_mul_of_pos_right h₂ hf
  have hj := mul_lt_mul_of_pos_left h₁ (div_pos hd (mul_pos hx hu))
  rw [show (4*x-3)/(x*(1-x))*(x^2*(1-x))=(4*x-3)*x by field_simp] at hj
  have hk : 3*(4*x-3)*x < -5*v.F₁ x := by
    linarith only [v.fast hq ho,mul_pos hx (show 0 < 3*x-1 by linarith only [hq])]
  have he : 3*(-(4-v.m/(1-x))/x)*(r+v.F x)< -5*v.F₁ x := by linarith only [hg,hj,hk]
  have he' := mul_lt_mul_of_pos_right he (neg_pos.mpr hs)
  simp only [div_eq_mul_inv] at he' ⊢
  linarith only [he']

/-- The exterior profile is negative up to b, rises from b
to a unique crest and falls strictly thereafter. -/
structure Crest (v : Model) where
  point : ℝ
  late : v.lip < point
  one : point < 1
  zero : v.F₁ point=0

theorem crest : Nonempty v.Crest := by
  have hb : v.b ≤ v.lip := le_max_left _ _
  have hi := v.ib.trans_le hb
  have ht : v.lip < 7/8 := max_lt (by linarith only [v.bc,v.small]) (by linarith only [v.c1])
  have hs : v.F₁ (7/8) < 0 := (v.fast (by norm_num) (by norm_num)).trans (by norm_num)
  obtain ⟨a,⟨ha,hb⟩,he⟩ := intermediate_value_Ioo' ht.le
    (fun _ hx => (v.D₂ (hi.trans_le hx.1)).continuousAt.continuousWithinAt) ⟨hs,v.starts hb le_rfl⟩
  exact ⟨⟨a,ha,hb.trans (by norm_num),he⟩⟩

theorem down : StrictAntiOn v.F₁ (Ico v.lip 1) := by
  have hi : v.i < v.lip := v.ib.trans_le (le_max_left _ _)
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun _ hx =>
    (v.D₂ (hi.trans_le hx.1)).continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨hl,hu⟩ := interior_subset hx
  rw [(v.D₂ (hi.trans_le hl)).deriv]
  exact v.tail hl hu

namespace Crest
variable {v} (u : v.Crest)
theorem high : v.b < u.point := (le_max_left _ _).trans_lt u.late

theorem rise (hb : v.b ≤ x) (hx : x < u.point) : 0 < v.F₁ x := by
  rcases le_or_gt x v.lip with hl|hl
  · exact v.starts hb hl
  exact u.zero ▸ v.down ⟨hl.le,hx.trans u.one⟩ ⟨u.late.le,u.one⟩ hx

theorem fall (hx : u.point < x) (ho : x < 1) : v.F₁ x < 0 :=
  u.zero ▸ v.down ⟨u.late.le,u.one⟩ ⟨(u.late.trans hx).le,ho⟩ hx

end Crest
end FourCycles.Saddle.Middle.Model
