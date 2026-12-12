module

public import FourCycles.JacobiReverse

@[expose] public section

/-!
# Additional stationary points of the interior slope (Lemma 14.9)

An extra maximum of the slope forces the section ratio below
one twenty-ninth. The stationary inequalities are independent
of the incoming duration.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

namespace Angular.Regular

variable {a : Angular} (g : a.Regular) {s z : ℝ}

include g in
theorem first_upper (hz : a.j < z) (hl : a.lam z < gamma a.P) : a.c₁ < (a.D-2*a.j)^2/4 := by
  obtain ⟨h₁,h₂,h₃⟩ := g.coeff_pos
  have hs := sub_pos.mpr hz
  unfold lam at hl
  have hd : 0 < a.depth z := pos_of_mul_pos_right (by linarith only [hl])
    (mul_nonneg g.cubic.le (sq_nonneg z))
  unfold depth R at hd
  have hu : a.c₁/(z-a.j) < a.D-a.j-z := by
    linarith only [hd,div_pos h₂ (sq_pos_of_pos hs),div_pos h₃ (pow_pos hs 3)]
  linarith only [(div_lt_iff₀ hs).mp hu,sq_nonneg (a.D-2*z)]

include g in
theorem extra_raw (hs : 0 < s) (h₁ : a.lam₁ (a.j+s) = 0) (h₂ : a.lam₂ (a.j+s) ≤ 0) :
    (s+a.j)*(2*a.D-5*a.j-3*s) < a.c₁*(1-a.j^2/s^2) ∧
      a.c₁*a.j^2/s^3 < a.D-4*a.j-3*s := by
  have hj := a.jPos
  obtain ⟨hc,hd,he⟩ := g.coeff_pos
  have h₀ := g.stationary (lt_add_of_pos_right _ hs) h₁
  have hp : 4*(a.j+s)*(1+a.R₁ s)-2*a.depth (a.j+s)+(a.j+s)^2*a.R₂ s ≤ 0 := by
    rw [lam₂,add_sub_cancel_left] at h₂
    exact nonpos_of_mul_nonpos_right h₂ g.cubic
  unfold depth at h₀ hp
  simp only [add_sub_cancel_left,R,R₁,R₂] at h₀ hp
  have ht : 2*a.D-5*a.j-3*s < a.c₁*(s-a.j)/s^2 := by
    field_simp at h₀ ⊢
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    linarith only [h₀,mul_pos (mul_pos hj hd) hs,mul_pos he hs,mul_pos he hj]
  constructor
  · calc
      _ < (s+a.j)*(a.c₁*(s-a.j)/s^2) := mul_lt_mul_of_pos_left ht (add_pos hs hj)
      _ = _ := by field_simp; ring
  · field_simp at hp ⊢
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s)
    linarith only [hp, show 0 < a.c₂*a.j*s^2 by positivity,
      show 0 < a.c₂*a.j^2*s by positivity, show 0 < a.c₃*s^2 by positivity,
      show 0 < a.c₃*a.j*s by positivity,show 0 < a.c₃*a.j^2 by positivity]

end Angular.Regular

namespace Extra

def dmin (u : ℝ) := 3*u+4+3/(u-2)

theorem dmin_bound {u : ℝ} (h : 2 < u) : 16 ≤ dmin u := by
  unfold dmin
  have hh := sub_pos.mpr h
  field_simp
  linarith only [sq_nonneg (u-3)]

theorem lower {u r : ℝ} (hu : 2 < u) (hr : 0 ≤ r) (hc : dmin u*r ≤ 1) :
    8-47*r ≤ u^2/(u-1)*(2-(5+3*u)*r) := by
  have h₁ := sub_pos.mpr hu
  have h₂ : 0 < u-1 := by linarith
  have h : u^2/(u-1)*(2-(5+3*u)*r)-(8-47*r) =
      2*(u-2)^2/(u-1)*(1-dmin u*r) + 3*(u-3)^2*r := by
    unfold dmin
    field_simp
    ring
  rw [←sub_nonneg,h]
  have hh := sub_nonneg.mpr hc
  positivity

theorem scalar {u r c : ℝ} (hu : 0 < u) (hr : 0 < r) (hc : 0 < c)
    (h₁ : u^2*(2-(5+3*u)*r) < c*(u-1))
    (h₂ : c < u^3*(1-(4+3*u)*r))
    (h₃ : 4*r*c < (1-2*r)^2) :
    r < 1/29 ∧ 8-47*r < c ∧ 185/29 < c := by
  have hp : 0 < 1-(4+3*u)*r := pos_of_mul_pos_right (hc.trans h₂) (pow_pos hu _).le
  have hi : 0 < (3+3*u)*r := by positivity
  have ha : 0 < 2-(5+3*u)*r := by linarith only [hp,hi]
  have hb : 0 < u-1 := pos_of_mul_pos_right ((mul_pos (sq_pos_of_pos hu) ha).trans h₁) hc.le
  have he : 2-(5+3*u)*r < u*(u-1)*(1-(4+3*u)*r) := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg u)
    linarith only [h₁,mul_lt_mul_of_pos_right h₂ hb]
  have hh : 2 < u := by
    by_contra! h
    have hd : u*(u-1) ≤ 2 := by linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u+1 by linarith)]
    linarith only [he,hi,mul_le_mul_of_nonneg_right hd hp.le]
  have hden := sub_pos.mpr hh
  have hd : dmin u * r < 1 := by
    unfold dmin
    field_simp
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ u+1 by linarith)
    linarith only [he]
  have hr' : r < 1/16 := by linarith only [hd,mul_le_mul_of_nonneg_right (dmin_bound hh) hr.le]
  have hv := lower hh hr.le hd.le
  have hc' : 8-47*r < c := by
    refine hv.trans_lt ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ hb]
    exact h₁
  have hn : 36*r-192*r^2 < 1 := by linarith only [h₃,mul_lt_mul_of_pos_left hc' hr]
  have hk : r < 1/29 := by
    by_contra! h
    linarith only [hn,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 36-192*(r+1/29) by linarith)]
  exact ⟨hk,hc',by linarith only [hc',hk]⟩

end Extra

namespace Angular.Regular
variable {a : Angular} (g : a.Regular) {s z w : ℝ}
include g

theorem extra (hz : a.j < z) (hl : a.lam z < gamma a.P)
    (hs : 0 < s) (h₁ : a.lam₁ (a.j+s) = 0) (h₂ : a.lam₂ (a.j+s) ≤ 0) :
    a.j < a.D/29 ∧ (8*a.D-47*a.j)*a.j < a.c₁ ∧ 185/29*a.j*a.D < a.c₁ := by
  have hj := a.jPos
  have hd : 0 < a.D := by linarith only [g.clip,hj]
  obtain ⟨ha,hb⟩ := g.extra_raw hs h₁ h₂
  have hc := g.first_upper hz hl
  have hr := Extra.scalar (u := s/a.j) (r := a.j/a.D) (c := a.c₁/(a.j*a.D))
    (by positivity) (by positivity) (div_pos g.coeff_pos.1 (mul_pos hj hd))
    (by
      field_simp at ha ⊢
      apply lt_of_mul_lt_mul_left _ (add_pos hs hj).le
      linarith only [ha])
    (by field_simp at hb ⊢; linarith only [hb])
    (by field_simp; linarith only [hc])
  obtain ⟨h₃,h₄,h₅⟩ := hr
  field_simp at h₃ h₄ h₅
  exact ⟨by linarith only [h₃],by linarith only [h₄],by linarith only [h₅]⟩

theorem coefficient : a.H-2*a.j < a.P^2*a.B*a.j^2 := by
  let w := a.cap/2
  have hh : w ∈ Ioo 0 a.cap := by unfold w; constructor <;> linarith only [g.domain.wPos]
  have hb : 0 < a.β := (g.residues hh).coefficient
  have hj := a.jPos
  have hp := a.pPos
  unfold β B₀ at hb
  field_simp at hb
  linarith only [hb]

theorem narrow (hs : a.σ = 1) (hj : a.j < a.D/29) : a.B*a.c₁ < 26/25*a.m*a.c := by
  have hD : a.D = a.H-1 := by rw [D,hs]
  have hi := a.jPos
  have hh := a.hPos
  have hm := a.mPos
  have hp := a.pPos
  have hv := g.pole
  have hc := g.c_pos
  have h₁ := g.size
  rw [ρ,ite_eq_left hs] at h₁
  field_simp at h₁
  have ht : 50*a.j*(a.H+a.m) < a.H*a.P := by
    have ha := mul_lt_mul_of_pos_right hj (add_pos hh hm)
    have hk := mul_lt_mul_of_pos_right hj (show 0 < a.D by linarith only [hj,hi])
    rw [hD,a.mEq,hs] at ha
    rw [hD] at hk
    rw [a.mEq,a.h,hs]
    linarith only [ha,hk,hh,sq_nonneg a.H]
  have hu : a.V*(a.H+a.m) < a.c/25 := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hh hp).le
    linarith only [mul_lt_mul_of_pos_right h₁ (add_pos hh hm),mul_lt_mul_of_pos_right ht hc]
  rw [c₁,mul_div_cancel₀ _ g.cubic.ne']
  linarith only [mul_lt_mul_of_pos_left hu hm]

theorem loss_lower (hw : w ∈ Ioo 0 a.cap) :
    a.B*(a.Z w)^2*(a.D-2*a.j) + a.m*(a.Z w)^2*a.c/(a.j*w) ≤ a.loss w := by
  have hm := a.mPos
  have hj := a.jPos
  have hv := g.pole
  have hu := hw.1
  have hn : 0 < a.N w := (g.residues hw).nPos
  have ht : 0 ≤ a.j*a.m-(a.H+a.m)*a.j*w :=
    by linarith only [mul_le_mul_of_nonneg_left (cut hw) hj.le]
  rw [loss]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left
    (by unfold Z; linarith only [mul_pos hu hj]) (mul_nonneg g.cubic.le (sq_nonneg _))

end Angular.Regular

/-- The parameters forced by an extra stationary point in
the lower projection. -/
structure ExtraCut (a : Angular) : Prop where
  reg : a.Regular
  side : a.σ = 1
  narrow : a.j < a.D/29
  first : (8*a.D-47*a.j)*a.j < a.c₁
  bound : 185/29*a.j*a.D < a.c₁

namespace ExtraCut

variable {a : Angular} (g : ExtraCut a) {w : ℝ}
include g

theorem P : a.P = 5+2*a.D := by linarith only [a.param,g.side]
theorem D : 0 < a.D := by linarith only [a.jPos,g.narrow]
theorem H : a.H = 1+a.D := by unfold Angular.D; linarith only [g.side]
theorem m : a.m = 1+a.j := by linarith only [g.side,a.mEq]

theorem coefficient : 1+27*a.D/29 < a.P^2*a.B*a.j^2 :=
  by linarith only [g.H,g.reg.coefficient,g.narrow]

theorem strength : a.B < a.m*a.S := by
  have hc := g.reg.c_pos
  have hh := a.hPos
  unfold Angular.c at hc
  have hj := a.jPos
  have hm := a.mPos
  have hb := g.reg.cubic
  have ht : a.H < (a.H-a.j)*a.m := by
    rw [g.H,g.m]
    linarith only [mul_pos hj (show 0 < a.D-a.j by linarith only [g.narrow,hj])]
  apply lt_of_mul_lt_mul_left _ hh.le
  linarith only [mul_pos hm hc,mul_lt_mul_of_pos_right ht hb]

theorem exterior (hw : w ∈ Ioo 0 a.cap) :
    29/5*a.D*(1+27*a.D/29) < a.P^2*(gamma a.P-a.slope w) := by
  have hp := a.pPos
  have hm := a.mPos
  have hj := a.jPos
  have hb := g.reg.cubic
  have hd := g.D
  have ht := hw.1
  have hu := hw.2.trans g.reg.domain.wBound
  have hy : 0 < 1-w := by linarith only [hu]
  have h₁ : (185/29*25/26*5/2:ℝ)*a.D*a.B < a.m*a.c/(a.j*w) := by
    rw [lt_div_iff₀ (mul_pos hj ht)]
    linarith only [g.reg.narrow g.side g.narrow,mul_lt_mul_of_pos_left g.bound hb,
      mul_lt_mul_of_pos_right hu (mul_pos (mul_pos hb hd) hj)]
  have h₂ : 81/5*a.D*a.B < a.B*(a.D-2*a.j)+a.m*a.c/(a.j*w) := by
    linarith only [h₁,mul_lt_mul_of_pos_right g.narrow hb,mul_pos hd hb]
  have h₃ : a.j^2*(1-w)^2*(81/5*a.D*a.B) < a.loss w :=
    (mul_lt_mul_of_pos_left h₂ (mul_pos (sq_pos_of_pos hj) (sq_pos_of_pos hy))).trans_le (by
      have h := g.reg.loss_lower hw
      unfold Angular.Z at h
      convert! h using 1
      ring)
  have h₄ : (9:ℝ)/25 ≤ (1-w)^2 := by nlinarith only [hu,sq_nonneg (w-2/5)]
  rw [Angular.slope,sub_sub_cancel]
  linarith only [mul_lt_mul_of_pos_left h₃ (sq_pos_of_pos hp),
    mul_le_mul_of_nonneg_right h₄ (show 0 ≤ a.P^2*a.B*a.j^2*a.D by positivity),
    mul_lt_mul_of_pos_left g.coefficient hd,hd,sq_nonneg a.D]

theorem small (hw : w ∈ Ioo 0 a.cap) (hl : 2/9 < a.slope w) :
    a.D < 2/25 ∧ a.slope w < Bump.l a.D := by
  have hp := a.pPos
  have hd := g.D
  have he := g.exterior hw
  have hh : a.P^2*gamma a.P = (a.P^2-1)/4 := by unfold gamma; field_simp
  have h₁ : 29/5*a.D*(1+27*a.D/29) < (a.P^2-1)/4-a.P^2*(2/9) :=
    by linarith only [hh,he,mul_lt_mul_of_pos_left hl (sq_pos_of_pos hp)]
  rw [g.P] at h₁
  have h₂ : a.D < 2/25 := by nlinarith only [h₁,sq_nonneg (a.D-2/25)]
  have h₃ : (a.P^2-1)/4-a.P^2*Bump.l a.D ≤ 29/5*a.D*(1+27*a.D/29) := by
    rw [g.P,Bump.l]
    linarith only [mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos hd),hd,sq_nonneg a.D]
  exact ⟨h₂,lt_of_mul_lt_mul_left (by linarith only [hh,he,h₃]) (sq_nonneg a.P)⟩

end ExtraCut

namespace Extra

private theorem six {u : ℝ} (hu : 0 < u) (hu' : u ≤ 6) :
    0 < 185-121*u+u^2*(132-25*u+u^2) := by
  rcases le_total u 5 with h|h
  · have hp : 32 ≤ 132-25*u+u^2 := by linarith only [sq_nonneg (u-5),h]
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg u),sq_nonneg (u-2),hu]
  · have hp : 18 ≤ 132-25*u+u^2 := by linarith only [sq_nonneg (u-6),hu']
    linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg u),sq_nonneg (u-5),h]

theorem low {u d j : ℝ} (hu : 0 < u) (hu' : u ≤ 6) (hj : 0 < j) (hd : j < d/29) :
    16*d*u < (1+u)^2*(8*d-47*j-d*u+(2+u)*u*j) := by
  have hh := mul_pos (show 0 < d-29*j by linarith) (show 0 < 8-u+u^2*(6-u) by
    have hp := mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu')
    linarith)
  linarith only [hh,mul_pos hj (six hu hu')]

end Extra

namespace Angular

def u (a : Angular) (z : ℝ) := (z-a.j)/a.j
def x (z : ℝ) := z/(1+z)
def cutRatio (a : Angular) (z : ℝ) := a.j/x z

end Angular

namespace ExtraCut

variable {a : Angular} (g : ExtraCut a) {z : ℝ}
include g

theorem S : 0 < a.S := pos_of_mul_pos_right (g.reg.cubic.trans g.strength) a.mPos.le

theorem unit : 1 < a.P^2*a.B*a.j^2 := by linarith only [g.D,g.coefficient]

omit g in
theorem variable_eq (hz : a.j < z) : 0 < a.u z ∧ z = (1+a.u z)*a.j ∧ a.cutRatio z = a.j+1/(1+a.u z) := by
  have hj := a.jPos
  have hp := hj.trans hz
  have hu : 0 < a.u z := div_pos (sub_pos.mpr hz) hj
  have he : z = (1+a.u z)*a.j := by unfold Angular.u; field_simp; ring
  refine ⟨hu,he,?_⟩
  unfold Angular.cutRatio Angular.x
  field_simp
  linear_combination -he

theorem rise_bound (hz : a.j < z) :
    a.B*z^2*((8*a.D-47*a.j)/a.u z-a.D+a.j+z) < a.lam z-gamma a.P := by
  have hs := sub_pos.mpr hz
  have hi := a.jPos
  have ht := hi.trans hz
  have he : (8*a.D-47*a.j)/a.u z < a.c₁/(z-a.j) := by
    unfold Angular.u
    field_simp
    linarith only [g.first]
  have hp : (8*a.D-47*a.j)/a.u z < a.R (z-a.j) := by
    obtain ⟨_,h₂,h₃⟩ := g.reg.coeff_pos
    unfold Angular.R
    exact (he.trans (lt_add_of_pos_right _ (by positivity))).trans (lt_add_of_pos_right _ (by positivity))
  unfold Angular.lam Angular.depth
  linarith only [mul_lt_mul_of_pos_left hp (mul_pos g.reg.cubic (sq_pos_of_pos ht))]

theorem far (hz : a.j < z) (hl : a.lam z < gamma a.P+16*a.D/a.P^2) : 6 < a.u z := by
  by_contra! hn
  have hj := a.jPos
  have hd := g.D
  have hb := g.reg.cubic
  have hp := a.pPos
  obtain ⟨hu,he,_⟩ := variable_eq hz
  have hm := Extra.low hu hn hj g.narrow
  have ht := g.rise_bound hz
  let u := a.u z
  let l := a.lam z
  change a.B*z^2*((8*a.D-47*a.j)/u-a.D+a.j+z) < l-gamma a.P at ht
  change z = (1+u)*a.j at he
  change 0 < u at hu
  change 16*a.D*u < (1+u)^2*(8*a.D-47*a.j-a.D*u+(2+u)*u*a.j) at hm
  rw [he] at ht
  have hh : 16*a.D < (1+u)^2*((8*a.D-47*a.j)/u-a.D+a.j+(1+u)*a.j) := by
    field_simp
    linarith only [hm]
  have hs : 16*a.D*a.B*a.j^2 < a.lam z-gamma a.P := by
    change _ < l-gamma a.P
    linarith only [ht,mul_lt_mul_of_pos_left hh (mul_pos hb (sq_pos_of_pos hj))]
  field_simp at hl
  linarith only [hl,mul_lt_mul_of_pos_left hs (sq_pos_of_pos hp),mul_lt_mul_of_pos_right g.unit hd]

theorem c_bound (hz : a.j < z) (hl : a.lam z < gamma a.P+16*a.D/a.P^2) :
    a.c₁/(z-a.j)+z < 4*a.D/3 := by
  have hj := a.jPos
  have ht := hj.trans hz
  have hs := sub_pos.mpr hz
  have hb := g.reg.cubic
  have hd := g.D
  have hp := a.pPos
  have hk := g.far hz hl
  rw [Angular.u,lt_div_iff₀ hj] at hk
  have hu : 49*a.j^2 < z^2 := by nlinarith only [hk,hj,sq_nonneg (z-7*a.j)]
  have hv : 48 < a.P^2*a.B*z^2 := by
    linarith only [g.unit,mul_lt_mul_of_pos_left hu (mul_pos (sq_pos_of_pos hp) hb)]
  unfold Angular.lam at hl
  field_simp at hl
  have h₀ : -(a.D/3) < a.depth z := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ a.P^2*a.B*z^2 by positivity)
    linarith only [hl,mul_lt_mul_of_pos_right hv hd]
  obtain ⟨_,h₂,h₃⟩ := g.reg.coeff_pos
  unfold Angular.depth Angular.R at h₀
  linarith only [h₀,hj,div_pos h₂ (sq_pos_of_pos hs),div_pos h₃ (pow_pos hs 3)]

end ExtraCut

namespace ExtraCut
variable {a : Angular} (g : ExtraCut a) {z : ℝ} (hD : a.D < 2/25)

include g hD in
theorem amplitude : 1 < 25*a.j^2*a.S := by
  have hd := g.D
  have hj := a.jPos
  have hs := g.S
  have hp := a.pPos
  have hm : a.P^2*a.m < 25*(1+27*a.D/29) := by
    have hh : a.P^2*(29+a.D) < 25*(29+27*a.D) := by
      rw [g.P]
      linarith only [hd,mul_lt_mul_of_pos_right hD hd,mul_lt_mul_of_pos_right hD (sq_pos_of_pos hd)]
    linarith only [hh,mul_lt_mul_of_pos_left (show a.m < 1+a.D/29 by linarith only [g.m,g.narrow])
      (sq_pos_of_pos hp)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+27*a.D/29 by positivity)
  linarith only [g.coefficient,mul_lt_mul_of_pos_right hm (mul_pos (sq_pos_of_pos hj) hs),
    mul_lt_mul_of_pos_right g.strength (mul_pos (sq_pos_of_pos hp) (sq_pos_of_pos hj))]

include g hD in
theorem sqrt_bound : 1 < 5*a.j*Real.sqrt a.S := by
  have hj := a.jPos
  have hs := g.S
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hs.le]
  linarith only [g.amplitude hD]

include g hD in
theorem ratio (hz : a.j < z) (hl : a.lam z < gamma a.P+16*a.D/a.P^2) :
    a.cutRatio z ∈ Ioo (0:ℝ) (3/20) ∧ a.c₁/Angular.x z < 4*a.D*(1-a.cutRatio z)/3 := by
  have hj := a.jPos
  have hp := hj.trans hz
  have hu := g.far hz hl
  have hr := (variable_eq hz).2.2
  have hpos : 0 < Angular.x z := div_pos hp (by linarith)
  have hv : 0 < a.cutRatio z := div_pos hj hpos
  have hh : a.cutRatio z < 3/20 := by
    have h₁ : 1/(1+a.u z) < (1:ℝ)/7 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith only [hr,h₁,hD,g.narrow]
  have hs := sub_pos.mpr hz
  have h₁ : 0 < 1+z-a.cutRatio z := by linarith
  have he : a.c₁/Angular.x z = a.c₁/(z-a.j)*(1+z-a.cutRatio z) := by
    unfold Angular.cutRatio Angular.x
    field_simp
  refine ⟨⟨hv,hh⟩,?_⟩
  rw [he]
  linarith only [mul_lt_mul_of_pos_right (g.c_bound hz hl) h₁,
    mul_pos (show 0 < 1-a.cutRatio z-4*a.D/3 by linarith) hp,sq_nonneg z]

include g in
theorem farther (hz : a.j < z) (hl : a.lam z < gamma a.P) : 8 < a.u z := by
  have hd := g.D
  have hj := a.jPos
  have hp := a.pPos
  have hu : 6 < a.u z := g.far hz (hl.trans (lt_add_of_pos_right _ (by positivity)))
  have hm : 0 < a.B*z^2 := mul_pos g.reg.cubic (sq_pos_of_pos (hj.trans hz))
  have hn := neg_of_mul_neg_right ((g.rise_bound hz).trans (sub_neg.mpr hl)) hm.le
  have h₁ : 0 < a.u z := by linarith
  field_simp at hn
  have h₂ : 0 < a.u z*(2+a.u z)-47 := by nlinarith only [hu,sq_nonneg (a.u z-6)]
  have he := (variable_eq hz).2.1
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hn,mul_pos hj h₂,congrArg (fun x => x*a.u z) he]

include g hD in
theorem low_deficit (hz : a.j < z) (hl : a.lam z < gamma a.P) :
    a.cutRatio z < 3/25 ∧ gamma a.P-a.lam z <
      101/100*a.S*Angular.x z^2*a.D*(1-8*a.cutRatio z) := by
  let u := a.u z
  let v := a.cutRatio z
  have hd := g.D
  have hj := a.jPos
  have hs := g.S
  have hb := g.reg.cubic
  have hz' := hj.trans hz
  have hh : 8 < u := g.farther hz hl
  have hu : 0 < u := by linarith
  have he : z = (1+u)*a.j := (variable_eq hz).2.1
  have hv : v = a.j+1/(1+u) := (variable_eq hz).2.2
  have hpos : 0 < v := by rw [hv]; positivity
  have hmax : v < 3/25 := by
    have ht : 1/(1+u) < (1:ℝ)/9 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith only [hv,ht,g.narrow,hD]
  have h₁ : 5*z*a.D ≤ a.j+z-47*a.j/u := by
    have hk : 0 < u*(2+u)-47-2/5*u*(1+u) := by nlinarith only [hh,sq_nonneg (u-8)]
    have h₂ : 2/5*z < a.j+z-47*a.j/u := by
      rw [he]
      field_simp
      linarith only [hk]
    linarith only [h₂,mul_lt_mul_of_pos_right hD hz']
  have h₂ : v/(1+z) ≤ 1/u := by
    unfold v Angular.cutRatio Angular.x
    field_simp
    linarith only [he,hj]
  have h₃ : (1+z)^2*(a.D-a.j-z-(8*a.D-47*a.j)/u) ≤ a.D*(1-8*v) := by
    have hm : a.D-a.j-z-(8*a.D-47*a.j)/u ≤ a.D*(1-5*z)-8*a.D*v/(1+z) := by
      simp only [div_eq_mul_inv] at h₁ h₂ ⊢
      linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd.le]
    refine le_trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) ?_
    have hz'' : 0 < 1+z := by linarith
    field_simp
    linarith only [hz',sq_nonneg z,pow_pos hz' 3,mul_pos hz' hpos]
  have h₄ : a.B < 101/100*a.S := g.strength.trans (mul_lt_mul_of_pos_right
    (by linarith only [g.m,g.narrow,hD]) hs)
  have hpos' : 0 < 1-8*v := by linarith
  refine ⟨hmax,?_⟩
  have hm := g.rise_bound hz
  have hi : z^2 = (Angular.x z)^2*(1+z)^2 := by unfold Angular.x; field_simp
  change a.B*z^2*((8*a.D-47*a.j)/u-a.D+a.j+z) < a.lam z-gamma a.P at hm
  rw [hi] at hm
  change _ < 101/100*a.S*Angular.x z^2*a.D*(1-8*v)
  linarith only [hm,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ a.B*Angular.x z^2 by positivity),
    mul_le_mul_of_nonneg_right h₄.le (show 0 ≤ Angular.x z^2*a.D*(1-8*v) by positivity)]

end ExtraCut

end FourCycles.Jacobi
