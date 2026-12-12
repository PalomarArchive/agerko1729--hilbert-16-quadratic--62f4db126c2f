module

public import FourCycles.JacobiUpperRise
public import FourCycles.JacobiLower

@[expose] public section

/-!
# Linear transition and the endpoint sign in the two oblique charts

In the upper chart the tangent to X²/(Z+X) at X=5j/7,
Z=15j/7 gives a linear sufficient condition for the
modified root. It is monotone in Z and implies that the
inner slope exceeds the exterior turn slope.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set

namespace Sector

theorem cut_continuous (a : Angular) : Continuous (cut a) := by unfold cut u; fun_prop

theorem cut_mono (a : Angular) : Monotone (cut a) := by
  intro x y h
  exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_right h _) a.jPos.le) _

theorem late_poly {b e u : ℝ} (hb : 1/3 ≤ b) (he : 0 ≤ e)
    (hu : e+1/4 ≤ u) (hv : u ≤ e+1/2) :
    0 < 2*u*(b+u)*(3*b+2*e+(b+e-1/2)*u)-(1-b)^2-4*(b+e-1/2)*(1+u)^2*(1/2+e-u) := by
  let B := b-1/3
  let x := u-e-1/4
  have hB : 0 ≤ B := sub_nonneg.mpr hb
  have hx : 0 ≤ x := by unfold x; linarith only [hu]
  have hh : x ≤ 1/4 := by unfold x; linarith only [hv]
  have hc : x^3 ≤ x/16 := by linarith only [mul_nonneg hx (mul_nonneg (sub_nonneg.mpr hh)
    (show 0 ≤ 1/4+x by positivity))]
  have hp : 0 < 2*u*(b+u)*(3*b+2*e+(b+e-1/2)*u)-(1-b)^2-
      4*(b+e-1/2)*(1+u)^2*(1/2+e-u)+x^3-x/16 := by
    rw [show b=B+1/3 by unfold B; ring,show u=e+1/4+x by unfold x; ring]
    ring_nf
    positivity
  linarith only [hp,hc]

namespace SectorPoint
variable {a : Angular} {z : ℝ} (w : SectorPoint a z)
include w

theorem late (hf : 0 < a.force z) (hh : 0 ≤ cut a z) : a.Late z := by
  let s := box a z
  change 0 ≤ u a z-(16*e a+4)/15 at hh
  have he := w.erange.1
  have hb := w.brange.1
  have hu : e a+1/4 ≤ u a z := by linarith only [hh,he]
  have hv : u a z ≤ e a+1/2 := by
    have h : 0 < 1/2+e a-u a z := w.Dpos
    linarith only [h]
  have hbase : s.p^2/100 < s.baseline+s.force/2 := by
    have h := late_poly hb.le he.le hu hv
    simp only [s,Data.baseline,Data.force,box,unit,data]
    linarith only [h]
  have h₁ : s.weight (1/2) 5 ≤ 1 := by
    have hH : 0 < s.h := w.valid.h
    unfold Data.weight
    field_simp
    linarith only [w.smaller,hH]
  have h₂ : 0 ≤ s.coefficient (1/2) 5 := by
    have hh' : 0 ≤ s.y/2-s.d := by
      change 0 ≤ (b a+u a z)/2-(1/2+e a-u a z)
      linarith only [hu,hb,he]
    have hH : 0 < s.h := w.valid.h
    have hU : 0 < s.u := w.valid.u
    have hB : 0 < s.b := by change 0 < b a; linarith only [hb]
    have hY : 0 < s.y := w.valid.y
    unfold Data.coefficient
    field_simp
    linarith only [mul_nonneg (mul_pos hH hU).le hh',mul_pos hY hB]
  have hg := w.ordinary_gain w.shifted.le h₂ h₁
  have hs := w.score (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<5)
  have hr : 1/4 < a.lam z+a.force z/2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg s.p)
    linarith only [hbase,hs,mul_le_mul_of_nonneg_left hg (sq_nonneg s.z)]
  unfold Angular.Late
  linarith only [hr,mul_le_mul_of_nonneg_right w.five hf.le,hf]

end SectorPoint

variable {a : Angular} {z w : ℝ}

theorem threshold (hz : 0 ≤ cut a z) : a.D-a.j-z ≤ (5*a.j-z)/16 := by
  have hj := a.jPos
  unfold cut u e Region.high Angular.s₀ at hz
  field_simp at hz
  linarith only [hz]

theorem position (g : a.Regular) (hs : a.σ = -1) (hw : w ∈ Ioo 0 a.cap) :
    5*a.j/7 ≤ a.Z w := by
  have hh := Angular.Regular.cut hw
  have ht : w ≤ 2/7 := by
    apply le_of_mul_le_mul_left _ (add_pos a.hPos a.mPos)
    linarith only [hh,g.m,a.h,hs]
  unfold Angular.Z
  linarith only [mul_le_mul_of_nonneg_left ht a.jPos.le]

theorem smooth (g : a.Regular) (hw : w ∈ Ioo 0 a.cap) :
    a.B*(a.Z w)^2*(a.D-a.j-a.Z w) < a.loss w := by
  have hm := a.mPos
  have hj := a.jPos
  have hp := hw.1
  have hv := g.pole
  have hn : 0 < a.N w := by
    unfold Angular.N
    linarith only [Angular.Regular.cut hw,mul_pos hp (sub_pos.mpr g.j),mul_pos hp hm]
  have hz : 0 < a.Z w := by
    exact mul_pos hj (by linarith only [hw.2,g.domain.wBound])
  have hc := g.c_pos
  have hu : 0 ≤ a.j*a.m-(a.H+a.m)*a.j*w := by
    linarith only [mul_le_mul_of_nonneg_left (Angular.Regular.cut hw) hj.le]
  unfold Angular.loss
  exact (lt_add_of_pos_right _ (by positivity)).trans_le (le_add_of_nonneg_right (by positivity))

theorem tangent {j X Z : ℝ} (hj : 0 < j) (hz : 0 < Z) (hx : 5*j/7 ≤ X) :
    (5*j-Z)/16*(Z+X) ≤ X^2 := by
  have hh : 0 ≤ 16*(X+5*j/7)-(5*j-Z) := by linarith only [hj,hz,hx]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) hh,sq_nonneg (7*Z-15*j)]

theorem high (g : a.Regular) (hs : a.σ = -1) (hw : w ∈ Ioo 0 a.cap)
    (hj : a.j < z) (hz : 0 ≤ cut a z) : a.slope w < a.lam z := by
  let X := a.Z w
  have hp := a.jPos.trans hj
  have hh : 5*a.j/7 ≤ X := position g hs hw
  have ht : X < z := by unfold X Angular.Z; linarith only [hj,mul_pos a.jPos hw.1]
  have hu : 0 < z+X := by linarith only [hp,hh,a.jPos]
  have h₁ := (mul_le_mul_of_nonneg_right (threshold hz) hu.le).trans (tangent a.jPos hp hh)
  have h₂ : z^2*(a.D-a.j-z) ≤ X^2*(a.D-a.j-X) := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.le)]
  have he : 0 < a.R (z-a.j) := (g.pole_signs (sub_pos.mpr hj)).1
  unfold Angular.slope Angular.lam Angular.depth
  linarith only [mul_le_mul_of_nonneg_left h₂ g.cubic.le,smooth g hw,
    mul_pos (mul_pos g.cubic (sq_pos_of_pos hp)) he]

end Sector
namespace Stage
variable {a : Angular} {p : DoubleParams} {B E d : ℝ} {Mi Me ti te : ℝ → ℝ}
  (u : Stage p a (-1) B Mi ti E (te E) d) (e : Stage p a 1 a.cap Me te E (te E) d)

theorem upper_flight (g : a.Regular) (hm : Mi E = Me E) (ho : Motion.Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h) (hs : a.σ = -1)
    (hu : 3*a.P/22 < a.m) (hv : a.v < (a.H-1)/(2*a.H)) :
    Nonempty (FlightComparison (iteratedDeriv 3 (Me-Mi) E)) := by
  have hw : a.D/29 ≤ a.j := by
    unfold Angular.D
    linarith only [hu,hs,a.h,a.mEq,a.jPos]
  apply u.valley_certificate e g hm ho he ht (fun _ => hw)
  intro b hb
  have hq : gamma a.P ≤ 1/4 := sub_le_self _ (by positivity)
  rw [←u.leg.turn_slope,u.turn] at ht
  let x := b.bottom g
  have hpt (z : ℝ) (hz : x.z < z) (hh : a.lam z < gamma a.P) : Sector.SectorPoint a z :=
    ⟨⟨g,x.high.trans hz,(x.above hz).2.2,hh⟩,hs,hu,hv⟩
  refine b.tests g hb (e.turn_below g) (hq.trans_lt ht) (Sector.cut a)
    (Sector.cut_continuous a).continuousOn ((Sector.cut_mono a).monotoneOn _) ?_ ?_ ?_
  · intro z hz hh
    have he' := e.b.outer_w (e.reach (right_mem_Ioc.mpr e.leg.fold.pos))
    exact e.turn.trans_le (Sector.high g hs he' (x.high.trans_le hz) hh).le
  · exact fun z hz hh hc => (hpt z hz hh).discriminant x hz hc
  · exact fun z hz hh hc => (hpt z hz hh).late (x.force_pos hz.le) hc

/-- The full comparison certificate of §§14–15 for the two surviving
oblique projections. No curvature or boundary assumptions beyond
the physical excursion and the geometric sector conditions remain. -/
theorem valley_flight (g : a.Regular) (hm : Mi E = Me E) (ho : Motion.Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h)
    (hu : a.σ = -1 → 3*a.P/22 < a.m) (hv : a.σ = -1 → a.v < (a.H-1)/(2*a.H)) :
    Nonempty (FlightComparison (iteratedDeriv 3 (Me-Mi) E)) := by
  rcases a.sign with hs|hs
  · exact u.lower_flight e g hm ho he ht hs
  · exact u.upper_flight e g hm ho he ht hs (hu hs) (hv hs)

/-- Theorem 15.18 in the projected coordinates. -/
theorem high_slope_sign (g : a.Regular) (hm : Mi E = Me E) (ho : Motion.Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h)
    (hu : a.σ = -1 → 3*a.P/22 < a.m) (hv : a.σ = -1 → a.v < (a.H-1)/(2*a.H)) :
    iteratedDeriv 3 (Me-Mi) E < 0 := by
  obtain ⟨t⟩ := u.valley_flight e g hm ho he ht hu hv
  exact t.sign

end Stage

end FourCycles.Jacobi
