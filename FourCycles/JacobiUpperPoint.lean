module

public import FourCycles.JacobiUpperTest

@[expose] public section

/-!
# Upper normalized coordinates and the rising profile

Small u can give an unbounded lower estimate for the true
curvature rate. Both this estimate and a bounded comparison
are available; which one is used depends on the force test.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector
open Set

def b (a : Angular) := a.m/a.j
def e (a : Angular) := a.s₀/a.j-1/2
def u (a : Angular) (z : ℝ) := (z-a.j)/a.j
def box (a : Angular) (z : ℝ) := data (unit (b a) (e a) (u a z))
def cut (a : Angular) (z : ℝ) := u a z-Region.high (e a)

variable {a : Angular} {z : ℝ}

structure SectorPoint (a : Angular) (z : ℝ) : Prop where
  pt : a.Point z
  side : a.σ = -1
  width : 3*a.P/22 < a.m
  speed : a.v < (a.H-1)/(2*a.H)

theorem y_eq : (box a z).y=(box a z).b+(box a z).u := rfl
theorem z_eq : (box a z).z=1+(box a z).u := by change 2*(1/2)+u a z=1+u a z; ring
theorem v_rule : (box a z).v=3*(box a z).u-2*(box a z).e := rfl

namespace SectorPoint
variable (w : SectorPoint a z)
include w

theorem H : 3 < a.H := (w.pt.reg.upper w.side).1
theorem j : 3/2 < a.j := by
  rcases w.pt.reg.range with ⟨h,_⟩|⟨_,_,h⟩
  · linarith only [h,w.side]
  · exact h

theorem brange : b a ∈ Ioo (1/3) 1 := by
  unfold b
  rw [Set.mem_Ioo,lt_div_iff₀ a.jPos,div_lt_one a.jPos]
  constructor <;> linarith only [w.j,a.mEq,w.side]

theorem erange : e a ∈ Ioo 0 (7*b a/6) := by
  have hj := a.jPos
  unfold b e Angular.s₀ Angular.D
  constructor <;> field_simp <;> linarith only [w.pt.reg.clip,w.width,a.h,a.mEq,w.side,show a.D=a.H-a.σ from rfl]

theorem u_pos : 0 < u a z := div_pos (sub_pos.mpr w.pt.above) a.jPos

theorem rows :
    let s := box a z
    s.n=1 ∧ s.h=a.H/a.j ∧ s.r=1/a.j ∧ s.p=a.P/a.j ∧ s.z=z/a.j ∧ s.y=(z-1)/a.j ∧
      s.D=a.D/a.j ∧ s.t=(a.H-2*a.j)/a.j ∧ s.d=(a.D-a.j-z)/a.j := by
  have hj := a.jPos
  simp only [box,data,unit,b,e,u,Angular.s₀,Angular.D,a.mEq,a.h,w.side]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem normed : (box a z).n=1 := w.rows.1
theorem he : (box a z).h=a.H/a.j := w.rows.2.1
theorem re : (box a z).r=1/a.j := w.rows.2.2.1
theorem pe : (box a z).p=a.P/a.j := w.rows.2.2.2.1
theorem ze : (box a z).z=z/a.j := w.rows.2.2.2.2.1
theorem ye : (box a z).y=(z-1)/a.j := w.rows.2.2.2.2.2.1
theorem De : (box a z).D=a.D/a.j := w.rows.2.2.2.2.2.2.1
theorem te : (box a z).t=(a.H-2*a.j)/a.j := w.rows.2.2.2.2.2.2.2.1
theorem de : (box a z).d=(a.D-a.j-z)/a.j := w.rows.2.2.2.2.2.2.2.2
theorem zsize : 0 < (box a z).z := w.ze.symm ▸ div_pos w.pt.hp a.jPos

theorem valid : (box a z).Valid := by
  refine ⟨w.normed,w.u_pos,w.pe.symm ▸ div_pos a.pPos a.jPos,w.he.symm ▸ div_pos a.hPos a.jPos,?_,?_⟩
  · rw [w.ye]
    exact div_pos (by linarith only [w.pt.hN,w.side]) a.jPos
  · rw [w.re,w.he,div_lt_div_iff_of_pos_right a.jPos]
    linarith only [w.H]

theorem Q : a.tq z=(box a z).u/(box a z).z := by
  have hj := a.jPos
  rw [w.ze]
  change (z-a.j)/z = ((z-a.j)/a.j)/(z/a.j)
  field_simp

theorem Dpos : 0 < (box a z).d := by
  have hd := w.pt.depth
  have hh := (w.pt.reg.pole_signs w.pt.hs).1
  change 0 < a.D-a.j-z-a.R (a.distance z) at hd
  rw [w.de]
  exact div_pos (by linarith only [hd,hh]) a.jPos

theorem v_eq : (box a z).v=(box a z).z*a.τ z-2*a.R (a.distance z)/a.j := by
  have hp := w.pt.hp
  have hj := a.jPos
  rw [w.ze]
  change 3*u a z-2*e a=_
  unfold u e Angular.s₀ Angular.τ Angular.depth Angular.distance
  field_simp
  ring

theorem v_positive : 0 < (box a z).v := by
  rcases le_or_gt (u a z) 1 with h|h
  · have hp := (div_le_one a.jPos).mp h
    have hr := w.pt.small
    unfold Angular.distance at hr
    rw [w.v_eq,w.ze]
    unfold Angular.distance
    have hj := a.jPos
    field_simp
    linarith only [hr,mul_le_mul_of_nonneg_right hp w.pt.t.1.le]
  · change 0 < 3*u a z-2*e a
    linarith only [h,w.erange.2,w.brange.2]

theorem tq_small : a.tq z ≤ 3/4 := by
  rw [w.Q,div_le_iff₀ w.zsize]
  have hh := w.Dpos
  change 0 < 1/2+e a-u a z at hh
  change u a z ≤ 3/4*(2*(1/2)+u a z)
  linarith only [hh,w.erange.2,w.brange.2]

theorem H₀ : a.H₀ z=4+(box a z).D/(box a z).y := by
  have hj := a.jPos
  rw [Angular.H₀,w.De,w.ye,w.side]
  field_simp
  ring

theorem rate : (box a z).rate=a.H₁ z := by
  let s := box a z
  have hy : 0 < s.y := w.valid.y
  have hu : 0 < s.u := w.valid.u
  have hz : 0 < s.z := w.zsize
  rw [w.pt.rate_eq,w.H₀,w.Q]
  change ((4*s.y+s.D)*s.u-s.y*s.z)/(s.y*s.u)=4+s.D/s.y-1/(s.u/s.z)
  field_simp

theorem deriv : (box a z).deriv=a.H₂ z := by
  let s := box a z
  have hy : 0 < s.y := w.valid.y
  have hu : 0 < s.u := w.valid.u
  have hz : 0 < s.z := w.zsize
  have h : z/(z+a.σ)=s.z/s.y := by
    have hj := a.jPos
    have hn := w.pt.hN
    unfold s
    rw [w.ze,w.ye,w.side,←sub_eq_add_neg]
    have hx : 0 < z-1 := by linarith only [hn,w.side]
    field_simp
  rw [w.pt.rate₁_eq,mul_div_assoc,h,w.H₀,w.Q]
  change (-(4*s.y+s.D)*s.y*s.u^2-s.D*s.z*s.u^2+(s.y*s.z)^2)/(s.y*s.u)^2 =
    -(4+s.D/s.y)-(4+s.D/s.y-4)*(s.z/s.y)+(1/(s.u/s.z))^2
  field_simp
  ring

theorem shape (hc : 0 < a.c' z) :
    -5*((2+3*(box a z).rate)*a.f z-(box a z).rate^2-2*(box a z).rate-2+(box a z).deriv)
      ≤ a.f z^2*(a.SlopeShape z-6) := by
  have h := w.pt.G₃_le
  have he : a.L₀ z=0 := max_eq_left (by rw [sub_nonpos,le_div_iff₀ w.pt.q.1]; linarith only [w.tq_small])
  rw [he] at h
  rw [w.rate,w.deriv,w.pt.shape hc,w.pt.profile]
  linarith only [h]

theorem edge : 1/3 < (box a z).b := w.brange.1
theorem balance :
    (1+a.poleWeight z)*(box a z).v =
      ((box a z).z*(1+a.poleWeight z)-2*(box a z).u*a.poleWeight z)*a.τ z := by
  have hj := a.jPos
  have he := w.pt.weight_eq
  rw [w.v_eq,w.ze,show (box a z).u=a.distance z/a.j from rfl]
  field_simp
  linarith only [he]

theorem rate_margin (hu : (box a z).u ≤ 5/4) :
    0 ≤ 3*((box a z).z-2*(box a z).u)*(box a z).u+
      (2*(box a z).z-3*(box a z).u)*(box a z).v := by
  let s := box a z
  have hU : 0 < s.u := w.valid.u
  have hV : 0 < s.v := w.v_positive
  have he : s.e ≤ 7/6 := by change e a ≤ 7/6; linarith only [w.erange.2,w.brange.2]
  change s.u ≤ 5/4 at hu
  rw [z_eq]
  change 0 ≤ 3*(1+s.u-2*s.u)*s.u+(2*(1+s.u)-3*s.u)*s.v
  rcases le_or_gt s.u 1 with hv|hv
  · have h₁ : 0 ≤ 1+s.u-2*s.u := by linarith only [hv]
    have h₂ : 0 ≤ 2*(1+s.u)-3*s.u := by linarith only [hv]
    positivity
  rw [show s.v=3*s.u-2*s.e from rfl]
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2-s.u by linarith only [hu])
  linarith only [h₁,h₂,hu]

theorem stronger (hu : (box a z).u ≤ 5/4) : 1+3*(box a z).z/(box a z).v ≤ a.G₂ z := by
  have hv := w.v_positive
  have hp := w.pt.weight
  have ht := w.pt.t.1
  have hU := w.valid.u
  have hZ := w.zsize
  apply le_trans _ w.pt.G₂_ge
  have he : 3*(1+a.poleWeight z)/a.τ z =
      3*((box a z).z*(1+a.poleWeight z)-2*(box a z).u*a.poleWeight z)/(box a z).v := by
    rw [div_eq_div_iff ht.ne' hv.ne']
    linarith only [w.balance]
  rw [Angular.G₀,he,w.Q]
  field_simp
  linarith only [mul_nonneg hp.le (w.rate_margin hu)]

theorem strongerF (hu : (box a z).u ≤ 5/4) :
    let s := box a z
    ((5*s.y+s.D)*s.u*s.v+2*s.e*s.z*s.y)/(s.y*s.u*s.v) ≤ a.f z := by
  have he := w.stronger hu
  rw [w.pt.profile,w.pt.rate_eq,w.H₀,w.Q]
  dsimp only
  apply le_trans _ (add_le_add_left he _)
  have hz := w.zsize
  have hv := w.v_positive
  have hh := w.valid.y
  have hp := w.valid.u
  field_simp
  rw [v_rule]
  linarith only

theorem weakerF :
    let s := box a z
    (4*s.y*s.u+s.H)/(s.y*s.u) < a.f z := by
  have hu := w.valid.u
  have hy := w.valid.y
  rw [w.pt.profile,←w.rate]
  apply lt_of_eq_of_lt _ (add_lt_add_left w.pt.four _)
  unfold Data.rate
  field_simp

theorem five : 5 ≤ a.f z := by
  have hu := w.valid.u
  have hy := w.valid.y
  have hv := w.v_positive
  have hd : 0 < (box a z).D := w.De.symm ▸ div_pos (by unfold Angular.D; linarith only [w.H,w.side]) a.jPos
  have hz := w.zsize
  have he : 0 < (box a z).e := w.erange.1
  rcases le_or_gt (box a z).u (5/4) with ht|ht
  · apply le_trans _ (w.strongerF ht)
    rw [le_div_iff₀ (mul_pos (mul_pos hy hu) hv)]
    linarith only [mul_pos (mul_pos hd hu) hv,mul_pos (mul_pos he hz) hy]
  apply le_trans _ w.weakerF.le
  rw [le_div_iff₀ (mul_pos hy hu)]
  let s := box a z
  change 5*(s.y*s.u) ≤ 4*s.y*s.u+((4*s.y+s.D)*s.u-s.y*s.z)
  rw [show s.z=1+s.u from z_eq]
  exact le_of_sub_nonneg (by
    change 0 ≤ 4*s.y*s.u+((4*s.y+s.D)*s.u-s.y*(1+s.u))-5*(s.y*s.u)
    have h₁ : 0 < 2*s.u-1 := by change 5/4 < s.u at ht; linarith only [ht]
    linarith only [mul_pos hy h₁,mul_pos hd hu])

end SectorPoint
end FourCycles.Jacobi.Sector
