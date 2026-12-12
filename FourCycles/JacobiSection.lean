module

public import FourCycles.JacobiLift

@[expose] public section

/-!
# Common projected section, §14.1

In both charts the slope deficit is an explicit positive combination
of a cubic and two rational profiles on the exterior. This module
relates the coefficients and motion in the two charts to the
homogeneous coordinates of the exterior certificates.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology BigOperators

namespace Angular

variable (a : Angular)

def D := a.H-a.σ

def cap := if a.σ=1 then 2*a.m/(a.P+2*a.j) else a.m/(a.H+a.m)
def ρ := if a.σ=1 then 2*a.j/a.P else a.j/(a.H-1)

def Z (w : ℝ) := a.j*(1-w)
def N (w : ℝ) := a.m-a.j*w
def Y₀ (w : ℝ) := w*a.N w*(a.P-2*a.m-(a.H-2*a.j)*w)/a.P^2
def Y (w : ℝ) := a.Y₀ w + a.m*(a.Z w)^2*a.N w/(a.j*w) *
  (a.β-a.ν - a.β*a.j*w/a.m + a.V*a.N w/(a.j*w))
def loss (w : ℝ) := a.B*(a.Z w)^2*(a.D-a.j-a.Z w) + a.m*(a.Z w)^2*a.c/(a.j*w) +
  a.m*a.V*(a.Z w)^2*a.N w*(a.j*a.m-(a.H+a.m)*a.j*w)/(a.j*w)^3
def slope (w : ℝ) := gamma a.P - a.loss w

theorem param : a.P = 2*a.D+5*a.σ := by rw [a.h]; unfold D; ring
theorem offset (w : ℝ) : a.N w = a.Z w+a.σ := by unfold N Z; rw [a.mEq]; ring

/-- The explicit coefficient restrictions used in the common
projection. The upper case uses the surviving saddle direction. -/
structure Regular : Prop where
  clip : a.j < 2*a.D/5
  upper : a.σ = -1 → 3 < a.H ∧ 1/3 < a.v ∧ a.v < a.v₀
  lower : a.σ = 1 → 0 < a.k
  cubic : 0 < a.B
  pole : 0 < a.V
  size : a.V < a.ρ*a.c/a.H
  wall : 0 < a.wall

namespace Regular

variable {a} (g : a.Regular) {w : ℝ}
include g

theorem H : 1 < a.H := by
  rcases a.sign with h|h
  · have hh := g.clip
    rw [D,h] at hh
    linarith only [hh,a.jPos]
  · linarith only [(g.upper h).1]

theorem j : a.j < a.H := by
  have hh := g.clip
  unfold D at hh
  rcases a.sign with h|h <;> linarith only [hh,h,g.H]

theorem m : a.m < a.P/5 := by linarith only [a.param,a.mEq,g.clip]

theorem width : 0 < a.k ∧ 0 < a.ρ ∧ a.ρ < 1 ∧ a.j*a.k^2/a.P^2 < (1-a.ρ)*a.ν := by
  have hc := g.clip
  unfold D at hc
  rcases a.sign with h|h
  · rw [ρ,ite_eq_left h]
    rw [h] at hc
    exact ⟨g.lower h,a.lower_width h (g.lower h) hc⟩
  · rw [ρ,ite_eq_right (by linarith only [h])]
    obtain ⟨hh,hl,hr⟩ := g.upper h
    exact a.upper_width h (by linarith) (by ring) (by linarith only [h,hc]) hl hr

theorem domain : ProjectedDomain a.D a.σ a.j a.cap := by
  have hj := a.jPos
  have hm := a.mPos
  have hp := a.pPos
  have hh := g.H
  rcases a.sign with h|h
  · have he : a.P = 2*a.D+5 := by linarith only [a.param,h]
    have hd : 0 < a.D := by linarith only [g.clip,hj]
    have hb := (LogDensity.lower_clip (P := a.P) (j := a.j) (by linarith) hj
      (by linarith only [he,g.clip])).1
    change ProjectedDomain ((a.P-5)/2) 1 a.j (2*(a.j+1)/(a.P+2*a.j)) at hb
    rw [show (a.P-5)/2 = a.D by linarith,←show a.m = a.j+1 by rw [a.mEq,h]] at hb
    rwa [cap,ite_eq_left h,h]
  · have hu := (g.upper h).1
    have hd : 4 < a.D := by unfold D; linarith
    have hw : a.cap ≤ 2/7 := by
      rw [cap,ite_eq_right (by linarith only [h]),div_le_iff₀ (by positivity)]
      linarith only [g.m,a.h,h]
    refine ⟨Or.inr ⟨h,hd,hw⟩,hj,g.clip,?_,by linarith⟩
    rw [cap,ite_eq_right (by linarith only [h])]
    positivity

theorem domainAt (hw : w ∈ Ioo 0 a.cap) : ProjectedDomain a.D a.σ a.j w := by
  have hd := g.domain
  refine ⟨?_,hd.jPos,hd.jBound,hw.1,hw.2.trans hd.wBound⟩
  rcases hd.side with h|h
  · exact Or.inl ⟨h.1,h.2.1,hw.2.le.trans h.2.2⟩
  · exact Or.inr ⟨h.1,h.2.1,hw.2.le.trans h.2.2⟩

omit g in
theorem cut (hw : w ∈ Ioo 0 a.cap) : (a.H+a.m)*w ≤ a.m := by
  have hp := a.pPos
  have hj := a.jPos
  have hh := a.hPos
  have hm := a.mPos
  rcases a.sign with h|h
  · have hu := hw.2
    rw [cap,ite_eq_left h,lt_div_iff₀ (by positivity)] at hu
    have he : a.P+2*a.j = 2*(a.H+a.m)+1 := by linarith only [a.h,h,a.mEq]
    rw [he] at hu
    linarith only [hu,hw.1]
  · have hu := hw.2
    rw [cap,ite_eq_right (by linarith only [h]),lt_div_iff₀ (by positivity)] at hu
    linarith only [hu]

def residues (hw : w ∈ Ioo 0 a.cap) : Residues :=
  a.residues a.ρ w g.j g.m ⟨hw.1,hw.2.trans g.domain.wBound⟩ (cut hw)
    (by have he := g.clip
        unfold D at he
        rcases a.sign with h|h
        · linarith only [g.j,h,a.mEq]
        · linarith only [h,a.mEq,he,(g.upper h).1])
    g.pole g.width.1 ⟨g.width.2.1,g.width.2.2.1⟩ g.wall g.size g.width.2.2.2

theorem margin (hw : w ∈ Ioo 0 a.cap) :
    let l₀ := refSlope a.D a.σ a.j w
    l₀ < 31/128 ∧ a.slope w < l₀ ∧
      a.Y₀ w-a.Y w ≤ w*(l₀-a.slope w)*(1+(25/6)^2*(l₀-a.slope w)) := by
  let r := g.residues hw
  have he : refSlope a.D a.σ a.j w - a.slope w = r.slopeLoss a.D := by
    unfold refSlope
    rw [←a.param]
    have hj := a.jPos
    have hp := a.pPos
    have hh : (1-w)^2*(a.D-2*a.j+a.σ)*(a.D-2*a.j+a.j*w)/a.P^2 =
        a.B₀*(a.Z w)^2*(a.D-a.j-a.Z w) := by
      unfold B₀ Z D
      field_simp
      ring
    rw [hh]
    simp only [r,residues,Angular.residues,Residues.slopeLoss,slope,loss,Z,N,β]
    ring
  have hh := r.slope_bound (D := a.D) g.clip (cut hw)
  rw [←he] at hh
  have hy := r.force_loss hh
  have he' : a.Y w = a.Y₀ w+r.displacement := rfl
  rw [he']
  exact ⟨refSlope_margin (g.domainAt hw),sub_pos.mp (r.shift hh),by
    change -(w*_*(1+(25/6)^2*_)) < _ at hy
    linarith only [hy]⟩

end Regular

end Angular

namespace Profiles.Data

variable (d : Data ℝ) (r z : ℝ)

def rescale : Data ℝ := {d with J := r*d.J, M := r*d.M, R := r*d.R, X := z*d.X, x := z*d.x}

def factor (i : Form) := match i with
  | .cubic => r*z
  | .first => z
  | .third => r^2*z^3

theorem rescale_triple (i : Form) (hz : z ≠ 0) :
    (d.rescale r z).h i =
      ⟨factor r z i*(d.h i).Q,factor r z i/z*(d.h i).dQ,
       factor r z i/z^2*(d.h i).ddQ,(d.h i).e⟩ := by
  cases i <;> simp only [factor,rescale,h,triple,Triple.mk.injEq]
  all_goals refine ⟨?_,?_,?_,True.intro⟩ <;> field_simp <;> ring


theorem rescale_values (i : Form) (hz : z ≠ 0) :
    let c := factor r z i
    let u := values d (d.h i)
    let v := r*z^2*c
    values (d.rescale r z) ((d.rescale r z).h i) =
      ⟨c*u.Q,v*u.A,v^2*u.L,v*u.E,v^2*u.F,r^2*z^3*c*v^2*u.T⟩ := by
  let c := factor r z i
  let a := d.rescale r z
  let t := d.h i
  let s := a.h i
  have hs : s = ⟨c*t.Q,c/z*t.dQ,c/z^2*t.ddQ,t.e⟩ := d.rescale_triple r z i hz
  have hn : a.n = r*z*d.n := by
    simp only [n]
    simp only [a,rescale]
    ring
  have hU : a.U = z*d.U := by
    simp only [U]
    simp only [a,rescale]
    ring
  have he : a.e = r*d.e := by
    simp only [e]
    simp only [a,rescale]
    ring
  have hY : a.Y = r*z*d.Y := by
    simp only [Y,he]
    simp only [a,rescale]
    ring
  have hZ : a.Z = r^2*z^3*d.Z := by
    simp only [Z]
    simp only [a,rescale]
    ring
  have hG : a.G = r^2*z^3*d.G := by
    simp only [G,hU,he]
    simp only [a,rescale]
    ring
  have hb : a.b = r*z^2*d.b := by
    simp only [b,hn]
    simp only [a,rescale]
    ring
  have hdb : a.db = r*z*d.db := by
    simp only [db,hn]
    simp only [a,rescale]
    ring
  have hg : a.g = r*z^2*d.g := by
    simp only [g,hn]
    simp only [a,rescale]
    ring
  have hdg : a.dg = r*z*d.dg := by
    simp only [dg,hn]
    simp only [a,rescale]
    ring
  have hV : a.V s = r*z^2*d.V t := by
    simp only [V,hn,hU,hg]
    rw [hs]
    simp only [a,rescale]
    ring
  have hdV : a.dV s = r*z*d.dV t := by
    simp only [dV,hn,hU,hdg]
    rw [hs]
    simp only [a,rescale]
    ring
  have hA : a.A s = r*z^2*c*d.A t := by
    simp only [A,hU,hb,hV]
    rw [hs]
    field_simp
  have hdA : a.dA s = r*z*c*d.dA t := by
    simp only [dA,hU,hb,hdb,hV,hdV]
    rw [hs]
    field_simp
  have hB : a.B s = r*z^2*c*d.B t := by
    simp only [B,hb]
    rw [hs]
    ring
  have hdB : a.dB s = r*z*c*d.dB t := by
    simp only [dB,hb,hdb]
    rw [hs]
    field_simp
  have hL : a.L s = r^2*z^4*c^2*d.L t := by
    simp only [L,hU,hg,hA,hdA,hB,hdB]
    rw [hs]
    ring

  have hh (m : Data ℝ) (j : Triple ℝ) :
      values m j = ⟨j.Q,m.A j,m.L j,10*m.X*m.n*j.Q-m.A j,2*m.L j-(m.A j)^2,
        (3*m.G*j.Q+20*m.A j*m.Y)*m.L j-12*j.Q*m.Z*(m.A j)^2⟩ := rfl
  let w := r*z^2*c
  let v := values d t
  change values a s = ⟨c*v.Q,w*v.A,w^2*v.L,w*v.E,w^2*v.F,r^2*z^3*c*w^2*v.T⟩
  simp only [v,hh,hA,hL,hn,hZ,hG,hY,w]
  rw [hs]
  simp only [a,rescale,Values.mk.injEq]
  repeat' constructor
  all_goals ring

theorem tests_rescale {r z : ℝ} (hr : 0 < r) (hz : 0 < z) (i : Form)
    (h : Tests (values d (d.h i))) :
    Tests (values (d.rescale r z) ((d.rescale r z).h i)) := by
  rw [rescale_values d r z i hz.ne']
  have hc : 0 < factor r z i := by cases i <;> unfold factor <;> positivity
  exact ⟨mul_pos hc h.Q,mul_pos (by positivity) h.A,mul_pos (by positivity) h.E,
    mul_pos (by positivity) h.F,mul_pos (by positivity) h.T⟩

def unit := d.rescale d.R⁻¹ d.X⁻¹

theorem unit_eq (h : d.Valid) : d.unit = ⟨d.D,d.H,d.P,1,d.j,d.m,1,d.w,d.C,d.k⟩ := by
  have hR := h.R
  have hX := h.x.trans h.X
  simp only [unit,rescale,w,j,m,div_eq_mul_inv,inv_mul_cancel₀ hR.ne',inv_mul_cancel₀ hX.ne']
  simp only [mul_comm]

theorem unit_tests (h : d.Valid) (i : Form) (ht : Tests (values d (d.h i))) :
    Tests (values d.unit (d.unit.h i)) :=
  d.tests_rescale (inv_pos.mpr h.R) (inv_pos.mpr (h.x.trans h.X)) i ht

end Profiles.Data

namespace Angular
open Profiles
variable (a : Angular)

def factorC := if a.σ=1 then a.H*a.P else a.H*(a.H-1)
def factorK : ℝ := if a.σ=1 then 2 else 1
def data (w : ℝ) : Data ℝ := ⟨a.D,a.H,a.P,1,a.j,a.m,1,w,a.factorC,a.factorK⟩

theorem reference (w : ℝ) : (a.data w).ref = refSlope a.D a.σ a.j w := by
  simp only [Data.ref,Data.j,Data.w,data,div_one,refSlope,←a.param]
  unfold D
  ring

theorem baseline (w : ℝ) : (a.data w).Y₀ = a.Y₀ w := by simp [Data.Y₀,Data.j,Data.w,Data.m,data,Y₀,N]

theorem gauge (w : ℝ) (hw : w ≠ 0) (hn : a.N w ≠ 0) :
    (a.data w).gauge = 2 + 1/w + a.D/a.N w := by
  simp only [Data.gauge,Data.g,Data.b,Data.n,data,mul_one]
  change ((1+2*w)*a.N w+a.D*w)/(w*a.N w)=_
  field_simp
  ring

namespace Regular

variable {a} (g : a.Regular) {w : ℝ}
include g

theorem valid (hw : w ∈ Ioo 0 a.cap) : (a.data w).Valid :=
  ⟨a.pPos,zero_lt_one,hw.1,hw.2.trans (g.domain.wBound.trans (show (2:ℝ)/5<1 by norm_num)),by
    simpa only [data,Data.n,mul_one] using (show 0 < a.m-a.j*w from (g.residues hw).nPos)⟩

theorem upper_floor (hs : a.σ = -1) : a.P/(a.H+3) < a.m := by
  have h := (g.upper hs).2.1.trans (g.upper hs).2.2
  rw [v₀,lt_div_iff₀ (mul_pos a.pPos a.jPos)] at h
  have hj : a.j = a.m+1 := by linarith only [hs,a.mEq]
  have hp : a.P = 2*a.H-3 := by linarith only [hs,a.h]
  rw [hj,hp] at h
  rw [div_lt_iff₀ (by linarith [a.hPos]),hp]
  linarith only [h]

theorem representative (hw : w ∈ Ioo 0 a.cap) : ∃ s t u r,
    0 < t ∧ 0 < u ∧ 0 < r ∧ (chart s t u r).unit = a.data w := by
  rcases a.sign with h|h
  · have hm : a.m = a.j+1 := by rw [a.mEq,h]
    have hp : a.P = 2*a.D+5 := by linarith only [a.param,h]
    have hh : a.H = a.D+1 := by unfold D; linarith only [h]
    have ht : 0 < a.D := by linarith only [g.clip,a.jPos]
    rw [cap,ite_eq_left h,hm,hp] at hw
    obtain ⟨u,r,hu,hr,hj,he⟩ := Profiles.lower ht ⟨a.jPos,g.clip⟩ hw
    let d := chart .lower a.D u r
    have hv := Profiles.valid .lower ht hu hr
    have hn : d.m = a.m := by
      rw [hm,←hj]
      simp only [d,Data.j,Data.m,chart]
      field_simp
    refine ⟨.lower,a.D,u,r,ht,hu,hr,?_⟩
    change d.unit = _
    change d.w = w at he
    change d.j = a.j at hj
    rw [d.unit_eq hv,he,hj,hn]
    simp only [data,d,chart,factorC,factorK,ite_eq_left h,hh,hp]
  · let x := a.H-1
    have ha : 2 < x := by unfold x; linarith only [(g.upper h).1]
    have ht := sub_pos.mpr ha
    have hm : a.j = a.m+1 := by linarith only [a.mEq,h]
    have hp : a.P = 2*x-1 := by unfold x; linarith only [a.h,h]
    have hh : a.H = x+1 := by unfold x; ring
    have hd : a.D = x+2 := by unfold D x; linarith only [h]
    have hi : a.σ ≠ 1 := by linarith only [h]
    have hb : a.m ∈ Ioo ((2*x-1)/(x+4)) ((2*x-1)/5) := by
      rw [←hp,show x+4 = a.H+3 by unfold x; ring]
      exact ⟨g.upper_floor h,g.m⟩
    rw [cap,ite_eq_right hi,hh] at hw
    obtain ⟨u,r,hu,hr,hj,he⟩ := Profiles.upper ha hb hw
    let d := chart .upper (x-2) u r
    have hv := Profiles.valid .upper ht hu hr
    have hn : d.j = a.j := by
      rw [hm,←hj]
      simp only [d,Data.j,Data.m,chart,sub_add_cancel]
      have hx : 0 < x := by linarith
      field_simp
    refine ⟨.upper,x-2,u,r,ht,hu,hr,?_⟩
    change d.unit = _
    change d.w = w at he
    change d.m = a.m at hj
    rw [d.unit_eq hv,he,hj,hn]
    simp only [data,d,chart,sub_add_cancel,factorC,factorK,ite_eq_right hi,hd,hp,hh,add_sub_cancel_right]

theorem tests (hw : w ∈ Ioo 0 a.cap) (i : Form) :
    Tests (values (a.data w) ((a.data w).h i)) := by
  obtain ⟨s,t,u,r,ht,hu,hr,he⟩ := g.representative hw
  rw [←he]
  exact (chart s t u r).unit_tests (Profiles.valid s ht hu hr) i (positive s i ht hu hr)

end Regular

end Angular

namespace Angular

open Profiles

variable (a : Angular)

def coeff : Fin 3 → ℝ :=
  ![a.B*a.j^2,a.m*(a.j*a.c-a.factorC*a.V/a.factorK),a.m*a.V/a.factorK]

theorem k_pos : 0 < a.factorK := by unfold factorK; split <;> norm_num

theorem blend_eq {w : ℝ} (hw : w ≠ 0) :
    ∑ i, a.coeff i * (a.data 0).profileAt (which i) w = a.loss w := by
  have hj := a.jPos
  have hk := a.k_pos
  simp only [Fin.sum_univ_three,coeff,which,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Data.profileAt,data,Data.q₀,Data.q₁,Data.q₂,loss,Z,N]
  field_simp
  ring

namespace Regular

variable {a} (g : a.Regular)
include g

theorem C_pos : 0 < a.factorC := by
  have := g.H
  have := a.pPos
  unfold factorC
  split <;> positivity

theorem balance : a.factorC*a.ρ = a.j*a.factorK*a.H := by
  have hp := a.pPos
  have hh := sub_pos.mpr g.H
  simp only [factorC,factorK,ρ]
  split <;> field_simp

theorem positive (j : Fin 3) : 0 < a.coeff j := by
  have hc := g.C_pos
  have hk := a.k_pos
  have hj := a.jPos
  have hh := a.hPos
  have hm := a.mPos
  have hb := g.cubic
  have hv := g.pole
  fin_cases j
  · exact mul_pos hb (sq_pos_of_pos hj)
  · apply mul_pos hm
    apply sub_pos.mpr
    apply (div_lt_iff₀ hk).mpr
    have he := mul_lt_mul_of_pos_left ((lt_div_iff₀ hh).mp g.size) hc
    rw [←mul_assoc,←mul_assoc,g.balance] at he
    apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [he]
  · exact div_pos (mul_pos hm hv) hk

def path (w A : ℝ → ℝ) : Path :=
  ⟨a.data 0,w,A,a.coeff,fun j => (g.positive j).le,0,g.positive 0⟩

variable {w A : ℝ → ℝ} {y : ℝ}

theorem path_derivs (hw : w y ∈ Ioo 0 a.cap) (ha : 0 < A y)
    (hd : HasDerivAt w ((1-w y)/A y) y) (he : HasDerivAt A (2+1/w y+a.D/a.N (w y)) y) :
    (g.path w A).Regular y := by
  have hn : 0 < a.N (w y) := (g.residues hw).nPos
  rw [← a.gauge _ hw.1.ne' hn.ne'] at he
  exact ⟨g.valid hw,g.tests hw,ha,he,hd⟩

theorem path_loss (hw : w y ≠ 0) : (g.path w A).loss y = a.loss (w y) := a.blend_eq hw

variable {tE tEE σ x : ℝ} {e : SingularFlight tE tEE} (b : RootData e σ x)

def exterior (hw : w b.y ∈ Ioo 0 a.cap) (hr : (g.path w A).Regular b.y)
    (hd : b.d =ᶠ[𝓝 b.y] (g.path w A).blend.d) (hl : b.l = a.slope (w b.y))
    (hy : b.W/A b.y = a.Y (w b.y)) (hp : 0 < b.W) : b.ExteriorBounds := by
  obtain ⟨hm,hs,ht⟩ := g.margin hw
  let t := g.path w A
  have he : t.cut b.y = a.data (w b.y) := rfl
  have hc : (t.cut b.y).w = w b.y := by rw [he]; exact div_one _
  apply Path.exterior b t hr hd
  · rwa [he,a.reference]
  · rwa [he,a.reference,hl]
  · exact div_pos hp hr.density
  · change (t.cut b.y).Y₀-b.W/A b.y ≤ _
    rwa [hc,he,a.reference,a.baseline,hl,hy]

end Regular

end Angular

end FourCycles.Jacobi
