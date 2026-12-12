module

public import FourCycles.DefiniteMiddle
public import FourCycles.StableOpposite

@[expose] public section

/-!
# The middle chart at large tilt

Only the new index h+1 is needed. The second saddle index can be
eliminated from the weights and the lower bound on the new ratio.
-/

open Set
noncomputable section
namespace FourCycles.One.Stable.Node
open Definite
variable {p : Params} {b : Positive.Profile} {m h : ℝ}

def wt (m h : ℝ) := (h*(m+1)+m)/(m*(3+2*h))
def v (m h : ℝ) := (m-2*h)/(m*(3+2*h))
def scale (m h : ℝ) := (h*(m+1)+m)/(m+3)

structure Weights (m h : ℝ) : Prop where
  large : 2 < m
  low : 3 < h*(m+1)
  high : 2*h < m

theorem separation (w : Mix p) (hn : ¬ tilt p) :
    2 < index p ∧ (3*(index p+1)/((2*index p-1)*(index p+3)))^2 < 1+4*p.k*p.C := by
  unfold tilt at hn
  push Not at hn
  obtain ⟨hm,hh⟩ := hn
  refine ⟨hm,?_⟩
  let m := index p
  have h₀ : 0 < m := w.idx
  have h₁ : 0 < 2*m-1 := by linarith
  have hγ : p.γ = (m+2)/(m+3)^2 := by
    rw [←Positive.gamma_eq,Positive.γ,w.frac_index.1]
    change _ = (index p+2)/(index p+3)^2
    have := w.idx
    field_simp
    ring
  rw [Peak.shiftCoeff,hγ] at hh
  have hu : (-p.θ)*m < (m+1)^4*(m-2)/((2*m-1)*(m+3))^2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m+2 by linarith)
    convert! hh using 1
    change _ = (m+2)/(m+3)^2*((m+1)^4*(m-2)/(2*m-1)^2)
    field_simp
  have hc : 1+4*p.k*p.C = 1-4*p.γ + (4/(m+1))*(p.θ*m) := by
    rw [Saddle.theta_eq,w.frac_index.2]
    change 1+4*(m/(m+1))*p.C = 1-4*p.γ+4/(m+1)*((p.C+p.γ/(m/(m+1)))*m)
    field_simp
    ring
  have hv : 1-4*p.γ-4/(m+1)*((m+1)^4*(m-2)/((2*m-1)*(m+3))^2) =
      (3*(m+1)/((2*m-1)*(m+3)))^2 := by
    have : 0 < m*2-1 := by linarith
    rw [hγ]
    field_simp
    ring
  rw [hc,←hv]
  linarith only [mul_lt_mul_of_pos_left hu (show 0 < 4/(m+1) by positivity)]

theorem high_node (w : Mix p) (hn : ¬ tilt p) (d : Direction p) (hq : 1 < d.v.q) (hc : d.v.B < 0) :
    Weights (index p) (d.v.q-1) := by
  let m := index p
  let h := d.v.q-1
  obtain ⟨hm,hs⟩ := separation w hn
  have hm' : 0 < m := w.idx
  have hh : 0 < h := sub_pos.mpr hq
  have hq' : d.v.q = 1+h := by unfold h;ring
  let c := Oblique.c p d.r
  have hpos : 0 < c := d.det
  have hd : 1+4*p.k*p.C = (h*c)^2 := by
    have he : h*c = 2*p.k*d.r-1 := by
      unfold h
      change (d.r/c-1)*c = _
      field_simp
      unfold c Oblique.c Params.k
      ring
    rw [he,←d.root]
    ring
  rw [hd] at hs
  have hl : 0 < (2*m-1)*(m+3) := mul_pos (by linarith) (by linarith)
  have hr : 3*(m+1)/((2*m-1)*(m+3)) < h*c :=
    (sq_lt_sq₀ (by positivity) (mul_pos hh hpos).le).mp hs
  have hu : c*(2*m+(m-1)*h) = m+1 := by
    have he := d.detQ
    rw [hq',w.frac_index.1] at he
    change c*(1+(1-2*(1/(m+1)))*(1+h)) = 1 at he
    field_simp at he
    linarith only [he]
  have hv : 3 < h*(m+1) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*m*c by positivity)
    linarith only [(div_lt_iff₀ hl).mp hr,hu]
  rw [d.B_eq,hq',w.frac_index.1] at hc
  change 2*(1/(m+1))*(1+h)-1-1/(m+1) < 0 at hc
  field_simp at hc
  exact ⟨hm,hv,by linarith only [hc]⟩

namespace Weights
variable (w : Weights m h)
include w

theorem mpos : 0 < m := by linarith [w.large]
theorem hpos : 0 < h := pos_of_mul_pos_left (by linarith [w.low]) (by linarith [w.large] : 0 ≤ m+1)
theorem vpos : 0 < v m h := div_pos (sub_pos.mpr w.high) (mul_pos w.mpos (by linarith [w.hpos]))
theorem lower : 1-h < h*(m*v m h) := by
  have := w.mpos
  have := w.hpos
  unfold v
  field_simp
  linarith only [w.low]

theorem ratio :
    v m h < wt m h ∧ 1 < 4*(wt m h+v m h) ∧
    0 < scale m h ∧ 2*scale m h ≤ m ∧ m*wt m h = scale m h*(1+m*v m h) := by
  have hm := w.mpos
  have hh := w.hpos
  unfold v wt scale
  refine ⟨?_,?_,by positivity,?_,?_⟩ <;> field_simp
  · linarith only [mul_pos hh hm,hh]
  · linarith only [hm,mul_pos hh (sub_pos.mpr w.large)]
  · linarith only [mul_lt_mul_of_pos_right w.high (show 0 < m+1 by linarith)]
  · ring

end Weights

variable {A L E : ℝ}

def poly (m h A L E y : ℝ) := (y-A)*(y+1+wt m h*L)+wt m h*A*E
def offset (m h A L : ℝ) := scale m h*(A-1+v m h*L)

theorem Weights.cross (w : Weights m h) (hA : m < A) (hE : 0 < E)
    (hL : m*A + m*(m+2) + E < L) :
    poly m h A L E (-offset m h A L) < 0 := by
  let u := wt m h
  let b := v m h
  let t := scale m h
  let p := offset m h A L
  have hm := w.mpos
  have hv : 0 < b := w.vpos
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ : b < u ∧ 1 < 4*(u+b) ∧ 0 < t ∧ 2*t ≤ m ∧ m*u=t*(1+m*b) := w.ratio
  have hu := hv.trans h₁
  have ha := hm.trans hA
  have hg : 4*t < m*A := by
    linarith only [h₄,mul_lt_mul_of_pos_left (w.large.trans hA) hm]
  have hh : 8 < m*(m+2) := by nlinarith only [w.large]
  have hgap : (1+m*b)*A < A+p := by
    change _ < A+t*(A-1+b*L)
    have hlt := mul_lt_mul_of_pos_left hL (mul_pos h₃ hv)
    linarith only [hlt,mul_pos (mul_pos h₃ hv) hE,mul_lt_mul_of_pos_right hg (sub_pos.mpr h₁),
      mul_lt_mul_of_pos_right hh (mul_pos h₃ hv),mul_lt_mul_of_pos_right h₂ h₃,congrArg (·*A) h₅]
  have hside : t*E < m*(1-p+u*L) := by
    change _ < m*(1-t*(A-1+b*L)+u*L)
    linarith only [mul_lt_mul_of_pos_left hL h₃,congrArg (·*L) h₅,hm,mul_pos hm h₃,
      mul_pos (mul_pos hm h₃) (by linarith : 0 < m+2)]
  change (-p-A)*(-p+1+u*L)+u*A*E < 0
  apply neg_of_mul_neg_right _ hm.le
  linarith only [congrArg (·*(A*E)) h₅,mul_lt_mul_of_pos_left hside
    (show 0 < A+p from (by positivity : 0 < (1+m*b)*A).trans hgap),
    mul_lt_mul_of_pos_right hgap (mul_pos h₃ hE)]

theorem Weights.roots (w : Weights m h) (hA : m < A) (hE : 0 < E)
    (hL : m*A+m*(m+2)+E < L) :
    ∃ R D, 0 < R ∧ 0 < D ∧ 1-h < h*(R/D) ∧
      poly m h A L E (R-offset m h A L) = 0 ∧ poly m h A L E (-D-offset m h A L) = 0 := by
  let f := poly m h A L E
  let p := offset m h A L
  let u := wt m h
  let b := v m h
  let t := scale m h
  have hm := w.mpos
  have hv : 0 < b := w.vpos
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ : b < u ∧ 1 < 4*(u+b) ∧ 0 < t ∧ 2*t ≤ m ∧ m*u=t*(1+m*b) := w.ratio
  have hu := hv.trans h₁
  have ha := hm.trans hA
  have hg : E < L := by linarith only [hL,mul_pos hm ha,mul_pos hm (by linarith : 0 < m+2)]
  have hpp : 0 < p := mul_pos h₃ (by linarith [w.large,mul_pos hv (hE.trans hg)])
  have hf : f 0 < 0 := by
    change (0-A)*(0+1+u*L)+u*A*E < 0
    linarith only [ha,mul_lt_mul_of_pos_left hg (mul_pos hu ha)]
  have hf' : 0 < f A := by simp only [f,poly,sub_self,zero_mul,zero_add];exact mul_pos (mul_pos hu ha) hE
  have hc : Continuous f := by unfold f poly;fun_prop
  obtain ⟨R,hr,he⟩ := intermediate_value_Icc ha.le hc.continuousOn ⟨hf.le,hf'.le⟩
  let D := R+1-A+u*L
  have hfact (x) : f x = (x-R)*(x+D) := by
    change (R-A)*(R+1+u*L)+u*A*E = 0 at he
    unfold D
    change (x-A)*(x+1+u*L)+u*A*E = _
    linarith only [he]
  have hD : 0 < D-p := by
    have hneg : f (-p) < 0 := w.cross hA hE hL
    rw [hfact] at hneg
    linarith only [pos_of_mul_neg_right hneg (by linarith [hr.1] : -p-R ≤ 0)]
  have hratio : m*b < (R+p)/(D-p) := (lt_div_iff₀ hD).mpr (by
    have he : R+p-m*b*(D-p) = R+m*((u+b)*(A-1)-b*R) := by
      unfold D
      change R+t*(A-1+b*L)-m*b*(R+1-A+u*L-t*(A-1+b*L)) = _
      linear_combination -(A-1+b*L)*h₅
    have hv' := mul_lt_mul_of_pos_right h₁ (show 0 < A-1 by linarith [w.large])
    have hu' : b*R < (u+b)*(A-1) := by
      linarith only [hv',mul_le_mul_of_nonneg_left hr.2 hv.le,mul_lt_mul_of_pos_left (w.large.trans hA) hv]
    linarith only [he,mul_pos hm (sub_pos.mpr hu'),hr.1])
  refine ⟨R+p,D-p,add_pos_of_nonneg_of_pos hr.1 hpp,hD,w.lower.trans (mul_lt_mul_of_pos_left hratio w.hpos),?_,?_⟩
  · change f _ = 0
    rw [show R+p-offset m h A L = R from add_sub_cancel_right _ _,he]
  change f _ = 0
  rw [hfact,show -(D-p)-offset m h A L+D = 0 by unfold p;ring,mul_zero]

end FourCycles.One.Stable.Node
end
