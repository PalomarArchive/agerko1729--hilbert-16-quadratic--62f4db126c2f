module

public import FourCycles.JacobiUpperChart

@[expose] public section

/-!
# Coverage of the six upper charts

The coordinates b, e, u are respectively the exterior section
divided by the interior section, half the excess of P above
five times the exterior section in these units, and distance
from the section divided by the interior section.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector
open Set

def unit (b e u : ℝ) : Triple ℝ := ⟨1/2,b,e,u⟩

namespace Region

def lo : Region → ℝ
  | .capped | .small | .smallPlus => 1/3
  | .large | .largePlus => 1/2
  | .far => 2/3

def hi : Region → ℝ
  | .small | .smallPlus => 1/2
  | _ => 1

def l (i : Region) (b : ℝ) := match i with
  | .small => 1/3-b/2
  | .large => (1-b)/4
  | .far => 11/12
  | _ => 0

def h (i : Region) (b : ℝ) := match i with
  | .smallPlus => 1/3-b/2
  | .largePlus => (1-b)/4
  | .far => 7/6
  | _ => 7*b/6

def low (i : Region) (e : ℝ) := match i with
  | .far => 5/4
  | _ => 2*e/3

def high (e : ℝ) := (16*e+4)/15

variable (i : Region)

def pair (b e u : ℝ) : Prop :=
  b ∈ Ico i.lo i.hi ∧ e ∈ Ico (i.l b) (i.h b) ∧ u ∈ Ico (i.low e) (high e)

def m (i : Region) (x : ℝ) := match i with
  | .capped => 2+6*x
  | .far => 4+6*x
  | .small | .smallPlus => 2+3*x
  | .large | .largePlus => 3+6*x

def c (i : Region) (n b y : ℝ) := match i with
  | .capped => y*(14*b)
  | .far => 11*n+y*(14*n)
  | .small => (4*n-6*b)+y*(14*b)
  | .smallPlus => y*(4*n-6*b)
  | .large => 3*(n-b)+y*(14*b)
  | .largePlus => y*(3*(n-b))

def k (i : Region) (n e : ℝ) := match i with
  | .far => 75*n
  | _ => 10*e

theorem m_eq (x : ℝ) : i.m x=6*(i.lo+i.hi*x) := by
  cases i <;> unfold m lo hi <;> ring

theorem c_eq (n b y : ℝ) : i.c n (n*b) y=12*n*(i.l b+i.h b*y) := by
  cases i <;> unfold c l h <;> ring

theorem k_eq (n e : ℝ) : i.k n (4*n*e)=60*n*i.low e := by
  cases i <;> unfold k low <;> ring

theorem triple (b e u x y z : ℝ)
    (hx : i.lo+i.hi*x=(1+x)*b) (hy : i.l b+i.h b*y=(1+y)*e)
    (hz : i.low e+high e*z=(1+z)*u) :
    sectionTriple i x y z=(unit b e u).scale (1080*(1+x)*(1+y)*(1+z)) := by
  let n := 6*(1+x)
  let a := 3*(1+y)*n
  let m := 15*(1+z)
  let E := i.c n (i.m x) y
  have hb : i.m x=n*b := by rw [i.m_eq,hx]; unfold n; ring
  have he : E=4*a*e := by unfold E; rw [hb,i.c_eq,hy]; unfold a; ring
  have hu : i.k a E+z*(16*E+16*a)=m*4*a*u := by
    rw [he,i.k_eq]
    unfold high at hz
    unfold m
    linear_combination 60*a*hz
  have ht : sectionTriple i x y z=⟨m*2*a,m*(12*(1+y)*i.m x),m*E,i.k a E+z*(16*E+16*a)⟩ := by
    cases i <;> rfl
  rw [ht,hu,he,hb]
  simp only [unit,Triple.scale,a,n,m]
  congr 1 <;> ring

theorem parameter {l h x : ℝ} (hx : x ∈ Ico l h) :
    ∃ t ≥ (0:ℝ), l+h*t=(1+t)*x := by
  have hp := sub_pos.mpr hx.2
  refine ⟨(x-l)/(h-x),div_nonneg (sub_nonneg.mpr hx.1) hp.le,?_⟩
  field_simp
  ring

theorem strict {y b e : ℝ} (hp : 0 < e) (hy : i.l b+i.h b*y=(1+y)*e) : 0 < witness i y := by
  have h : i.l b=0 → 0 < y^4 := by
    intro hh
    have he : y ≠ 0 := by rintro rfl; simp [hh] at hy; linarith only [hy,hp]
    exact (by decide : Even 4).pow_pos he
  cases i <;> first | exact h rfl | exact zero_lt_one

theorem signs {b e u : ℝ} (hp : 0 < e) (h : i.pair b e u) : Signs (tests i (unit b e u)) := by
  obtain ⟨x,hx,h₁⟩ := parameter h.1
  obtain ⟨y,hy,h₂⟩ := parameter h.2.1
  obtain ⟨z,hz,h₃⟩ := parameter h.2.2
  have ht := Sector.signs i hx hy hz (i.strict hp h₂)
  rw [i.triple _ _ _ _ _ _ h₁ h₂ h₃,tests_scale] at ht
  exact ht.unscale (by positivity)

end Region
end FourCycles.Jacobi.Sector
