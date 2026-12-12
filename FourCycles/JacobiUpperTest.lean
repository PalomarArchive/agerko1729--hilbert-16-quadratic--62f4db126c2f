module

public import FourCycles.JacobiUpperFit

@[expose] public section

/-!
# Upper discriminant from the six scalar signs

The variable x=f/g-1 accounts for the surplus of the true
curvature rate over its lower bound. Three strict coefficient
signs prove the discriminant for all x ≥ 0.
-/

noncomputable section
namespace FourCycles.Jacobi.Sector

namespace Data
variable (s : Data ℝ)

structure Valid : Prop where
  normed : s.n=1
  u : 0 < s.u
  p : 0 < s.p
  h : 0 < s.h
  y : 0 < s.y
  edge : s.r < s.h

def rate := s.H/(s.y*s.u)
def deriv := s.Hp/(s.y*s.u)^2
def baseline := s.D*(s.h-4*s.r)/25-s.t*s.z^2*s.d
def force := s.u*s.y*(3*s.b+2*s.e+s.t*s.u)
def reserve := s.u*s.y*(s.h-s.r)
def coefficient (α g : ℝ) := α*g*s.y/(5*s.h)*(s.h+s.b/s.u)-s.d

end Data

namespace Trial
variable (t : Trial ℝ) (s : Data ℝ)

structure Valid : Prop where
  B : 1 < t.B
  G : 0 < t.G
  T : 0 < t.T
  C : 0 < t.C

def α := 1/t.B
def g := t.G/(s.y*s.u*t.T)
def β := t.c/t.C
def base := s.baseline+t.α*t.g s*s.force/5+t.β*s.z^2*s.coefficient t.α (t.g s)
def slope := t.α*t.g s*s.reserve/5

end Trial

namespace Score
variable (v : Score ℝ)

def amount (x : ℝ) := v.J+v.M*x
def quad (x : ℝ) := v.F₀+v.F₁*x+v.F₂*x^2

theorem cubic (t : Trial ℝ) (x : ℝ) :
    4*t.B*v.amount x*v.quad x-v.L*(1+x)^2 =
      (values t v).c₀+(values t v).c₁*x+(values t v).c₂*x^2+4*t.B*v.M*v.F₂*x^3 := by
  simp only [amount,quad,values]
  ring

end Score

namespace Test
variable {i : Region} {s : Data ℝ} {t : Trial ℝ}

structure Certificate (i : Region) (s : Data ℝ) (t : Trial ℝ) : Prop where
  S : s.Valid
  T : t.Valid
  signs : Signs (values t (score i s t))

namespace Certificate
variable (h : Certificate i s t)
include h

theorem B : 0 < t.B := zero_lt_one.trans h.T.B
theorem α : t.α ∈ Set.Ioo 0 1 := ⟨one_div_pos.mpr h.B,(div_lt_one h.B).mpr h.T.B⟩
theorem g : 0 < t.g s := div_pos h.T.G (mul_pos (mul_pos h.S.y h.S.u) h.T.T)
theorem scale : 0 < (score i s t).W := by
  obtain ⟨hn,hu,hp,hH,hy,he⟩ := h.S
  obtain ⟨hB,hG,hT,hC⟩ := h.T
  simp only [score,hn]
  positivity

theorem coefficient : 0 < s.coefficient t.α (t.g s) := by
  obtain ⟨hn,hu,hp,hH,hy,he⟩ := h.S
  obtain ⟨hB,hG,hT,hC⟩ := h.T
  have he : (score i s t).K = (5*t.B*s.h*s.u^2*t.T)*s.coefficient t.α (t.g s) := by
    simp only [score,hn,Data.coefficient,Trial.α,Trial.g]
    field_simp
  have hk : 0 < (score i s t).K := h.signs.K
  exact pos_of_mul_pos_right (he ▸ hk) (by positivity)

theorem J : (score i s t).J = 25*(score i s t).W*t.base s/s.p^2 := by
  obtain ⟨hn,hu,hp,hH,hy,he⟩ := h.S
  obtain ⟨hB,hG,hT,hC⟩ := h.T
  simp only [score,hn,Trial.base,Data.baseline,Data.force,Data.coefficient,Trial.α,Trial.g,Trial.β]
  field_simp
  ring

theorem M : (score i s t).M = 25*(score i s t).W*t.slope s/s.p^2 := by
  obtain ⟨hn,hu,hp,hH,hy,he⟩ := h.S
  obtain ⟨hB,hG,hT,hC⟩ := h.T
  simp only [score,hn,Trial.slope,Data.reserve,Trial.α,Trial.g]
  field_simp
  ring

theorem quad (x : ℝ) :
    (score i s t).quad x = t.B*t.G^2*((7-t.α)*(1+x)^2-
     5*((2+3*s.rate)*t.g s*(1+x)-s.rate^2-2*s.rate-2+s.deriv)/(t.g s)^2) := by
  obtain ⟨hn,hu,hp,hH,hy,he⟩ := h.S
  obtain ⟨hB,hG,hT,hC⟩ := h.T
  simp only [Score.quad,score,hn,Trial.α,Trial.g,Data.rate,Data.deriv]
  field_simp
  ring

theorem product {x : ℝ} (hx : 0 ≤ x) :
    let v := score i s t
    0 < v.amount x ∧ v.L*(1+x)^2 < 4*t.B*v.amount x*v.quad x := by
  let v := score i s t
  have hb := h.B
  have hg := h.T.G
  have h₂ : 0 < v.F₂ := by
    have he : 0 < 7*t.B-s.n := by linarith only [h.T.B,h.S.normed]
    exact mul_pos he (sq_pos_of_pos hg)
  have hm : 0 < v.M := by
    have hu := h.S.u
    have hc := h.T.C
    have hh := h.S.h
    have he := sub_pos.mpr h.S.edge
    simp only [v,score,h.S.normed]
    positivity
  refine ⟨add_pos_of_pos_of_nonneg h.signs.J (mul_nonneg hm.le hx),?_⟩
  have h₀ : 0 < (values t v).c₀ := h.signs.c₀
  have h₁ : 0 < (values t v).c₁ := h.signs.c₁
  have h₃ : 0 < (values t v).c₂ := h.signs.c₂
  change v.L*(1+x)^2 < 4*t.B*v.amount x*v.quad x
  rw [←sub_pos,v.cubic]
  positivity

theorem discriminant {Y lam f S : ℝ} (hf : t.g s ≤ f)
    (shape : -5*((2+3*s.rate)*f-s.rate^2-2*s.rate-2+s.deriv) ≤ f^2*(S-6))
    (base : t.base s < s.p^2*(lam-6/25+t.α*t.g s*Y/5))
    (reserve : s.reserve ≤ s.p^2*Y) :
    0 < S+1-t.α ∧ (1+3*t.α)^2/100 < (lam-6/25+t.α*f*Y/5)*(S+1-t.α) := by
  let v := score i s t
  let x := f/t.g s-1
  have hg := h.g
  have hG := h.T.G
  have hb := h.B
  have ha := h.α.1
  have hp := h.S.p
  have hW : 0 < v.W := h.scale
  have hx : 0 ≤ x := sub_nonneg.mpr ((one_le_div hg).mpr hf)
  have hxp := add_pos_of_pos_of_nonneg zero_lt_one hx
  have he : f = t.g s*(1+x) := by unfold x; field_simp; ring
  obtain ⟨hs,ht⟩ := h.product hx
  change 0 < v.amount x at hs
  change v.L*(1+x)^2 < 4*t.B*v.amount x*v.quad x at ht
  have hu : v.amount x < 25*v.W*(lam-6/25+t.α*f*Y/5) := by
    have h₁ := mul_le_mul_of_nonneg_left reserve (mul_nonneg (mul_pos ha hg).le hx)
    have h₂ : t.base s + t.slope s*x < s.p^2*(lam-6/25+t.α*f*Y/5) := by
      rw [he,Trial.slope]
      linarith only [base,h₁]
    have hv : v.amount x = 25*v.W*(t.base s+t.slope s*x)/s.p^2 := by
      unfold Score.amount v
      rw [h.J,h.M]
      ring
    rw [hv,div_lt_iff₀ (sq_pos_of_pos hp)]
    linarith only [mul_lt_mul_of_pos_left h₂ hW]
  have hq : v.quad x ≤ t.B*t.G^2*(1+x)^2*(S+1-t.α) := by
    have hv : (7-t.α)*(1+x)^2-5*((2+3*s.rate)*t.g s*(1+x)-s.rate^2-2*s.rate-2+s.deriv)/(t.g s)^2
        ≤ (1+x)^2*(S+1-t.α) := by
      rw [he] at shape
      field_simp
      linarith only [shape]
    exact (h.quad x).trans_le (by linarith only [mul_le_mul_of_nonneg_left hv (mul_nonneg hb.le (sq_nonneg t.G))])
  have hL : v.L=(t.B+3)^2*v.W*t.G^2 := by
    change (t.B+3*s.n)^2*v.W*t.G^2=_
    rw [h.S.normed,mul_one]
  have hQ : 0 < v.quad x := pos_of_mul_pos_right
    ((show 0 ≤ v.L*(1+x)^2 by rw [hL]; positivity).trans_lt ht) (by positivity)
  refine ⟨pos_of_mul_pos_right (hQ.trans_le hq) (by positivity),?_⟩
  have hm := mul_lt_mul_of_pos_left (mul_lt_mul hu hq hQ (hs.trans hu).le) hb
  have hv : 0 < 100*t.B^2*v.W*t.G^2*(1+x)^2 := by positivity
  apply lt_of_mul_lt_mul_left _ hv.le
  have hn : 100*t.B^2*v.W*t.G^2*(1+x)^2*((1+3*t.α)^2/100) = v.L*(1+x)^2 := by
    rw [hL,Trial.α]
    field_simp
  rw [hn]
  linarith only [ht,hm]

end Certificate
end Test
end FourCycles.Jacobi.Sector
