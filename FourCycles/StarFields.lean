module

public import FourCycles.Barriers

@[expose] public section

/-! # Four auxiliary rational fields, including their exact affine charts -/

namespace FourCycles.Barriers
noncomputable section

/-- Five parameters of a rational example and the scale K for the second axis. -/
structure Mark where
  q : ℝ
  p : ℝ
  β : ℝ
  θ : ℝ
  shift : ℝ
  K : ℝ

namespace Mark

def ε : ℝ := 1/10^28
def f (k p : ℝ) : ℝ := (1-p)*(k-p)/k

def stable : Mark :=
  ⟨99/100, 43/100, 1/1000, 1/1000 * (f (1/100) (43/100) + ε^2), -ε^6, 8⟩

def strict : Mark := ⟨2/3, 1/2, 0, -8/147, ε^2, 2⟩

def middle : Mark :=
  let p := 2*(1+1/100)/5 - ε^2
  ⟨99/100, p, 1/1000, 1/1000 * (f (1/100) p - ε^6), ε^12, 8⟩

def last : Mark :=
  let p := 2*(1+4/5)/5 + ε^2
  ⟨1/5, p, (1/100)/(f (4/5) p + ε^6), 1/100, -ε^12, 4⟩

variable (M : Mark)

def A : ℝ := M.p/(1-M.p)
def m : ℝ := M.A + M.shift
def C : ℝ := M.θ - M.q*(1+M.q)/((1-M.q)*(1+2*M.q)^2)
def g : ℝ := M.A/(1+2*M.q)
def R₀ (y : ℝ) : ℝ := M.q*(M.g/y)^2 - (1-M.A+y)*M.g/y + M.C*y^2
def e : ℝ := (M.R₀ (-1) - M.R₀ M.m - (1+M.A)*M.β)/(1+M.m)
def j : ℝ := -M.R₀ M.m - M.e*M.m
def params : Params := ⟨M.q, M.C, M.A, M.e, M.j⟩

def x : ℝ := -M.g/M.m
def a : ℝ := 2*M.q*M.x + 1 - M.A + M.m
def b : ℝ := M.x + 2*M.C*M.m + M.e
def ν : ℝ := (M.a+M.x)/2
def d : ℝ := (M.ν-M.x)/M.m
def T : ℝ := M.K/M.m

/-- Inverse of the change to (u,w) where w = v/K. -/
def point (u w : ℝ) : Plane := (M.x + M.d*u + M.T*w, M.m+u)

/-- All coefficients of the transformed velocity (in original time).
In particular both diagonal entries equal half the trace. -/
def Realizes (F : Jet) : Prop :=
  0 < M.m ∧ 0 < M.K ∧
  (F.nu:ℝ) / F.D = M.ν ∧ (F.k:ℝ)/F.D = M.K ∧
  -(F.B:ℝ)/F.D = (M.a*M.d+M.b-M.d*M.ν)/M.T ∧
  (F.U₀:ℝ)/F.D = M.d ∧ (F.U₁:ℝ)/F.D = M.T ∧
  (F.V₀:ℝ)/F.D = (M.q*M.d^2 + M.d + M.C - M.d^2)/M.T ∧
  (F.V₁:ℝ)/F.D = 2*M.q*M.d + 1-M.d ∧
  (F.V₂:ℝ)/F.D = M.q*M.T ∧ F.U₂ = 0

theorem mark_zero (hm : M.m ≠ 0) : M.params.field.eval (M.x, M.m) = (0,0) := by
  rw [Params.field_eval]
  change (M.q*M.x^2 + (1-M.A+M.m)*M.x + M.C*M.m^2 + M.e*M.m + M.j, M.x*M.m+M.g) = _
  apply Prod.ext
  · unfold j R₀ x
    dsimp only
    ring
  · simp [x, hm]

theorem field_at_point (u w : ℝ) (hm : M.m ≠ 0) :
    M.params.field.eval (M.point u w) =
      (M.a*(M.d*u+M.T*w) + M.b*u + M.q*(M.d*u+M.T*w)^2 + (M.d*u+M.T*w)*u + M.C*u^2,
       M.ν*u+M.K*w + M.d*u^2 + M.T*u*w) := by
  have hz := M.mark_zero hm
  rw [Params.field_eval] at hz ⊢
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  have hd : M.d*M.m = M.ν - M.x := div_mul_cancel₀ _ hm
  have hT : M.T*M.m = M.K := div_mul_cancel₀ _ hm
  simp only [point, params] at h1 h2 ⊢
  apply Prod.ext
  · simp only [a,b]
    linear_combination h1
  · dsimp only
    linear_combination h2 + u * hd + w * hT

/-- The affine coordinate transformation carries the dynamics of F/D
to the quadratic field specified by these parameters. -/
theorem velocities (F : Jet) (hf : M.Realizes F) (u w : ℝ) :
    M.params.field.eval (M.point u w) =
      (M.d*(F.velU u w/F.D)+M.T*(F.velW u w/F.D), F.velU u w/F.D) := by
  obtain ⟨hm,hK,hn,hk,hb,h₀,h₁,v₀,v₁,v₂,h₂⟩ := hf
  have hT : M.T ≠ 0 := (div_pos hK hm).ne'
  have hu : F.velU u w/F.D = M.ν*u+M.K*w+M.d*u^2+M.T*u*w := by
    rw [← hn, ← hk, ← h₀, ← h₁, Jet.velU, Jet.U, h₂, Int.cast_zero]
    ring
  have hw : F.velW u w/F.D =
      -(F.B:ℝ)/F.D*u + (F.nu:ℝ)/F.D*w + (F.V₀:ℝ)/F.D*u^2 +
        (F.V₁:ℝ)/F.D*u*w + (F.V₂:ℝ)/F.D*w^2 := by
    simp only [Jet.velW, Jet.V]
    ring
  have hh : M.d*M.K = M.T*(M.a-M.ν) := by unfold d T ν; ring
  rw [M.field_at_point u w hm.ne', hu, hw, hb, hn, v₀,v₁,v₂]
  refine Prod.ext ?_ rfl
  dsimp only
  field_simp
  linear_combination -w * hh
end Mark
end
end FourCycles.Barriers
