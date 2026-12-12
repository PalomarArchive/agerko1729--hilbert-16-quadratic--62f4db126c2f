module

public import FourCycles.JacobiSplit

@[expose] public section

/-!
# Physical second variations

Commuting differentiation with the elapsed clock gives the
inhomogeneous Jacobi equation. Differentiating its determinant fixes
the matching condition for the two Green identities at the turn.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response FourCycles.Flight
open scoped Topology ContDiff

namespace Motion

variable {Y V : Family} {a b : ℝ → ℝ} {q : Plane}

def accelFixed (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => -speedFixed Y V a b w-slope a b (Y w)*fixed Y V a b w

def sourceFixed (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => -accelFixed Y V a b w-slope a b (Y w)*speedFixed Y V a b w
    - (deriv (slope a b) (Y w)/a (Y w))*V w*fixed Y V a b w

def fx (Y V : Family) (a b : ℝ → ℝ) : Family :=
  shift (elapsed Y V a b) (fixed Y V a b) (speedFixed Y V a b)
def fd (Y V : Family) (a b : ℝ → ℝ) : Family :=
  shift (elapsed Y V a b) (speedFixed Y V a b) (accelFixed Y V a b)

namespace Jet

variable (p : Jet Y V a b q) (ha : a (Y q) ≠ 0)
include p ha

theorem slope : ContDiffAt ℝ ω (Motion.slope a b) (Y q) :=
  ((((p.source.div p.coeff ha).derivWithin le_top).div p.coeff ha)).neg

theorem smooth : ContDiffAt ℝ ω (accelFixed Y V a b) q :=
  (p.speed_smooth ha).neg.sub (((p.slope ha).comp q p.evo.position).mul p.fixed_smooth)

theorem smooth_fx : ContDiffAt ℝ ω (fx Y V a b) q :=
  (smooth_D p.fixed_smooth).sub ((p.speed_smooth ha).mul (smooth_D p.clock))

theorem smooth_fd : ContDiffAt ℝ ω (fd Y V a b) q :=
  (smooth_D (p.speed_smooth ha)).sub ((p.smooth ha).mul (smooth_D p.clock))

theorem third : DX (accelFixed Y V a b) q = sourceFixed Y V a b q*DX (elapsed Y V a b) q := by
  have hg := ((p.slope ha).differentiableAt (by simp)).hasDerivAt
  have hh := (derivative_DX (p.speed_smooth ha)).neg.sub
    ((hg.comp q.2 (derivative_DX p.evo.position)).mul (derivative_DX p.fixed_smooth))
  rw [(derivative_DX (p.smooth ha)).unique hh,p.first ha,p.second ha,sourceFixed,accelFixed]
  simp only [Function.comp_apply]
  field_simp
  linear_combination deriv (Motion.slope a b) (Y q)*fixed Y V a b q*p.height

theorem inhomogeneous :
    D (accelFixed Y V a b) q - sourceFixed Y V a b q*D (elapsed Y V a b) q =
      -fd Y V a b q - Motion.slope a b (Y q)*fx Y V a b q
      - (deriv (Motion.slope a b) (Y q)/a (Y q))*(fixed Y V a b q)^2 := by
  have hg := ((p.slope ha).differentiableAt (by simp)).hasDerivAt
  have hh := (derivative_D (p.speed_smooth ha)).neg.sub
    ((hg.comp q.1 (derivative_D p.evo.position)).mul (derivative_D p.fixed_smooth))
  rw [(derivative_D (p.smooth ha)).unique hh,sourceFixed,fd,fx,shift,shift]
  simp only [Function.comp_apply]
  field_simp
  unfold fixed
  ring

theorem fx_deriv : DX (fx Y V a b) q = fd Y V a b q * DX (elapsed Y V a b) q :=
  commute_clock p.clock p.fixed_smooth (p.speed_smooth ha)
    ((p.regular ha).mono fun _ h => h.1.first h.2) (p.second ha)

theorem fd_deriv : DX (fd Y V a b) q =
    (-fd Y V a b q - Motion.slope a b (Y q)*fx Y V a b q
      - (deriv (Motion.slope a b) (Y q)/a (Y q))*(fixed Y V a b q)^2)*DX (elapsed Y V a b) q := by
  unfold fd
  rw [commute_clock p.clock (p.speed_smooth ha) (p.smooth ha)
    ((p.regular ha).mono fun _ h => h.1.second h.2) (p.third ha),p.inhomogeneous ha]
  rfl

theorem fixed_determinant :
    V q*fd Y V a b q-accel Y V a b q*fx Y V a b q =
      -(speedFixed Y V a b q)^2 + accelFixed Y V a b q*fixed Y V a b q := by
  have he : (fun u => V (u,q.2)*speedFixed Y V a b (u,q.2)-accel Y V a b (u,q.2)*fixed Y V a b (u,q.2))
      =ᶠ[𝓝 q.1] fun u => Real.exp (-elapsed Y V a b (u,q.2)) :=
    (continuousAt_id.prodMk continuousAt_const).eventually ((p.regular ha).mono fun _ h => h.1.wronskian h.2)
  have hd := ((derivative_D p.evo.velocity).mul (derivative_D (p.speed_smooth ha))).sub
    ((derivative_D (p.smooth_accel ha)).mul (derivative_D p.fixed_smooth))
  have h := hd.unique ((derivative_D p.clock).neg.exp.congr_of_eventuallyEq he)
  simp only [Pi.neg_apply] at h
  rw [← p.wronskian ha] at h
  have hh := p.accel_var ha
  have hv : D V q = speedFixed Y V a b q + accel Y V a b q*D (elapsed Y V a b) q := by
    unfold speedFixed; ring
  rw [hv] at h
  unfold fd fx shift accelFixed
  linear_combination h + fixed Y V a b q*hh

end Jet

end Motion


namespace Motion

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)

def K (τ : ℝ → ℝ) (E : ℝ) := iteratedDeriv 2 τ E/(deriv τ E)^2

def X (s : ℝ) := eval v (fx v.Y v.V v.a v.b) s/(deriv τ E)^2 - K τ E * column₂ v s
def Xd (s : ℝ) := eval v (fd v.Y v.V v.a v.b) s/(deriv τ E)^2 - K τ E * dc₂ v s

variable (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)
include hv

theorem firstX {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) : HasDerivAt (X v) (Xd v s) s := by
  have p := jet v (Ioo_subset_Icc_self hs)
  have hp := (drag_pos v hs).ne'
  exact ((eval_deriv v hs hv (p.smooth_fx hp) (p.fx_deriv hp)).div_const _).sub
    ((c₂_deriv v hv hs).const_mul (K τ E))

theorem secondX {s : ℝ} (hs : s ∈ Ioo 0 (τ E)) :
    HasDerivAt (Xd v) (-Xd v s-slopeAlong v s*X v s-curvature v s*(column₂ v s)^2) s := by
  have p := jet v (Ioo_subset_Icc_self hs)
  have hp := (drag_pos v hs).ne'
  convert! ((eval_deriv v hs hv (p.smooth_fd hp) (p.fd_deriv hp)).div_const ((deriv τ E)^2)).sub
    ((dc₂_deriv v hv hs).const_mul (K τ E)) using 1
  simp only [X,Xd,column₂,dc₂,slopeAlong,curvature,eval,Function.comp_apply,profile]
  ring

/-- Differentiation by launch energy, twice, followed by the
change to duration as local parameter. -/
def hessian : (columns v hv hd).Hessian (curvature v) (K τ E) where
  X := X v
  Xd := Xd v
  first := fun _ hs => firstX v hv hs
  second := fun _ hs => secondX v hv hs
  determinant := by
    intro s hs
    have p := jet v (Ioo_subset_Icc_self hs)
    have hp := (drag_pos v hs).ne'
    have hw := p.wronskian hp
    have hh := p.fixed_determinant hp
    rw [inverse v (Ioo_subset_Icc_self hs)] at hw
    rw [normalization]
    change (column₁ v s-column₂ v s)*Xd v s - (deriv (column₁ v) s-deriv (column₂ v) s)*X v s =
      -K τ E * (1/deriv τ E)*Real.exp (-s) -
        (deriv (column₂ v) s^2 + column₂ v s*deriv (column₂ v) s + slopeAlong v s*column₂ v s^2)
    rw [difference,(c₁_deriv v hv hs).deriv,(c₂_deriv v hv hs).deriv,dc₁,Pi.add_apply,add_sub_cancel_right]
    simp only [X,Xd,column₂,dc₂,slopeAlong,eval,Function.comp_apply]
    unfold accelFixed at hh
    linear_combination hh/((deriv τ E)^2) - (K τ E/deriv τ E)*hw

end Motion

end FourCycles.Jacobi
