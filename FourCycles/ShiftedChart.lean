module

public import FourCycles.ShiftedExterior
public import FourCycles.SlideArc

@[expose] public section

/-! # Change of scale between physical sections (§7.2) -/

namespace FourCycles.Source.Shift
open Set Filter Saddle Response Perko
open scoped Topology
noncomputable section
variable {p : Params} {b : Positive.Profile} {s x : ℝ}

def rescale (s : ℝ) (z : Plane) : Plane := (s*z.1,z.2/s)

def matrix (s : ℝ) : Mat := ⟨s,0,0,s⁻¹⟩

theorem det (hs : 0 < s) : (matrix s).det=1 := by
  simp [matrix,Mat.det,hs.ne']

theorem apply_matrix (s : ℝ) (z : Plane) : (matrix s).apply z=rescale s z := by
  simp [rescale,matrix,Mat.apply,div_eq_mul_inv,mul_comm]

theorem back_velocity (hs : 0 < s) (z : Plane) :
    (shift p s).back.field.eval (rescale s z) = s • rescale s ((Saddle.chart p).back.field.eval z) := by
  apply Prod.ext <;> dsimp [Field.eval,Chart.back,Chart.field,shift,Saddle.chart,Poly.eval,rescale] <;>
    generalize p.A/(1+2*p.q)=g <;> field_simp; ring

def change (p : Params) {s : ℝ} (hs : 0 < s) :
    Conjugacy (Saddle.chart p).back.field (shift p s).back.field where
  map := (matrix s).affine ((det hs).trans_ne one_ne_zero) 0
  scale := s
  nz := hs.ne'
  df z := ((matrix s).affine_deriv _ 0 z).differentiableAt
  db := (matrix s).affine_symm_diff _ 0
  velocity z := by
    rw [((matrix s).affine_deriv _ 0 z).fderiv]
    change (shift p s).back.field.eval ((matrix s).apply z+0)=s • (matrix s).apply _
    rw [add_zero,apply_matrix,apply_matrix,back_velocity hs]

def rep (p : Params) {s : ℝ} (hs : 0 < s) : (change p hs).AffineRep :=
  ⟨matrix s,0,(det hs).trans_ne one_ne_zero,fun _ => rfl⟩

theorem change_eq (p : Params) (hs : 0 < s) (z : Plane) :
    (change p hs).map z=rescale s z := by
  change (matrix s).apply z+0=_
  rw [add_zero,apply_matrix]

theorem speed_eq (p : Params) (hs : 0 < s) {z : Plane} (hz : 0 < z.2) :
    (side p s).v (rescale s z)=scale p s*(Measure.lower p).v z := by
  unfold Side.v
  change (side p s).weight (z.2/s)*(s*z.1+_/(z.2/s))=_
  rw [weight p s (div_pos hz hs),Measure.weight (s := Measure.lower p) rfl hz]
  rw [show S p (z.2/s)=S p z.2/S p s from Real.div_rpow hz.le hs.le _]
  rw [show (shift p s).back.g=(Saddle.chart p).back.g from rfl]
  have := S_pos p hs
  unfold scale
  field_simp

variable {M τ : ℝ → ℝ} {E a : ℝ}

theorem input (u : (side p s).Data M τ E a) (hp : p.saddleRange) (h : Positive.Represents p b)
    (d : One.SourceBounds p b) (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (ha : a < 1) :
    ∀ t ∈ Ioo 0 (τ E), u.curve.input t < 2/9 := by
  let w := profile u hp h hs ha rfl
  intro t ht
  change w.input t < 2/9
  rw [w.value t ht]
  exact (cap hp h d hd hs (w.Umem ht).1).trans_lt (gamma_small (h.q ▸ b.q_pos)
    (sub_pos.mpr (h.q ▸ b.q_lt))).2

theorem measured (u : (side p s).Data M τ E a) (hp : p.saddleRange) (h : Positive.Represents p b)
    (d : One.SourceBounds p b) (hd : 0 < b.d) (hs : s ∈ Icc 0 p.A) (ha : a < 1) :
    0 < (Slide.path M τ).u E ∧ 0 < Slide.A (τ E) ((Slide.path M τ).z E) :=
  Slide.measured_pos u.arc u.curve rfl rfl rfl (input u hp h d hd hs ha)

end
end FourCycles.Source.Shift
