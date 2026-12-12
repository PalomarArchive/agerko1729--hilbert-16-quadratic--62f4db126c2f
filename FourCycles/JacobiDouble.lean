module

public import FourCycles.JacobiSection
public import FourCycles.NodeFlights

@[expose] public section

/-!
# Projected height, force and slope from the field, Lemma 14.1

The common ordinate is `Z/(Z+σ)`. In the lower normalization
the chart ordinate is larger by the constant factor `K`.
All density factors in this module refer to the physical energy
and time of the respective chart.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

/-- The common coefficient identifications with the physical
mixed-term normalization. -/
structure Frame (a : Angular) (p : DoubleParams) where
  regular : p.regular
  q : p.q = a.Q
  L : p.L = a.H*a.S
  lower : a.σ = 1 → p.K = a.m/a.j ∧ a.B = a.j*p.V ∧ a.V = a.j*p.U
  upper : a.σ = -1 → p.K = a.j/a.m ∧ a.B = a.m*p.U ∧ a.V = a.m*p.V

namespace Angular

variable (a : Angular)

def scale := if a.σ=1 then a.m/a.j else 1
def ordinate (w : ℝ) := a.scale*a.Z w/a.N w
def middle := a.scale*a.j/a.m
def density (p : DoubleParams) (w : ℝ) := w*p.S (a.ordinate w)/(a.m*a.j*(1-w)^2*a.N w)
def height (p : DoubleParams) (w : ℝ) := -a.σ*(p.F (a.ordinate w)-p.F a.middle)

theorem unit : a.σ^2 = 1 := by rcases a.sign with h|h <;> rw [h] <;> norm_num

theorem scale_pos : 0 < a.scale := by
  have hj := a.jPos
  have hm := a.mPos
  unfold scale
  split <;> positivity

theorem launch : a.ordinate 0 = a.middle := by simp [ordinate,middle,Z,N]

theorem origin (p : DoubleParams) : a.height p 0 = 0 := by simp [height,a.launch]

variable {w : ℝ}

theorem ordinate_pos (hw : w < 1) (hn : 0 < a.N w) : 0 < a.ordinate w :=
  div_pos (mul_pos a.scale_pos (mul_pos a.jPos (sub_pos.mpr hw))) hn

theorem ordinate_deriv (hn : a.N w ≠ 0) :
    HasDerivAt a.ordinate (-a.scale*a.σ*a.j/(a.N w)^2) w := by
  have hx := hasDerivAt_id' w
  have hN := (hx.const_mul a.j).const_sub a.m
  have hZ := ((hx.const_sub 1).const_mul a.j).const_mul a.scale
  convert! hZ.div hN hn using 1
  unfold N
  rw [a.mEq]
  ring

end Angular

namespace Frame

variable {a : Angular} {p : DoubleParams} (f : Frame a p) {w : ℝ}
include f

theorem denominator : 1+2*p.q = a.σ*a.P := by
  rw [f.q,Angular.Q,a.h]
  linear_combination -3*a.unit

theorem gamma_eq : p.γ = gamma a.P := by
  have hp := a.pPos
  rw [DoubleParams.γ,f.denominator,mul_pow,a.unit,one_mul]
  unfold gamma
  field_simp
  rw [f.q,Angular.Q,a.h]
  rcases a.sign with h|h <;> rw [h] <;> ring

theorem C : p.C = a.σ*(gamma a.P/a.H-a.S) := by
  have he : (1-p.q)*p.C+p.γ = a.H*a.S := f.L
  have hh := a.hPos
  rw [f.gamma_eq,f.q,Angular.Q] at he
  rcases a.sign with h|h <;> rw [h] at he ⊢ <;> field_simp <;> linarith only [he]

theorem lower_row (hs : a.σ=1) (hn : a.N w ≠ 0) :
    a.ordinate w-1 = -w/a.N w ∧ a.ordinate w-p.K = -a.m/(a.j*a.N w) := by
  have hj := a.jPos
  rw [Angular.ordinate,Angular.scale,ite_eq_left hs,(f.lower hs).1]
  constructor <;> field_simp <;> unfold Angular.Z Angular.N <;> rw [a.mEq,hs] <;> ring

theorem upper_row (hs : a.σ= -1) (hn : a.N w ≠ 0) :
    a.ordinate w-1 = 1/a.N w ∧ a.ordinate w-p.K = a.j*w/(a.m*a.N w) := by
  have hm := a.mPos
  rw [Angular.ordinate,Angular.scale,ite_eq_right (by linarith only [hs]),(f.upper hs).1]
  constructor <;> field_simp <;> unfold Angular.Z Angular.N <;> rw [a.mEq,hs] <;> ring

theorem damping (hn : a.N w ≠ 0) :
    p.A (a.ordinate w) = a.scale^2*a.j*w/(a.m*(a.N w)^2) := by
  have hm := a.mPos
  have hj := a.jPos
  unfold DoubleParams.A
  rcases a.sign with h|h
  · rw [(f.lower_row h hn).1,(f.lower_row h hn).2,Angular.scale,ite_eq_left h]
    field_simp
  · rw [(f.upper_row h hn).1,(f.upper_row h hn).2,Angular.scale,ite_eq_right (by linarith only [h])]
    field_simp

theorem factor (hw : w ≠ 0) (hn : a.N w ≠ 0) :
    (a.ordinate w)^2 / p.A (a.ordinate w) = a.m*(a.Z w)^2/(a.j*w) := by
  have hs := a.scale_pos
  have hm := a.mPos
  have hj := a.jPos
  rw [f.damping hn,Angular.ordinate]
  field_simp

theorem bracket (hw : w ≠ 0) (hn : a.N w ≠ 0) :
    p.B (a.ordinate w) = a.B*a.j*w/a.m*(a.D-a.j-a.Z w) + a.c +
      a.V*a.N w*(a.j*a.m-(a.H+a.m)*a.j*w)/(a.j*w)^2 := by
  have hm := a.mPos
  have hj := a.jPos
  unfold DoubleParams.B DoubleParams.b DoubleParams.k Angular.c Angular.D
  rw [f.L,f.q,Angular.Q]
  rcases a.sign with h|h
  · obtain ⟨hk,hB,hV⟩ := f.lower h
    rw [(f.lower_row h hn).1,(f.lower_row h hn).2,Angular.ordinate,Angular.scale,ite_eq_left h,hk,hB,hV,h]
    field_simp
    unfold Angular.N Angular.Z
    rw [a.mEq,h]
    ring
  · obtain ⟨hk,hB,hV⟩ := f.upper h
    rw [(f.upper_row h hn).1,(f.upper_row h hn).2,Angular.ordinate,Angular.scale,ite_eq_right (by linarith only [h]),
      hk,hB,hV,h]
    field_simp
    unfold Angular.N Angular.Z
    rw [a.mEq,h]
    ring

theorem slope (hw : w ≠ 0) (hn : a.N w ≠ 0) :
    p.slope (a.ordinate w) = a.slope w := by
  have hj := a.jPos
  have hm := a.mPos
  rw [DoubleParams.slope,f.factor hw hn,f.bracket hw hn,f.gamma_eq,Angular.slope,Angular.loss]
  field_simp

theorem density (hw : w < 1) (hn : 0 < a.N w) :
    a.density p w = p.Fd (a.ordinate w)*a.ordinate w/a.N w := by
  have hm := a.mPos
  have hs := a.scale_pos
  have hj := a.jPos
  have hu := sub_pos.mpr hw
  rw [DoubleParams.Fd,f.damping hn.ne']
  unfold Angular.density Angular.ordinate Angular.Z
  field_simp

theorem height_deriv (hw : w < 1) (hn : 0 < a.N w) :
    HasDerivAt (a.height p) (a.density p w/(1-w)) w := by
  have hu := sub_pos.mpr hw
  have hh := (p.F_deriv f.regular (a.ordinate_pos hw hn)).comp w (a.ordinate_deriv hn.ne')
  apply ((hh.sub_const (p.F a.middle)).const_mul (-a.σ)).congr_deriv
  rw [f.density hw hn]
  generalize p.Fd (a.ordinate w) = z
  unfold Angular.ordinate Angular.Z
  field_simp
  rw [a.unit]
  ring

theorem speed (hw : w < 1) (hn : 0 < a.N w) :
    HasDerivAt (p.S ∘ a.ordinate) (p.S (a.ordinate w)*a.H/((1-w)*a.N w)) w := by
  have hu := sub_pos.mpr hw
  have hs := a.scale_pos
  have hj := a.jPos
  apply ((p.S_deriv (a.ordinate_pos hw hn)).comp w (a.ordinate_deriv hn.ne')).congr_deriv
  generalize p.S (a.ordinate w) = u
  rw [DoubleParams.k,f.q,Angular.Q,Angular.ordinate,Angular.Z]
  field_simp
  linear_combination a.H*u*a.unit

theorem density_deriv (hw : w < 1) (hn : 0 < a.N w) (h₀ : w ≠ 0) :
    HasDerivAt (a.density p)
      (a.density p w/(1-w)*(2+1/w+a.D/a.N w)) w := by
  have hm := a.mPos
  have hj := a.jPos
  have hu := sub_pos.mpr hw
  have hi := hasDerivAt_id' w
  have hz := (((hi.const_sub 1).pow 2).const_mul (a.m*a.j)).mul ((hi.const_mul a.j).const_sub a.m)
  have hd := (hi.mul (f.speed hw hn)).div hz (show a.m*a.j*(1-w)^2*a.N w ≠ 0 by positivity)
  apply hd.congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,Angular.density,Angular.D]
  change ((1*_+w*_)*(a.m*a.j*(1-w)^2*a.N w)-w*_*(a.m*a.j*_ * a.N w + _))/
    (a.m*a.j*(1-w)^2*a.N w)^2 = _
  field_simp
  rw [a.offset,Angular.Z]
  ring

theorem restoring (hw : w < 1) (hn : 0 < a.N w) (h₀ : w ≠ 0) :
    a.σ*p.N (a.ordinate w) =
      gamma a.P/a.H-a.S - (a.H+2*a.σ)*(1+a.j/a.m)*a.N w/(a.P^2*a.Z w)
        +(a.H+a.σ)*a.j*(a.N w)^2/(a.m*a.P^2*(a.Z w)^2) + a.B*a.N w/a.m + a.V*a.N w/(a.j*w) := by
  have hm := a.mPos
  have hs := a.scale_pos
  have hj := a.jPos
  have hp := a.pPos
  have hz : 0 < a.Z w := mul_pos hj (sub_pos.mpr hw)
  have ha : p.A (a.ordinate w) ≠ 0 := by rw [f.damping hn.ne']; positivity
  obtain ⟨h₁,h₂⟩ := p.away ha
  rw [p.N_eq f.regular (a.ordinate_pos hw hn).ne' h₁ h₂,f.denominator,mul_pow,a.unit,one_mul,f.C,
    f.q,Angular.Q]
  generalize gamma a.P/a.H-a.S = v
  rcases a.sign with h|h
  · obtain ⟨hk,hB,hV⟩ := f.lower h
    rw [(f.lower_row h hn.ne').1,(f.lower_row h hn.ne').2,Angular.ordinate,Angular.scale,ite_eq_left h,hk,hB,hV,h]
    field_simp
    ring
  · obtain ⟨hk,hB,hV⟩ := f.upper h
    rw [(f.upper_row h hn.ne').1,(f.upper_row h hn.ne').2,Angular.ordinate,Angular.scale,ite_eq_right (by linarith only [h]),
      hk,hB,hV,h]
    field_simp
    ring

theorem force_ratio (hw : w < 1) (hn : 0 < a.N w) (h₀ : w ≠ 0) :
    a.σ*p.D (a.ordinate w)/a.density p w = a.Y w := by
  have hm := a.mPos
  have hh := a.hPos
  have hp := a.pPos
  have hj := a.jPos
  have hu := sub_pos.mpr hw
  have hz : 0 < a.Z w := mul_pos hj hu
  have hs := p.S_pos (a.ordinate_pos hw hn)
  have he : a.σ*p.D (a.ordinate w)/a.density p w =
      a.m*(a.Z w)^2*a.N w/(a.j*w) * (a.σ*p.N (a.ordinate w)) := by
    unfold DoubleParams.D Angular.density Angular.Z
    field_simp
  rw [he,f.restoring hw hn h₀]
  unfold Angular.Y Angular.Y₀ Angular.β Angular.ν Angular.S₀ Angular.B₀ gamma
  field_simp
  unfold Angular.N Angular.Z
  rw [a.h,a.mEq]
  rcases a.sign with h|h <;> rw [h] <;> ring

end Frame


end FourCycles.Jacobi
