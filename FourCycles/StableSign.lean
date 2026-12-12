module

public import FourCycles.StablePacked

@[expose] public section

/-! # Homogeneous column identities in the first large-ratio test -/

namespace FourCycles.One.Stable.Cert
open FourCycles.Packing
set_option maxHeartbeats 2000000

noncomputable section

def num (m a t : ℝ) := (m+2)*t^2+m*(m+2)*(a-1)*t+a*m

def K (m a t : ℝ) := (t-m)^2*(t-2)+(a-m)*((3+m)*t-2*m)
def L (m a t : ℝ) := t^3+2*a*(m+1)*t^2+a*(a*m+m+3)*t+2*a^2*m

def colF (m a t c b : ℝ) :=
  let g := a-m
  let h := m*a+2*m+1
  t^2*(num m a t*((3*g+h)*t-2*h)+c*(t-a)*(1+t)^2*(t*g-h))-b*g*(t-a)*(1+t)^5

def colB (m a t c : ℝ) := num m a t*K m a t-c*(t-a)^2*(1+t)^2*(t-m)

def colP (m a t c : ℝ) :=
  (t-a)^2*colB m a t c+a*(1+t)^2*(num m a t*L m a t-c*(t-a)^2*(1+t)^2*(t+m*a))

structure Spec (f : Data ℝ) (m a t c b : ℝ) : Prop where
  posD : 0 < f.D
  posB : 0 < f.B
  posZ : 0 < f.Z
  posE : 0 < f.E
  posV : 0 < f.V
  fm : f.M = m*f.D
  fa : f.A = a*f.B
  ft : f.T = t*f.Z
  fc : f.C = c*f.E
  fb : f.U = b*f.V

structure Columns (m a t c b : ℝ) : Prop where
  f : 0 < colF m a t c b
  b : 0 < colB m a t c
  p : 0 < colP m a t c

variable {m a t c b : ℝ} {d : Data P} {x : Fin 3 → ℝ}
open Poly

theorem Spec.evalF (h : Spec (d.real x) m a t c b) :
    eval x (rawF d) =
      eval x d.V*eval x d.E*eval x d.D^3*eval x d.B^2*eval x d.Z^6*colF m a t c b := by
  obtain ⟨_,_,_,_,_,hm,ha,ht,hc,hb⟩ := h
  simp only [Data.real] at hm ha ht hc hb
  simp only [rawF,n,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,hm,ha,ht,hc,hb]
  unfold colF num
  ring

theorem Spec.evalB (h : Spec (d.real x) m a t c b) :
    eval x (rawB d) =
      eval x d.E*eval x d.D^4*eval x d.B^2*eval x d.Z^5*colB m a t c := by
  obtain ⟨_,_,_,_,_,hm,ha,ht,hc,_⟩ := h
  simp only [Data.real] at hm ha ht hc
  simp only [rawB,n,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,hm,ha,ht,hc]
  unfold colB K num
  ring

theorem Spec.evalP (h : Spec (d.real x) m a t c b) :
    eval x (rawP d) =
      eval x d.E*eval x d.D^4*eval x d.B^4*eval x d.Z^7*colP m a t c := by
  obtain ⟨_,_,_,_,_,hm,ha,ht,hc,_⟩ := h
  simp only [Data.real] at hm ha ht hc
  simp only [rawP,rawB,n,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat,hm,ha,ht,hc]
  unfold colP colB L K num
  ring

theorem Spec.columns {k : Row} (h : Spec ((data k).real x) m a t c b)
    (hx : ∀ i, 0 ≤ x i) (ht : 0 < x 2) : Columns m a t c b := by
  have h₁ := hx 1
  have hf : 0 < eval x (multF k) := by
    cases k <;> simp only [multF,eval_one,eval_mul,eval_add,eval_ofNat,eval_pow,eval_var] <;> positivity
  have hg : 0 < eval x (multB k) := by
    cases k <;> simp only [multB,eval_one,eval_mul,eval_add,eval_ofNat,eval_pow,eval_var] <;> positivity
  have hv : 0 < x 2^3 := pow_pos ht _
  have hD := h.posD
  have hB := h.posB
  have hZ := h.posZ
  have hE := h.posE
  have hV := h.posV
  simp only [Data.real] at hD hB hZ hE hV
  constructor
  · have hh := sound (checkedF k) hx
    rw [eval_sub,sub_nonneg,eval_pow,eval_var,eval_mul,h.evalF] at hh
    have hh' := pos_of_mul_pos_right (hv.trans_le hh) hf.le
    exact pos_of_mul_pos_right hh' (by positivity)
  · have hh := sound (checkedB k) hx
    rw [eval_sub,sub_nonneg,eval_pow,eval_var,eval_mul,h.evalB] at hh
    have hh' := pos_of_mul_pos_right (hv.trans_le hh) hg.le
    exact pos_of_mul_pos_right hh' (by positivity)
  · have hh := sound (checkedP k) hx
    rw [eval_sub,sub_nonneg,eval_pow,eval_var,h.evalP] at hh
    have hh' := hv.trans_le hh
    exact pos_of_mul_pos_right hh' (by positivity)

end
end FourCycles.One.Stable.Cert
