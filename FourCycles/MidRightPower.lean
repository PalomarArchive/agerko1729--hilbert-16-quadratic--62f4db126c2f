module

public import FourCycles.MidPower
public import FourCycles.MidCrest

@[expose] public section

/-! # Exterior power comparison in the original height coordinate -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle.Gate
variable {p : Params} (h : Gate p) {x y : ℝ}
include h

theorem scale_radius : scale p*h.model.radius=p.C*p.k+p.γ := by
  have he : (1-tilt p)*((1-h.w.b)*(1-h.w.c))= -p.k := by
    linarith only [h.w.prod,congrArg ((1-tilt p)*·) h.w.sum]
  have hv := h.model.radius_eq
  change h.model.radius*(1-p.p)=(1-h.w.b)*(1-h.w.c) at hv
  have ht : scale p=gain p*(1-tilt p)*(1-p.p) := by
    unfold scale
    have hh := h.toRange.n_mul
    have := h.toRange.A
    field_simp
    linear_combination -gain p*(1-tilt p)*hh
  rw [ht,mul_assoc,mul_comm (1-p.p),hv,mul_assoc,he,gain,theta_eq]
  field_simp [h.toRange.k.ne]

def shiftRatio (p : Params) := (p.γ-2/9)/scale p

theorem ratio_le : shiftRatio p ≤ h.model.radius/9 := by
  rw [shiftRatio,div_le_iff₀ h.sp]
  linarith only [h.scale_radius,p.gamma_lt_quarter h.reg.2.2.2,mul_pos_of_neg_of_neg h.C h.toRange.k]

theorem shift_eq : scale p*shiftRatio p=p.γ-2/9 := by
  unfold shiftRatio
  field_simp [h.sp.ne']

theorem right_jets (hy : p.A < y) (hx : x ∈ Ioc 0 (height p y)) :
    let f := slope p ∘ right p
    let u := z (right p x)
    ContDiffAt ℝ 2 f x ∧
    deriv f x = scale p*h.model.F₁ u*rate p (right p x) ∧
    iteratedDeriv 2 f x = scale p*bend (h.model.L u) h.model.F u*(rate p (right p x))^2 := by
  have w := h.toRange.read_right hy hx
  have hu : h.model.i < z (right p x) := z_order h.toRange.A (right_spec p h.reg hy hx).1
  have he : (slope p ∘ right p) =ᶠ[𝓝 x] (fun t => p.γ+scale p*h.model.F (z (right p t))) :=
    w.near.mono fun _ ht => h.s_eq ht.1 ht.2
  have hh := w.jet h he (h.model.smooth hu)
  rwa [(h.model.D₁ hu).deriv] at hh

theorem right_power (hy : p.A < y) (hx : x ∈ Ioc 0 (height p y))
    (u : h.model.Crest) (hi : u.point < z (right p x)) :
    let f := slope p ∘ right p
    deriv f x < 0 ∧ (2/9 < f x → 0 < iteratedDeriv 2 (Cubic.Reflected.power ∘ f) x) := by
  intro f
  obtain ⟨hs,hd,hu⟩ := h.right_jets hy hx
  have hb := (right_spec p h.reg hy hx).1
  have hy' := h.toRange.A.trans hb
  have hrate := rate_pos hy' hb
  have hz := (z_mem hy').2
  have ha := u.fall hi hz
  change ContDiffAt ℝ 2 f x at hs
  change deriv f x = _ at hd
  change iteratedDeriv 2 f x = _ at hu
  refine ⟨hd.symm ▸ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.sp ha) hrate,?_⟩
  intro hf
  have hh : f x-2/9=scale p*(shiftRatio p+h.model.F (z (right p x))) := by
    rw [mul_add,h.shift_eq]
    unfold f
    rw [Function.comp_apply,h.s_eq hy' hb.ne']
    ring
  have he := h.model.test (u.late.trans hi).le hz ha h.ratio_le
    (pos_of_mul_pos_right (hh ▸ sub_pos.mpr hf) h.sp.le)
  rw [(h.model.D₁ (show h.model.i < _ from z_order h.toRange.A hb)).deriv] at he
  rw [Cubic.Reflected.power_second hs hf]
  apply mul_pos (by have := sub_pos.mpr hf;positivity)
  rw [hd,hu,hh]
  linarith only [mul_lt_mul_of_pos_left he (mul_pos (sq_pos_of_pos h.sp) (sq_pos_of_pos hrate))]

end FourCycles.Saddle.Middle.Gate
