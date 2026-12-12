module

public import FourCycles.SourcePower

@[expose] public section

/-! # Right-wing dominance above nonnegative slopes (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
variable {p : Params} (s : CommonSource p)

def Z (x : ℝ) := (1-p.p)*WeakPower.Z s.w x
def N := (1-s.w.b)*(p.k-s.w.b)
def B (x : ℝ) := (1-p.p)*x^2*(x-p.k)-s.N*((1-p.p)*x-p.p)
def frac (x : ℝ) := (1-p.p)^2*(x/(x-p.p))^2*(Source.D p x/s.B x)

theorem N_eq : p.β*s.N = p.k*p.C+p.γ := by
  have h := s.level
  rw [Params.f,theta_eq] at h
  have hk := s.h.hk.ne'
  field_simp at h
  unfold N
  linarith only [h]

theorem Z_one : s.Z 1 = s.N := by
  have := (sub_pos.mpr s.one).ne'
  unfold Z WeakPower.Z N Shape.c
  field_simp
  ring

theorem Z_anti (hw : CubicWeak s.w) : StrictAntiOn s.Z (Ioc p.p 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · intro x hx
    have hn := sub_ne_zero.mpr hx.1.ne'
    unfold Z WeakPower.Z
    fun_prop (disch := assumption)
  rw [interior_Ioc]
  intro x hx
  have hz : x ∈ Ioo 0 1 := ⟨s.pos.trans hx.1,hx.2⟩
  have hd := (WeakPower.Zd hz hx.1.ne' (hw.low.trans hx.1).ne').const_mul (1-p.p)
  change HasDerivAt s.Z _ x at hd
  rw [hd.deriv]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr s.one)
    (mul_neg_of_pos_of_neg (s.Z_pos hz (.inr ⟨hx.1,hw.low.trans hx.1⟩))
      (WeakPower.outside_range hw s.weak_range hz hx.1).1)

theorem Z_lower (hw : CubicWeak s.w) {x : ℝ} (hx : x ∈ Ioo p.p 1) : s.N < s.Z x := by
  rw [←s.Z_one]
  exact s.Z_anti hw (Ioo_subset_Ioc_self hx) (right_mem_Ioc.mpr s.one) hx.2

theorem B_eq {x : ℝ} (hx : x ≠ p.p) : (x-p.p)*(s.Z x-s.N) = (1-x)*s.B x := by
  unfold Z WeakPower.Z B N Shape.c
  field_simp
  ring

theorem B_pos (hw : CubicWeak s.w) {x : ℝ} (hx : x ∈ Ioo p.p 1) : 0 < s.B x :=
  pos_of_mul_pos_right (s.B_eq hx.1.ne' ▸ mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr (s.Z_lower hw hx)))
    (sub_pos.mpr hx.2).le

theorem B_mono (hw : CubicWeak s.w) : StrictMonoOn s.B (Ioi p.p) := by
  have hd (x : ℝ) : HasDerivAt s.B ((1-p.p)*(x*(3*x-2*p.k)-s.N)) x := by
    have h := hasDerivAt_id x
    convert! ((((h.pow 2).const_mul (1-p.p)).mul (h.sub_const p.k)).sub
      (((h.const_mul (1-p.p)).sub_const p.p).const_mul s.N)) using 1
    simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  change p.p < x at hx
  rw [(hd x).deriv]
  have h : 2*s.w.c < 3*x := by linarith [hw.low,hw.peak]
  have hc : 0 < x := s.pos.trans hx
  have hv : p.k-s.w.b < 2*x := by unfold Shape.c at h;linarith
  have hh : 2*(1-s.w.b) < 3*x-2*p.k := by unfold Shape.c at h;linarith
  apply mul_pos (sub_pos.mpr s.one)
  unfold N
  linarith only [mul_lt_mul_of_pos_left hv (sub_pos.mpr s.w.one),mul_lt_mul_of_pos_left hh hc]

theorem factor (hw : CubicWeak s.w) {x : ℝ} (hx : x ∈ Ioo p.p 1) :
    Source.M p x = s.frac x*(s.Z x-s.N) := by
  have hb := s.B_pos hw hx
  have hv := sub_pos.mpr hx.1
  have he := s.B_eq hx.1.ne'
  have hh : s.Z x-s.N = (1-x)*s.B x/(x-p.p) := (eq_div_iff hv.ne').mpr (by linarith only [he])
  rw [hh]
  unfold frac Source.M
  field_simp

theorem frac_anti (hw : CubicWeak s.w) (hq : p.q ≤ p.p) {x y : ℝ} (hx : x ∈ Ioo p.p 1)
    (hy : y ∈ Ioo p.p 1) (hxy : x < y) (hr : 0 < s.frac y) : s.frac y ≤ s.frac x := by
  have h₁ : 0 < y/(y-p.p) := div_pos (s.pos.trans hy.1) (sub_pos.mpr hy.1)
  have h₂ : y/(y-p.p) ≤ x/(x-p.p) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hy.1) (sub_pos.mpr hx.1)]
    linarith only [mul_lt_mul_of_pos_left hxy s.pos]
  have h₃ : Source.D p y ≤ Source.D p x := by
    unfold Source.D
    linarith only [mul_le_mul_of_nonpos_left hxy.le (sub_nonpos.mpr hq)]
  have h₄ := (s.B_mono hw hx.1 hy.1 hxy).le
  have hpos := pos_of_mul_pos_right hr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hD := (div_pos_iff_of_pos_right (s.B_pos hw hy)).mp hpos
  unfold frac
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₂ 2) (sq_nonneg _)) ?_ hpos.le (by positivity)
  exact (div_le_div_of_nonneg_left hD.le (s.B_pos hw hx) h₄).trans
    (div_le_div_of_nonneg_right h₃ (s.B_pos hw hx).le)

theorem high_slope (hw : CubicWeak s.w) (hq : p.q ≤ p.p)
    {x y : ℝ} (hx : p.A < x) (hy : x < y) (hs : 0 ≤ slope p y) : slope p y ≤ slope p x := by
  have h₁ := s.h.reg.1.trans hx
  have h₂ := h₁.trans hy
  have hcur {v : ℝ} (hv : p.A < v) : z v ∈ Ioo p.p 1 :=
    ⟨z_order s.h.reg.1 hv,(z_mem (s.h.reg.1.trans hv)).2⟩
  have he {v : ℝ} (hv : p.A < v) :
      slope p v+p.k*p.C = (s.Z (z v)-s.N)*(-p.β-p.α*s.frac (z v)) := by
    rw [s.slope_z (s.h.reg.1.trans hv) hv.ne',s.factor hw (hcur hv)]
    unfold Z
    linarith only [s.N_eq]
  have ht := he (hx.trans hy)
  have hy' := hcur (hx.trans hy)
  have hpos : 0 < -p.β-p.α*s.frac (z y) := pos_of_mul_pos_right
    (ht ▸ add_pos_of_nonneg_of_pos hs (mul_pos s.h.hk s.h.C)) (sub_pos.mpr (s.Z_lower hw hy')).le
  have hfr : 0 < s.frac (z y) := pos_of_mul_neg_right
    (show p.α*s.frac (z y) < 0 by linarith [s.hβ]) s.α
  have hz := z_order h₁ hy
  have hl := s.frac_anti hw hq (hcur hx) hy' hz hfr
  have hr := s.Z_anti hw (Ioo_subset_Ioc_self (hcur hx)) (Ioo_subset_Ioc_self hy') hz
  linarith only [ht,he hx,mul_le_mul (sub_le_sub_right hr.le s.N)
    (sub_le_sub_left (mul_le_mul_of_nonpos_left hl s.α) (-p.β)) hpos.le
    (sub_pos.mpr (s.Z_lower hw (hcur hx))).le]

end FourCycles.Saddle.CommonSource
