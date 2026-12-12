module

public import FourCycles.Folding
public import FourCycles.PoleWave

@[expose] public section

/-!
# Folding a physical passage at or beyond the upper damping root

Use an enlarged interval so the last height has an open neighborhood
in the inverse chart. The section itself need not be a damping zero.
-/
namespace FourCycles.DoubleParams
open Set Filter
open scoped Topology
noncomputable section

def recd (y : ℝ) := 1/(y-1)
theorem ordinate_recd (y : ℝ) : ordinate (recd y) = y := by simp [ordinate,recd]

namespace PoleCoordinate
variable {p : DoubleParams} (s : Response.Side p.chart)

def height (u : ℝ) := p.F (s.y u)-p.F s.m

theorem origin : height s 0 = 0 := by simp [height,Response.Side.y]

theorem yd (x : ℝ) : HasDerivAt s.y s.e x := by
  simpa only [mul_one] using! ((hasDerivAt_id x).const_mul s.e).const_add s.m

theorem hd (hp : p.regular) {x : ℝ} (hy : 0 < s.y x) :
    HasDerivAt (height s) (p.Fd (s.y x)*s.e) x :=
  ((p.F_deriv hp hy).comp x (yd s x)).sub_const (p.F s.m)

theorem weight (hk : s.k = 1) {y : ℝ} (hy : 0 < y) : s.weight y = p.S y/y := by
  rw [Response.Side.weight,hk,one_mul,S,Real.rpow_def_of_pos hy]
  change Real.exp (-p.q*Real.log y) = Real.exp (Real.log y*p.k)/y
  rw [show Real.log y*p.k = (-p.q*Real.log y)+Real.log y by unfold k; ring,
    Real.exp_add,Real.exp_log hy,mul_div_cancel_right₀ _ hy.ne']

theorem drag (hp : p.regular) (hk : s.k = 1) {x : ℝ} (hy : 0 < s.y x) :
    s.a x = p.Fd (s.y x)*s.e := by
  rw [Response.Side.a,weight s hk hy,p.damping_eq hp hy.ne']
  unfold Fd
  ring

theorem force (hp : p.regular) (hk : s.k = 1) {x : ℝ} (hy : 0 < s.y x)
    (hA : p.A (s.y x) ≠ 0) : -s.b x/s.a x = -p.D (s.y x) := by
  have hs := p.S_pos hy
  have he : s.e ≠ 0 := by intro h; have ht := s.unit; rw [h] at ht; norm_num at ht
  rw [drag s hp hk hy,Response.Side.b,weight s hk hy]
  unfold Fd D N R
  field_simp

structure Band (s : Response.Side p.chart) (B : ℝ) : Prop where
  reg : p.regular
  span : 0 < B
  unit : s.k = 1
  high : ∀ x ∈ Icc 0 B, 1 < s.y x
  along : ∀ x ∈ Ioc 0 B, 0 < (s.y x-p.K)*s.e

namespace Band
variable {s} {B u x : ℝ} (h : Band s B)
include h

theorem sign (hx : x ∈ Ioc 0 B) : 0 < p.Fd (s.y x)*s.e := by
  have hy := h.high x (Ioc_subset_Icc_self hx)
  have ht := h.along x hx
  have hv := p.S_pos (zero_lt_one.trans hy)
  have hh := sub_pos.mpr hy
  unfold Fd A
  rw [show (s.y x-1)*(s.y x-p.K)*p.S (s.y x)/(s.y x)^3*s.e =
    (s.y x-1)*((s.y x-p.K)*s.e)*p.S (s.y x)/(s.y x)^3 by ring]
  positivity

theorem cont : ContinuousOn (height s) (Icc 0 B) :=
  fun _ hx => (hd s h.reg (zero_lt_one.trans (h.high _ hx))).continuousAt.continuousWithinAt

theorem mono : StrictMonoOn (height s) (Icc 0 B) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  intro x hx
  rw [(hd s h.reg (zero_lt_one.trans (h.high _ (Ioo_subset_Icc_self hx)))).deriv]
  exact h.sign (Ioo_subset_Ioc_self hx)

def rev : Pullback (height s) 0 B 0 (height s B) :=
  (Pullback.of_mono h.span.le h.cont h.mono (origin s) rfl).some
def Y := s.y ∘ h.rev.x
def Z := recd ∘ h.Y
def force := fun t => -p.D (h.Y t)
def slope := fun t => p.slope (h.Y t)

theorem row (hx : x ∈ Ioo 0 (height s B)) : 1 < h.Y x ∧ 0 < (h.Y x-p.K)*s.e :=
  ⟨h.high _ (Ioo_subset_Icc_self (h.rev.interior hx)),
    h.along _ (Ioo_subset_Ioc_self (h.rev.interior hx))⟩

theorem yd' (hx : x ∈ Ioo 0 (height s B)) : HasDerivAt h.Y (p.Fd (h.Y x))⁻¹ x := by
  have hu := h.rev.interior hx
  have hn := (h.sign (Ioo_subset_Ioc_self hu)).ne'
  have ht := h.rev.deriv hx (hd s h.reg (zero_lt_one.trans (h.row hx).1)) hn
  apply ((yd s _).comp x ht).congr_deriv
  have he := right_ne_zero_of_mul hn
  change s.e*(p.Fd (h.Y x)*s.e)⁻¹ = _
  rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ he,one_mul]

theorem apart (hx : x ∈ Ioo 0 (height s B)) : h.Y x ≠ p.K :=
  sub_ne_zero.mp (left_ne_zero_of_mul (h.row hx).2.ne')

theorem fd (hx : x ∈ Ioo 0 (height s B)) : HasDerivAt h.force (h.slope x) x := by
  have hy := (h.row hx).1
  have hn : p.Fd (h.Y x) ≠ 0 := left_ne_zero_of_mul (h.sign (Ioo_subset_Ioc_self (h.rev.interior hx))).ne'
  apply (((p.D_deriv h.reg (zero_lt_one.trans hy) hy.ne' (h.apart hx)).comp x (h.yd' hx)).neg).congr_deriv
  unfold slope; field_simp

theorem zp (hx : x ∈ Ioo 0 (height s B)) : 0 < h.Z x ∧ p.gapScale ≠ h.Z x := by
  refine ⟨one_div_pos.mpr (sub_pos.mpr (h.row hx).1),?_⟩
  intro he
  have hw : recd p.K = recd (h.Y x) := he
  exact h.apart hx (by simpa only [ordinate_recd] using congrArg ordinate hw.symm)

theorem data (hx : x ∈ Ioo 0 (height s B)) : p.PoleReading h.Z h.slope x := by
  obtain ⟨hp,hn⟩ := h.zp hx
  have hv : ∀ᶠ u in 𝓝 x, u ∈ Ioo 0 (height s B) := Ioo_mem_nhds hx.1 hx.2
  refine ⟨hp,hn,?_,?_⟩
  · have hc : ContinuousAt h.Z x := continuousAt_const.div ((h.yd' hx).continuousAt.sub
      continuousAt_const) (sub_pos.mpr (h.row hx).1).ne'
    rw [one_div]
    apply HasDerivAt.of_local_left_inverse hc ((p.poleHeight_d h.reg hp).sub_const (p.F s.m))
      (p.rate_ne h.reg hp hn)
    filter_upwards [hv] with t ht
    change p.F (ordinate (recd (h.Y t)))-p.F s.m = t
    rw [ordinate_recd]
    exact h.rev.right t (Ioo_subset_Icc_self ht)
  filter_upwards [hv] with t ht
  have eq := p.slope_poleMix h.reg.1 (h.zp ht).1 (sub_ne_zero.mpr (h.zp ht).2)
  change p.slope (ordinate (recd (h.Y t))) = _ at eq
  rwa [ordinate_recd] at eq

end Band
end PoleCoordinate
end
end FourCycles.DoubleParams
