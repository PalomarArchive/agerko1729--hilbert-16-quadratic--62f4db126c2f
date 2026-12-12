module

public import FourCycles.SourceShape

@[expose] public section

/-!
# Height derivatives at an indefinite source (Lemma 11.2)

The rational variable is x = y/(1+y). Keeping the pole derivative
signed gives a single slope and curvature formula on both wings.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.Source

variable {p : Params} (s : Source p)

def H (x : ℝ) := x^2*(s.w.c-x)
def Hd (x : ℝ) := x*(2*s.w.c-3*x)
def ratio (x : ℝ) := (x-s.w.b)/(x-p.p)
def rd (x : ℝ) := (s.w.b-p.p)/(x-p.p)^2
def Z (x : ℝ) := (1-p.p)*s.H x*s.ratio x
def Zd (x : ℝ) := (1-p.p)*(s.Hd x*s.ratio x+s.H x*s.rd x)
def D (p : Params) (x : ℝ) := p.k*p.p+(p.q-p.p)*x
def M (p : Params) (x : ℝ) := (1-p.p)^2*x^2*(1-x)*D p x/(x-p.p)^3
def Md (p : Params) (x : ℝ) := M p x*(2/x-1/(1-x)+(p.q-p.p)/D p x-3/(x-p.p))
def Q (x : ℝ) := p.γ-p.β*s.Z x-p.α*M p x
def Qd (x : ℝ) := -p.β*s.Zd x-p.α*Md p x
def curvature (y : ℝ) := s.Qd (z y)/((1+y)^2*heightD p y)

include s
theorem D_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < D p x := by
  have h₁ := mul_pos (mul_pos s.hk s.pos) (sub_pos.mpr hx.2)
  have h₂ := mul_pos (mul_pos s.hq (sub_pos.mpr s.one)) hx.1
  unfold D Params.k at *
  linarith only [h₁,h₂]

theorem M_left {x : ℝ} (hx : x ∈ Ioo 0 p.p) : M p x < 0 := by
  have h := sub_pos.mpr (hx.2.trans s.one)
  have h' := sub_pos.mpr s.one
  have := s.D_pos ⟨hx.1,hx.2.trans s.one⟩
  have := hx.1
  unfold M
  exact div_neg_of_pos_of_neg (by positivity) (Odd.pow_neg (⟨1,rfl⟩ : Odd (3:ℕ)) (sub_neg.mpr hx.2))

theorem M_right {x : ℝ} (hx : x ∈ Ioo p.p 1) : 0 < M p x := by
  have h := sub_pos.mpr hx.2
  have h' := sub_pos.mpr s.one
  have := s.D_pos ⟨s.pos.trans hx.1,hx.2⟩
  have := s.pos.trans hx.1
  have := sub_pos.mpr hx.1
  unfold M
  positivity

theorem Md_neg {x : ℝ} (hx : x ∈ Ioo 0 1) (hn : x ≠ p.p) : Md p x < 0 := by
  have hd := s.D_pos hx
  have hu := sub_pos.mpr hx.2
  have hv := sub_pos.mpr s.one
  unfold Md
  rcases lt_or_gt_of_ne hn with h | h
  · refine mul_neg_of_neg_of_pos (s.M_left ⟨hx.1,h⟩) ?_
    have h₁ : -(1:ℝ)/(1-x) < (p.q-p.p)/D p x := by
      rw [div_lt_div_iff₀ hu hd,D,Params.k]
      linarith only [mul_pos s.hq hv]
    have h₂ : 3/(1-x) < 3/(p.p-x) := by
      rw [div_lt_div_iff₀ hu (sub_pos.mpr h)]
      linarith
    rw [show x-p.p = -(p.p-x) by ring,div_neg]
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₂,inv_pos.mpr hx.1,inv_pos.mpr hu]
  refine mul_neg_of_pos_of_neg (s.M_right ⟨h,hx.2⟩) ?_
  have h₁ : (p.q-p.p)/D p x < 1/x := by
    rw [div_lt_div_iff₀ hd hx.1,D]
    linarith only [mul_pos s.hk s.pos]
  have h₂ : 3/x < 3/(x-p.p) := by
    rw [div_lt_div_iff₀ hx.1 (sub_pos.mpr h)]
    linarith [s.pos]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,inv_pos.mpr hu]

theorem H_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < s.H x :=
  mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (hx.2.trans s.c))

theorem rd_pos {x : ℝ} (hx : x ≠ p.p) : 0 < s.rd x :=
  div_pos (sub_pos.mpr s.below) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))

theorem Z_deriv {x : ℝ} (hx : x ≠ p.p) : HasDerivAt s.Z (s.Zd x) x := by
  have hd := hasDerivAt_id x
  have h₁ : HasDerivAt s.H (s.Hd x) x := by
    convert! (hd.pow 2).mul (hd.const_sub s.w.c) using 1
    simp [Hd]; ring
  have h₂ : HasDerivAt s.ratio (s.rd x) x := by
    convert! (hd.sub_const s.w.b).div (hd.sub_const p.p) (sub_ne_zero.mpr hx) using 1
    simp [rd]
  convert! (h₁.const_mul (1-p.p)).mul h₂ using 1
  simp [Zd]; ring

theorem M_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) (hn : x ≠ p.p) : HasDerivAt (M p) (Md p x) x := by
  have h := hasDerivAt_id x
  have hd : HasDerivAt (D p) (p.q-p.p) x := by
    simpa only [mul_one] using! (h.const_mul (p.q-p.p)).const_add (p.k*p.p)
  have := (s.D_pos hx).ne'
  have := (sub_pos.mpr hx.2).ne'
  have := hx.1.ne'
  have := sub_ne_zero.mpr hn
  have hf := (((h.pow 2).const_mul ((1-p.p)^2)).mul (h.const_sub 1)).mul hd
  convert! hf.div ((h.sub_const p.p).pow 3) (pow_ne_zero _ (sub_ne_zero.mpr hn)) using 1
  simp [Md,M]
  field_simp
  ring

theorem Q_deriv {x : ℝ} (hx : x ∈ Ioo 0 1) (hn : x ≠ p.p) : HasDerivAt s.Q (s.Qd x) x := by
  unfold Q Qd
  rw [neg_mul]
  exact (((s.Z_deriv hn).const_mul p.β).const_sub p.γ).sub ((s.M_deriv hx hn).const_mul p.α)

theorem z_sub {y : ℝ} (hy : 0 < y) :
    z y - p.p = (y-p.A)/((1+y)*(1+p.A)) := by
  have := s.hp.1
  unfold z Params.p
  field_simp
  ring

theorem z_ne {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : z y ≠ p.p := by
  apply sub_ne_zero.mp
  rw [s.z_sub hy]
  have := s.hp.1
  exact div_ne_zero (sub_ne_zero.mpr hn) (by positivity)

theorem slope_eq {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) : slope p y = s.Q (z y) := by
  have := s.hp.1
  have := (S_pos p hy).ne'
  have := s.hk.ne'
  unfold slope regularD Sd Jd poleD heightD Q Z H ratio M D
  rw [←s.level,s.z_sub hy]
  unfold z Params.p Shape.c Params.f
  field_simp
  unfold Params.k
  ring

theorem slope_deriv {y : ℝ} (hy : 0 < y) (hn : y ≠ p.A) :
    HasDerivAt (slope p) (s.curvature y*heightD p y) y := by
  have h : slope p =ᶠ[𝓝 y] s.Q ∘ z := by
    filter_upwards [eventually_gt_nhds hy,eventually_ne_nhds hn] with x hx hn'
    exact s.slope_eq hx hn'
  refine (((s.Q_deriv (z_mem hy) (s.z_ne hy hn)).comp y (z_deriv hy)).congr_of_eventuallyEq h).congr_deriv ?_
  have := heightD_ne p hy hn
  unfold curvature
  field_simp

theorem left {y : ℝ} (hy : y ∈ Ioo 0 p.A) : slope p y < p.γ ∧ 0 < s.curvature y := by
  let x := z y
  have hx : x ∈ Ioo 0 1 := z_mem hy.1
  have hl : x < p.p := z_order hy.1 hy.2
  have hr : 0 < s.ratio x := div_pos_of_neg_of_neg (sub_neg.mpr (hl.trans s.below)) (sub_neg.mpr hl)
  have hh : 0 < s.Hd x := mul_pos hx.1 (by linarith [s.upper,s.c])
  have hz : 0 < s.Z x := mul_pos (mul_pos (sub_pos.mpr s.one) (s.H_pos hx)) hr
  have hd : 0 < s.Zd x := mul_pos (sub_pos.mpr s.one)
    (add_pos (mul_pos hh hr) (mul_pos (s.H_pos hx) (s.rd_pos hl.ne)))
  constructor
  · rw [s.slope_eq hy.1 hy.2.ne]
    change p.γ-p.β*s.Z x-p.α*M p x < p.γ
    linarith only [mul_pos s.hβ hz,mul_pos_of_neg_of_neg s.α (s.M_left ⟨hx.1,hl⟩)]
  have hd' : s.Qd x < 0 := by
    unfold Qd
    linarith only [mul_pos s.hβ hd,mul_pos_of_neg_of_neg s.α (s.Md_neg hx hl.ne)]
  exact div_pos_of_neg_of_neg hd'
    (mul_neg_of_pos_of_neg (sq_pos_of_pos (by linarith [hy.1])) (heightD_left p hy.1 hy.2))

end FourCycles.Saddle.Source
