module

public import FourCycles.SourceCompare

@[expose] public section

/-!
# Curvature above the positive section (§11.2)

At a convex position with slope at most γ the reciprocal ordinate
lies below q/(2−q). In that coordinate the product of force and
height curvature is bounded by a difference of squares.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.Saddle.Source

def n (p : Params) := p.k*p.C+p.γ
def den (p : Params) (x : ℝ) := (1+x)*(1-p.A*x)
def dd (p : Params) (x : ℝ) := 1-p.A-2*p.A*x
def val (p : Params) (x : ℝ) :=
  p.β/(1+x)+p.α/(1-p.A*x)-(1+p.q)*p.t^2*(1-p.A)+p.q*p.t^2*p.A*x
def b₁ (p : Params) (x : ℝ) := (p.q-p.k*x)/(1+x)^2
def b₂ (p : Params) (x : ℝ) := (p.q+p.k*p.A*x)/(1-p.A*x)^2
def d₁ (p : Params) (x : ℝ) := (p.q-(2-p.q)*x)/(1+x)^3
def d₂ (p : Params) (x : ℝ) := (p.q+(2-p.q)*p.A*x)/(1-p.A*x)^3
def res (p : Params) (x : ℝ) := p.β*b₁ p x+p.α*b₂ p x-n p*(1-p.A-p.A*x)
def dr (p : Params) (x : ℝ) := p.β*d₁ p x+p.α*d₂ p x-n p*dd p x
def ratioR (p : Params) (x : ℝ) := (dr p x-x*res p x*dd p x/den p x)/den p x

variable {p : Params} (s : Source p) {x : ℝ}

theorem den_pos (hx : 0 < x) (hA : p.A*x < 1) : 0 < den p x :=
  mul_pos (by linarith) (sub_pos.mpr hA)
theorem residue_deriv (hx : 0 < x) (hA : p.A*x < 1) :
    HasDerivAt (fun v => v*res p v/den p v) (ratioR p x) x := by
  have hu : 1+x ≠ 0 := by linarith
  have hv := (sub_pos.mpr hA).ne'
  have h := hasDerivAt_id x
  have h₁ : HasDerivAt (fun u => u*b₁ p u) (d₁ p x) x := by
    convert! h.mul (((h.const_mul p.k).const_sub p.q).div ((h.const_add 1).pow 2) (pow_ne_zero _ hu)) using 1
    simp [d₁]
    field_simp
    unfold Params.k
    ring
  have h₂ : HasDerivAt (fun u => u*b₂ p u) (d₂ p x) x := by
    convert! h.mul (((h.const_mul (p.k*p.A)).const_add p.q).div
      (((h.const_mul p.A).const_sub 1).pow 2) (pow_ne_zero _ hv)) using 1
    simp [d₂]
    field_simp
    unfold Params.k
    ring
  have h₃ : HasDerivAt (fun u => u*(1-p.A-p.A*u)) (dd p x) x := by
    convert! h.mul ((h.const_mul p.A).const_sub (1-p.A)) using 1
    simp [dd]
    ring
  have h₄ : HasDerivAt (fun u => u*res p u) (dr p x) x := by
    convert! ((h₁.const_mul p.β).add (h₂.const_mul p.α)).sub (h₃.const_mul (n p)) using 1
    ext u
    dsimp [res]
    ring
  have h₅ : HasDerivAt (den p) (dd p x) x := by
    convert! (h.const_add 1).mul ((h.const_mul p.A).const_sub 1) using 1
    simp [dd]
    ring
  have := (den_pos hx hA).ne'
  refine (h₄.div h₅ this).congr_deriv ?_
  unfold ratioR
  field_simp

include s
theorem reciprocal_force (hx : 0 < x) (hA : p.A*x < 1) :
    W p (1/x) = S p (1/x)*(x*val p x-p.C) := by
  have ht := (lt_div_iff₀ hx).mpr hA
  have ha := (sub_pos.mpr hA).ne'
  have ha' := (sub_pos.mpr ht).ne'
  have hk := s.hk
  have hq := s.hq
  rw [force p s.hp (by positivity) ht.ne',theta_eq]
  unfold F K J pole val Params.γ
  field_simp
  ring

theorem reciprocal_slope (hx : 0 < x) (hA : p.A*x < 1) :
    slope p (1/x) = -p.k*p.C-x*res p x/den p x := by
  have ht := (lt_div_iff₀ hx).mpr hA
  have ha := (sub_pos.mpr hA).ne'
  have ha' := (sub_pos.mpr ht).ne'
  have hk := s.hk
  have hS := S_pos p (one_div_pos.mpr hx)
  unfold slope regularD Sd Jd poleD heightD res b₁ b₂ den n
  rw [theta_eq]
  have : 1-x*p.A ≠ 0 := by rwa [mul_comm]
  field_simp
  ring

theorem reciprocal_curvature (hx : 0 < x) (hA : p.A*x < 1) :
    s.curvature (1/x)*S p (1/x) = x*ratioR p x/den p x := by
  have ht := (lt_div_iff₀ hx).mpr hA
  have h : (fun x => slope p (1/x)) =ᶠ[𝓝 x] (fun x => -p.k*p.C-x*res p x/den p x) := by
    have hc : ContinuousAt (fun x => p.A*x) x := by fun_prop
    filter_upwards [eventually_gt_nhds hx,hc.eventually_lt continuousAt_const hA] with u hu hv
    exact s.reciprocal_slope hu hv
  have hd : HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) x := by
    convert! (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) hx.ne' using 1
    simp
  have h₁ := (s.slope_deriv (one_div_pos.mpr hx) ht.ne').comp x hd
  have h₂ := ((residue_deriv hx hA).const_sub (-p.k*p.C)).congr_of_eventuallyEq h
  have hh := h₁.unique h₂
  have := (den_pos hx hA).ne'
  rw [eq_div_iff this]
  unfold heightD at hh
  unfold den
  field_simp at hh
  linarith only [hh]

theorem n_pos : 0 < n p := add_pos (mul_pos s.hk s.hp.2.1) (gamma_pos p s.hp)

theorem positive_small (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q)) :
    p.A < 1/2 ∧ p.p < p.k/2 := by
  have h := (lt_div_iff₀ (show 0 < 1+p.q by linarith)).mp hA
  unfold Params.k at h
  refine ⟨?_,(div_lt_iff₀ (show 0 < 1+p.A by linarith [s.hp.1])).mpr ?_⟩
  · linarith only [h,hq,mul_le_mul_of_nonneg_left hq s.hp.1.le]
  unfold Params.k
  linarith only [h]

theorem reciprocal_bounds (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q)) (hx : 0 < x) (hu : p.A*x < 1)
    (h₁ : slope p (1/x) ≤ p.γ) (h₂ : 0 < s.curvature (1/x)) :
    x < p.q/(2-p.q) ∧ 0 < res p x ∧ 0 < ratioR p x ∧
    n p*dd p x < p.β*d₁ p x ∧ p.A*p.q < dd p x := by
  have ht := (lt_div_iff₀ hx).mpr hu
  obtain ⟨hl,hr⟩ := s.right ht h₁ h₂.le
  have hsmall := (s.positive_small hq hA).1
  have hv := (lt_div_iff₀ hx).mp hr
  have hq' : 0 < 2-p.q := by linarith [s.hp.2.2.2]
  have hdd : 0 < dd p x := by
    unfold dd
    linarith only [hsmall,mul_lt_mul_of_pos_left hv s.hp.1]
  have hd := den_pos hx hu
  have hres : 0 < res p x := by
    rw [s.reciprocal_slope hx hu] at hl
    have hh := (div_pos_iff_of_pos_right hd).mp (show 0 < x*res p x/den p x by linarith only [hl])
    exact pos_of_mul_pos_right hh hx.le
  have hrat : 0 < ratioR p x := by
    have h := mul_pos h₂ (S_pos p (one_div_pos.mpr hx))
    rw [s.reciprocal_curvature hx hu] at h
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hd).mp h) hx.le
  have hdr : 0 < dr p x := by
    have h := (div_pos_iff_of_pos_right hd).mp hrat
    have hh : 0 < x*res p x*dd p x/den p x := by positivity
    linarith only [h,hh]
  have hh : n p*dd p x < p.β*d₁ p x := by
    have hg : 0 < d₂ p x := by
      have := s.hq
      have := s.hp.1
      unfold d₂
      positivity
    unfold dr at hdr
    linarith only [hdr,mul_neg_of_neg_of_pos s.α hg]
  have hpos := pos_of_mul_pos_right ((mul_pos s.n_pos hdd).trans hh) s.hβ.le
  have hlim := (div_pos_iff_of_pos_right (show 0 < (1+x)^3 by positivity)).mp hpos
  refine ⟨(lt_div_iff₀ hq').mpr (by linarith only [hlim]),hres,hrat,hh,?_⟩
  have hp := (lt_div_iff₀ (show 0 < 1+p.q by linarith)).mp hA
  unfold Params.k at hp
  unfold dd
  linarith only [hp,hlim,mul_lt_mul_of_pos_right hsmall hx,
    mul_lt_mul_of_pos_right s.hp.2.2.2 hx]

theorem reciprocal_gain (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q)) (hx : 0 < x) (hu : p.A*x < 1)
    (h₁ : slope p (1/x) ≤ p.γ) (h₂ : 0 < s.curvature (1/x)) :
    p.q*(x*val p x-p.C) < x*(2*res p x-ratioR p x*den p x) := by
  obtain ⟨hlim,hres,_,h₃,h₄⟩ := s.reciprocal_bounds hq hA hx hu h₁ h₂
  have hq' : 0 < 2-p.q := by linarith [s.hp.2.2.2]
  have had := s.hp.1
  have hqq := s.hq
  have hd := den_pos hx hu
  have hdd := (mul_pos had hqq).trans h₄
  have ht : p.q*p.t^2 < n p := by
    unfold n Params.γ
    linarith only [mul_pos s.hk s.hp.2.1,sq_nonneg (p.q*p.t)]
  have hbig : p.q^2*p.t^2*p.A < p.β*d₁ p x := by
    linarith only [h₃,mul_lt_mul_of_pos_left h₄ s.n_pos,mul_lt_mul_of_pos_right ht (mul_pos had hqq)]
  have hneg : p.α*p.A*d₂ p x < 0 := by
    have hg : 0 < d₂ p x := by unfold d₂;positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos s.α had) hg
  have hK : p.k*x*(1-p.A) < p.q := by
    have h := mul_pos (mul_pos s.hk hx) had
    unfold Params.k at h ⊢
    linarith only [h,(lt_div_iff₀ hq').mp hlim,hx]
  have he : 2*res p x-dr p x-p.q*val p x =
      x*(p.β*d₁ p x-p.α*p.A*d₂ p x-p.q^2*p.t^2*p.A)-p.k*p.C*(1-p.A) := by
    have h₅ : 2*b₁ p x-d₁ p x-p.q/(1+x) = x*d₁ p x := by
      unfold b₁ d₁ Params.k
      field_simp
      ring
    have h₆ : 2*b₂ p x-d₂ p x-p.q/(1-p.A*x) = -p.A*x*d₂ p x := by
      unfold b₂ d₂ Params.k
      field_simp
      ring
    unfold res dr val n Params.γ dd
    linear_combination p.β*h₅+p.α*h₆
  have hb : ratioR p x*den p x < dr p x := by
    rw [ratioR,div_mul_cancel₀ _ hd.ne']
    exact sub_lt_self _ (by positivity)
  linarith only [congrArg (fun u => x*u) he,mul_lt_mul_of_pos_left hb hx,
    mul_neg_of_pos_of_neg (sq_pos_of_pos hx) hneg,mul_lt_mul_of_pos_left hbig (sq_pos_of_pos hx),
    mul_lt_mul_of_pos_right hK s.hp.2.1]

theorem positive_right (hq : 1/3 ≤ p.q) (hA : p.A < p.k/(1+p.q)) {y : ℝ}
    (hy : p.A < y) (h₁ : slope p y ≤ p.γ) (h₂ : 0 < s.curvature y) :
    p.q*W p y*s.curvature y < (slope p y+p.k*p.C)^2 := by
  let x := 1/y
  have hx := one_div_pos.mpr (s.hp.1.trans hy)
  have he : 1/x=y := by simp [x]
  have hu := (lt_div_iff₀ hx).mp (hy.trans_eq he.symm)
  rw [←he] at h₁ h₂
  have hrat := (s.reciprocal_bounds hq hA hx hu h₁ h₂).2.2.1
  have h := s.reciprocal_gain hq hA hx hu h₁ h₂
  have hd := den_pos hx hu
  have hd' := hd.ne'
  have hw := s.reciprocal_force hx hu
  have hs := s.reciprocal_slope hx hu
  have hc := s.reciprocal_curvature hx hu
  rw [he] at hw hs hc
  have hle : p.q*(x*val p x-p.C)*(x*ratioR p x*den p x) < (x*res p x)^2 := by
    linarith only [mul_lt_mul_of_pos_right h (mul_pos (mul_pos hx hrat) hd),
      sq_nonneg (x*(res p x-ratioR p x*den p x))]
  rw [hw,hs,show -p.k*p.C-x*res p x/den p x+p.k*p.C = -(x*res p x/den p x) by ring,
    neg_sq,div_pow,lt_div_iff₀ (sq_pos_of_pos hd)]
  linarith only [hle,congrArg (fun v => p.q*(x*val p x-p.C)*den p x*v) ((eq_div_iff hd').mp hc)]

end FourCycles.Saddle.Source
