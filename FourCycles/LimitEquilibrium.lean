module

public import FourCycles.NormalCoercivity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Limiting equilibrium in Lemma 5.5

The lower estimate (5.14) on β is an input. The argument works
with the weaker bound (1+A)θ ≤ β.
-/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

variable (p : Params)

def Bounds : Prop :=
  p.angular ∧ 1 < p.A ∧ 0 ≤ p.α ∧ (1+p.A)*p.θ ≤ p.β

theorem bounds_of_beta_estimate (ha : p.angular) (hA : 0 < p.A) (hstar : p.pStar ≤ p.p)
    (hα : 0 ≤ p.α) (hβ : (1+p.A)*125*p.k*p.θ/32 ≤ p.β) : Bounds p := by
  have h1 := p.k_gt ha.2.1
  have h2 : 2/3 < p.p := by unfold Params.pStar at hstar; linarith
  have h3 := (lt_div_iff₀ (show 0 < 1+p.A by positivity)).mp h2
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ 125*p.k/32 by linarith)
    (mul_pos (show 0 < 1+p.A by positivity) ha.2.2.2).le
  exact ⟨ha,by linarith,hα,by linarith⟩

def c₁ := (p.A-1)*p.A*p.t
def c₂ := p.q*p.A^2*p.t^2
def slope (y : ℝ) := 2*p.C*y + p.e - c₁ p/y^2 - 2*c₂ p/y^3

theorem estimates (hp : Bounds p) :
    p.e < 0 ∧ 2*p.C*p.A + p.e < 0 ∧ 0 < c₁ p ∧ 0 < c₂ p := by
  obtain ⟨ha,hA,hα,hβ⟩ := hp
  have hq := ha.1
  have hk : 0 < p.k := by linarith [p.k_gt ha.2.1]
  have ht : 0 < p.t := by unfold Params.t; positivity
  have hb := ha.2.2.2
  have hC : p.C < p.θ := by
    unfold Params.θ
    have h : 0 < p.q*(1+p.q)/(p.k*(1+2*p.q)^2) := by positivity
    linarith
  have he := p.interpolate_e (by linarith) (by positivity)
  have hsum : 0 < p.C+(1+p.q)*p.t^2 := by rw [← p.theta_add_xi hk.ne']; exact add_pos hb (p.xi_pos ha)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [he,hα,hβ,mul_pos (show 0 < 1+p.A by linarith) hb,
      mul_neg_of_pos_of_neg hsum (show 1-p.A < 0 by linarith)]
  · linarith only [he,hα,hβ,mul_lt_mul_of_pos_left hC (show 0 < 1+p.A by linarith),
      mul_neg_of_pos_of_neg (show 0 < (1+p.q)*p.t^2 by positivity) (show 1-p.A < 0 by linarith)]
  · unfold c₁; positivity
  · unfold c₂; positivity

theorem slope_neg (hp : Bounds p) {y : ℝ} (hy : 0 < y) (h : y ≤ p.A ∨ p.C ≤ 0) :
    slope p y < 0 := by
  obtain ⟨he,he',h1,h2⟩ := estimates p hp
  have hh : 2*p.C*y + p.e < 0 := by
    rcases le_total p.C 0 with hc|hc
    · nlinarith only [he,mul_nonpos_of_nonpos_of_nonneg hc hy.le]
    rcases h with h|h
    · linarith only [mul_le_mul_of_nonneg_left h hc,he']
    · nlinarith only [he,mul_nonpos_of_nonpos_of_nonneg h hy.le]
  unfold slope
  linarith only [hh,show 0 < c₁ p / y^2 by positivity,show 0 < 2*c₂ p/y^3 by positivity]

theorem slope_deriv {y : ℝ} (hy : y ≠ 0) : HasDerivAt p.R (slope p y) y := by
  let f (y : ℝ) := p.C*y^2+p.e*y+p.j-p.A*p.t+c₁ p/y+c₂ p/y^2
  have he : p.R =ᶠ[𝓝 y] f := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact p.R_expand hx
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hd := hasDerivAt_id' y
  have h2 := hd.fun_pow 2
  have hp := (((h2.const_mul p.C).fun_add (hd.const_mul p.e)).add_const p.j).sub_const (p.A*p.t)
  have h3 := (hasDerivAt_const y (c₁ p)).fun_div hd hy
  have h4 := (hasDerivAt_const y (c₂ p)).fun_div h2 (pow_ne_zero _ hy)
  convert! (hp.fun_add h3).fun_add h4 using 1
  simp only [slope,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem decreasing (hp : Bounds p) : StrictAntiOn p.R (Ioc 0 p.A) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 p.A)
    (fun y hy => (slope_deriv p hy.1.ne').continuousAt.continuousWithinAt)
  intro y hy
  obtain ⟨h1,h2⟩ := interior_subset hy
  rw [(slope_deriv p h1.ne').deriv]
  exact slope_neg p hp h1 (.inl h2)

def Rpoly (y : ℝ) :=
  (p.C*y^2+p.e*y+p.j-p.A*p.t)*y^2+c₁ p*y+c₂ p

theorem Rpoly_eq {y : ℝ} (hy : y ≠ 0) : Rpoly p y = p.R y*y^2 := by
  rw [p.R_expand hy]
  unfold Rpoly c₁ c₂
  field_simp

theorem root (hp : Bounds p) : ∃! y, y ∈ Ioc 0 p.A ∧ p.R y = 0 := by
  have hA : 0 < p.A := by linarith [hp.2.1]
  have hα : 0 ≤ -p.R p.A/(1+p.A) := hp.2.2.1
  have hRA : p.R p.A ≤ 0 := by
    have := (le_div_iff₀ (show 0 < 1+p.A by positivity)).mp hα
    linarith
  have hc : Continuous (Rpoly p) := by unfold Rpoly; fun_prop
  have hpos : 0 < Rpoly p 0 := by simpa [Rpoly] using (estimates p hp).2.2.2
  have hneg : Rpoly p p.A ≤ 0 := by
    rw [Rpoly_eq p hA.ne']; exact mul_nonpos_of_nonpos_of_nonneg hRA (sq_nonneg _)
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc' hA.le hc.continuousOn ⟨hneg,hpos.le⟩
  have hy' : y ∈ Ioc 0 p.A := ⟨hy.1.lt_of_ne (by rintro rfl; exact hpos.ne' hz),hy.2⟩
  rw [Rpoly_eq p hy'.1.ne'] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hy'.1.ne')
  exact ⟨y,⟨hy',h0⟩,fun z hz => (decreasing p hp).injOn hz.1 hy' (hz.2.trans h0.symm)⟩

theorem det_eq {y : ℝ} (hy : y ≠ 0) :
    p.field.det (p.xNull y, y) = -y*slope p y := by
  rw [p.xNull_eq]
  simp only [Params.field,Field.det,Poly.dx,Poly.dy,slope,c₁,c₂]
  field_simp
  ring

theorem equilibrium_form (hp : Bounds p) {z : Plane} (hz : 0 ≤ z.2)
    (he : p.field.eval z = 0) : 0 < z.2 ∧ z = (p.xNull z.2,z.2) ∧ p.R z.2 = 0 := by
  have hq := hp.1.1
  have hA := hp.2.1
  have h2 := congrArg Prod.snd he
  rw [Params.field_eval] at h2
  change z.1*z.2+p.A/(1+2*p.q) = 0 at h2
  have hy : 0 < z.2 := by
    refine hz.lt_of_ne ?_
    intro hy
    rw [← hy,mul_zero,zero_add] at h2
    exact (show 0 < p.A/(1+2*p.q) by positivity).ne' h2
  have he' : z = (p.xNull z.2,z.2) := by
    refine Prod.ext ?_ rfl
    rw [p.xNull_eq]
    apply (eq_div_iff hy.ne').mpr
    simp only [Params.t,div_eq_mul_inv] at *
    linarith only [h2]
  rw [he',p.field_nullcline hy.ne'] at he
  exact ⟨hy,he',congrArg Prod.fst he⟩

theorem other_traces (hp : Bounds p) {y : ℝ} (hy : y ∈ Ioc 0 p.A) (h0 : p.R y = 0) :
    OtherTraces p (p.xNull y,y) := by
  intro z hz hn he
  obtain ⟨hpos,heq,hR⟩ := equilibrium_form p hp hz he
  have hi : p.A < z.2 := by
    by_contra! h
    have hh := (decreasing p hp).injOn ⟨hpos,h⟩ hy (hR.trans h0.symm)
    rw [hh] at heq
    exact hn heq
  rw [heq,p.trace_nullcline hpos.ne' (by linarith [hp.1.1])]
  unfold Params.h
  positivity

theorem slope_increasing (hp : Bounds p) (hC : 0 < p.C) :
    StrictMonoOn (slope p) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  obtain ⟨_,_,h1,h2⟩ := estimates p hp
  have hh (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : K/y^n ≤ K/x^n :=
    div_le_div_of_nonneg_left hK (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy.le _)
  unfold slope
  linarith only [hh _ h1.le 2,hh (2*c₂ p) (by positivity) 3,mul_lt_mul_of_pos_left hxy hC]

/-- Any other nonnegative-height equilibrium is a saddle. -/
theorem saddle_above (hp : Bounds p) {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hrx : p.R x = 0) (hry : p.R y = 0) : p.field.det (p.xNull y, y) < 0 := by
  have hy := hx.trans hxy
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope p.R (slope p) hxy
    (fun t ht => (slope_deriv p (hx.trans_le ht.1).ne').continuousAt.continuousWithinAt)
    (fun t ht => slope_deriv p (hx.trans ht.1).ne')
  rw [hrx,hry,sub_self,zero_div] at hc'
  have hC : 0 < p.C := by
    by_contra! he
    exact (slope_neg p hp (hx.trans hc.1) (.inr he)).ne hc'
  have hd := slope_increasing p hp hC (hx.trans hc.1) hy hc.2
  rw [hc'] at hd
  rw [det_eq p hy.ne']
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hy) hd

theorem limiting_mark (hp : Bounds p) :
    ∃ b : Plane, 0 < b.2 ∧ b.2 ≤ p.A ∧ p.field.eval b = 0 ∧
      0 < p.field.det b ∧ p.field.trace b ≤ 0 ∧
      (p.field.trace b = 0 ↔ p.α = 0) ∧ OtherTraces p b ∧
      ∀ z : Plane, 0 ≤ z.2 → z ≠ b → p.field.eval z = 0 → p.field.det z < 0 := by
  obtain ⟨y,⟨hy,h0⟩,_⟩ := root p hp
  have hA := hy.1.trans_le hy.2
  have ht := p.trace_nullcline hy.1.ne' (by linarith [hp.1.1])
  have he : p.field.eval (p.xNull y,y) = 0 := by rw [p.field_nullcline hy.1.ne',h0]; rfl
  have hd : 0 < p.field.det (p.xNull y,y) := by
    rw [det_eq p hy.1.ne']
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos hy.1) (slope_neg p hp hy.1 (.inl hy.2))
  refine ⟨(p.xNull y,y),hy.1,hy.2,he,hd,?_,?_,other_traces p hp hy h0,?_⟩
  · rw [ht, Params.h]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (by linarith [hy.1])) hy.1.le
  · have h1 : 1+y ≠ 0 := by linarith [hy.1]
    have h2 : 1+p.A ≠ 0 := by positivity
    rw [ht]
    simp only [Params.h,Params.α,div_eq_zero_iff,hy.1.ne',h2,h1,or_false,mul_eq_zero,neg_eq_zero,sub_eq_zero]
    exact ⟨fun e => e ▸ h0,fun e => (decreasing p hp).injOn hy ⟨hA,le_rfl⟩ (h0.trans e.symm)⟩
  · intro z hz hn he
    obtain ⟨hz',heq,hR⟩ := equilibrium_form p hp hz he
    have hlt : y < z.2 := by
      by_contra! h
      have hh := (decreasing p hp).injOn ⟨hz',h.trans hy.2⟩ hy (hR.trans h0.symm)
      rw [hh] at heq
      exact hn heq
    rw [heq]
    exact saddle_above p hp hy.1 hlt h0 hR

/-- Convergence of marks is forced by the simple limiting nullcline zero. -/
theorem mark_converges (hp : Bounds p) {v : ℕ → AffineCoeffs}
    (hv : Tendsto v atTop (𝓝 p.affine)) {z : ℕ → Plane}
    (he : ∀ n, (slice p (v n)).field.eval (z n) = 0)
    (hz : ∀ n, (z n).2 ∈ Ioc 0 (v n).1)
    {y : ℝ} (hy : y ∈ Ioc 0 p.A) (hR : p.R y = 0) :
    Tendsto z atTop (𝓝 (p.xNull y,y)) := by
  have heq (n : ℕ) : z n = ((slice p (v n)).xNull (z n).2,(z n).2) := by
    refine Prod.ext ?_ rfl
    have hh := congrArg Prod.snd (he n)
    rw [Params.field_eval] at hh
    rw [Params.xNull_eq]
    apply (eq_div_iff (hz n).1.ne').mpr
    simp only [Params.t,div_eq_mul_inv,Prod.snd_zero] at hh ⊢
    linarith only [hh]
  have hroot (n : ℕ) : Rpoly (slice p (v n)) (z n).2 = 0 := by
    have hh := he n
    rw [heq n,Params.field_nullcline _ (hz n).1.ne'] at hh
    rw [Rpoly_eq _ (hz n).1.ne',show (slice p (v n)).R (z n).2 = 0 from congrArg Prod.fst hh]
    ring
  have hA : Tendsto (fun n => (v n).1) atTop (𝓝 p.A) := hv.fst_nhds
  have hbound : ∀ᶠ n in atTop, (z n).2 ∈ Icc 0 (p.A+1) := by
    filter_upwards [hA.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact ⟨(hz n).1.le,(hz n).2.trans hn.le⟩
  have hconv : Tendsto (fun n => (z n).2) atTop (𝓝 y) := by
    apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hbound
    intro w hw hcluster
    obtain ⟨φ,hφ,ht⟩ := hcluster.tendsto_subseq
    have hu := hv.comp hφ.tendsto_atTop
    have hh : w ≤ p.A := le_of_tendsto_of_tendsto ht (hA.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun n => (hz (φ n)).2)
    have hc : Continuous (fun a : AffineCoeffs × ℝ => Rpoly (slice p a.1) a.2) := by
      simp only [Rpoly,c₁,c₂,Params.t,slice,sliceParams]
      fun_prop
    have he' := hc.continuousAt.tendsto.comp (hu.prodMk_nhds ht)
    have hzero : Rpoly p w = 0 := by
      simp only [Function.comp_def,hroot,slice_self] at he'
      exact tendsto_nhds_unique he' tendsto_const_nhds
    have hpos : 0 < w := by
      refine hw.1.lt_of_ne ?_
      intro ht
      rw [← ht] at hzero
      simp [Rpoly] at hzero
      exact (estimates p hp).2.2.2.ne' hzero
    rw [Rpoly_eq p hpos.ne'] at hzero
    have hwR := (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ hpos.ne')
    exact (decreasing p hp).injOn ⟨hpos,hh⟩ hy (hwR.trans hR.symm)
  have hq := hp.1.1
  have hx : ContinuousAt (fun u : AffineCoeffs × ℝ => (slice p u.1).xNull u.2) (p.affine,y) := by
    have hpos := hy.1
    simp only [Params.xNull,slice,sliceParams]
    fun_prop (disch := positivity)
  have hθ := hx.tendsto.comp (hv.prodMk_nhds hconv)
  exact (hθ.prodMk_nhds hconv).congr' (Eventually.of_forall fun n => (heq n).symm)

end
end FourCycles.Confinement
