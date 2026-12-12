module

public import FourCycles.SaddleHeight
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Global inverse heights for 0 < q < 1

The centrifugal term at zero and the positive power at infinity
make the heights on both wings unbounded.
-/

namespace FourCycles.Saddle
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {p : Params}

theorem unbounded_left (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) (t : ℝ) :
    ∃ x, 0 < x ∧ x < p.A ∧ t < height p x := by
  have hA := hp.1
  let c := p.A/(2*(1+p.q))
  let u := |t-F p p.A|+1
  have hc : 0 < c := by unfold c; positivity
  have hu : 0 < u := by unfold u; positivity
  have ht : t-F p p.A < u := by unfold u; linarith only [le_abs_self (t-F p p.A)]
  obtain ⟨x,hx,hv⟩ := exists_between (lt_min hA (lt_min zero_lt_one
    (lt_min (mul_pos hc hq) (div_pos hc hu))))
  obtain ⟨ha,hv⟩ := lt_min_iff.mp hv
  obtain ⟨h₁,hv⟩ := lt_min_iff.mp hv
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp hv
  refine ⟨x,hx,ha,?_⟩
  have he : x ≤ S p x := by
    have h := Real.rpow_le_rpow_of_exponent_ge hx h₁.le (show p.k ≤ 1 by unfold Params.k; linarith)
    simpa only [Real.rpow_one] using! h
  have hv : c < -x^2*K p x := by
    have hi : -x^2*K p x=2*c-(1-p.A)*x/p.q+x^2/p.k := by unfold K c; field_simp; ring
    have hj : (1-p.A)*x/p.q < c := (div_lt_iff₀ hq).mpr (by linarith only [h₂,mul_pos hA hx])
    rw [hi]
    linarith only [hj,div_pos (sq_pos_of_pos hx) hk]
  rw [height_eq p (by linarith)]
  change t < F p p.A-S p x*K p x
  apply lt_of_mul_lt_mul_right _ (sq_nonneg x)
  linarith only [mul_lt_mul_of_pos_left hv (S_pos p hx),mul_le_mul_of_nonneg_left he hc.le,
    mul_lt_mul_of_pos_right ((lt_div_iff₀ hu).mp h₃) hx,mul_lt_mul_of_pos_right ht (sq_pos_of_pos hx)]

theorem unbounded_right (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) (t : ℝ) :
    ∃ x, p.A < x ∧ t < height p x := by
  have hA := hp.1
  obtain ⟨x,hx,ha,hb⟩ := ((eventually_gt_atTop p.A).and ((eventually_gt_atTop (2*p.k/p.q)).and
    ((tendsto_rpow_atTop hk).eventually (eventually_gt_atTop ((t-F p p.A)*(2*p.k)))))).exists
  have hx' := hA.trans hx
  refine ⟨x,hx,?_⟩
  have hi : (1-p.A)/(p.q*x) < 1/(2*p.k) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [(div_lt_iff₀ hq).mp ha,mul_pos hA hk]
  have hv : K p x < -1/(2*p.k) := by
    unfold K
    rw [show -1/p.k = -2*(1/(2*p.k)) by ring,neg_div]
    linarith only [hi,show 0 < p.A/((1+p.q)*x^2) by positivity]
  have he : t-F p p.A < S p x/(2*p.k) := (lt_div_iff₀ (by positivity)).mpr hb
  rw [height_eq p (by linarith)]
  change t < F p p.A-S p x*K p x
  simp only [div_eq_mul_inv] at he hv
  linarith only [he,mul_lt_mul_of_pos_left hv (S_pos p hx')]

theorem all_left (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) {t : ℝ} (ht : 0 < t) :
    0 < left p t ∧ left p t < p.A ∧ height p (left p t)=t ∧
      HasDerivAt (left p) (heightD p (left p t))⁻¹ t := by
  obtain ⟨x,hx,ha,hv⟩ := unbounded_left hp hq hk t
  obtain ⟨hh,hr⟩ := left_spec p hp hx ha ⟨ht,hv.le⟩
  exact ⟨hx.trans_le hh,hr⟩

theorem all_right (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) {t : ℝ} (ht : 0 < t) :
    p.A < right p t ∧ height p (right p t)=t ∧
      HasDerivAt (right p) (heightD p (right p t))⁻¹ t := by
  obtain ⟨x,ha,hv⟩ := unbounded_right hp hq hk t
  obtain ⟨hh,_,hr⟩ := right_spec p hp ha ⟨ht,hv.le⟩
  exact ⟨hh,hr⟩

theorem S_smooth {n : ℕ} {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ n (S p) x := by
  have hv : ContDiffAt ℝ n (fun x => Real.exp (Real.log x*p.k)) x := by fun_prop (disch := positivity)
  apply hv.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht
  exact Real.rpow_def_of_pos ht _

theorem heightD_smooth {n : ℕ} {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ n (heightD p) x := by
  unfold heightD
  have hs := S_smooth (n := n) (p := p) hx
  fun_prop (disch := positivity)

theorem inverse_smooth (f : ℝ → ℝ)
    (h : ∀ t, 0 < t → 0 < f t ∧ heightD p (f t) ≠ 0 ∧ HasDerivAt f (heightD p (f t))⁻¹ t)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ n f t := by
  induction n with
  | zero =>
    exact contDiffAt_zero.mpr ⟨Ioi 0,Ioi_mem_nhds ht,fun x hx => (h x hx).2.2.continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    let g := fun x => (heightD p (f x))⁻¹
    have hc : ContDiffAt ℝ n g t :=
      ((heightD_smooth (h t ht).1).comp t ih).inv (h t ht).2.1
    refine ⟨fun y => g y • ContinuousLinearMap.id ℝ ℝ,⟨Ioi 0,Ioi_mem_nhds ht,?_⟩,hc.smul contDiffAt_const⟩
    intro y hy
    convert! (h y hy).2.2.hasFDerivAt using 1
    ext
    simp [g,smul_eq_mul,mul_comm]

theorem left_smooth (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ n (left p) t := by
  apply inverse_smooth (p := p) _ _ n ht
  intro x hx
  obtain ⟨hu,hv,_,hd⟩ := all_left hp hq hk hx
  exact ⟨hu,(heightD_left p hu hv).ne,hd⟩

theorem right_smooth (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ n (right p) t := by
  apply inverse_smooth (p := p) _ _ n ht
  intro x hx
  obtain ⟨hv,_,hd⟩ := all_right hp hq hk hx
  have hu := hp.1.trans hv
  exact ⟨hu,(heightD_right p hu hv).ne',hd⟩

theorem W_smooth (hp : p.saddleRange) (n : ℕ) {x : ℝ} (hx : 0 < x) (hne : x ≠ p.A) :
    ContDiffAt ℝ n (W p) x := by
  have hs := S_smooth (n := n) (p := p) hx
  have he : (x-p.A)*(1+x) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (by positivity)
  have hu : (1+2*p.q)*x ≠ 0 := mul_ne_zero hp.2.2.2 hx.ne'
  unfold W Params.R Params.xNull
  fun_prop (disch := assumption)

end
end FourCycles.Saddle
