module

public import FourCycles.JacobiLate
public import FourCycles.AffineResponse
public import FourCycles.ResponseForward
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The short-flight estimate at affine slope one quarter (Lemma 15.13)

Six differentiations prove the power-series inequality at every
positive duration. The exponential estimate at duration eight
is reduced to rational bounds for Euler's number.
-/

noncomputable section

namespace FourCycles.Jacobi

namespace Affine

open Set Real Filter

private def even (a b c d e f g x : ℝ) :=
  (a*x+b*x^3)*sinh x + (c+d*x^2)*cosh x + (e+f*x^2+g*x^4)

private def odd (a b c d e f x : ℝ) :=
  (a+b*x^2)*sinh x + (c*x+d*x^3)*cosh x + (e*x+f*x^3)

private theorem even_deriv (a b c d e f g x : ℝ) :
    HasDerivAt (even a b c d e f g) (odd (a+c) (3*b+d) (a+2*d) b (2*f) (4*g) x) x := by
  have h₁ := (((hasDerivAt_id x).const_mul a).add ((hasDerivAt_pow 3 x).const_mul b)).mul
    (hasDerivAt_sinh x)
  have h₂ := (((hasDerivAt_pow 2 x).const_mul d).const_add c).mul (hasDerivAt_cosh x)
  have h₃ := (((hasDerivAt_pow 2 x).const_mul f).const_add e).add ((hasDerivAt_pow 4 x).const_mul g)
  convert! (h₁.add h₂).add h₃ using 1
  simp only [odd, Pi.add_apply, id_eq]
  ring

private theorem odd_deriv (a b c d e f x : ℝ) :
    HasDerivAt (odd a b c d e f) (even (2*b+c) d (a+c) (b+3*d) e (3*f) 0 x) x := by
  have h₁ := (((hasDerivAt_pow 2 x).const_mul b).const_add a).mul (hasDerivAt_sinh x)
  have h₂ := (((hasDerivAt_id x).const_mul c).add ((hasDerivAt_pow 3 x).const_mul d)).mul
    (hasDerivAt_cosh x)
  have h₃ := ((hasDerivAt_id x).const_mul e).add ((hasDerivAt_pow 3 x).const_mul f)
  convert! (h₁.add h₂).add h₃ using 1
  simp only [even, Pi.add_apply, id_eq]
  ring

private def Positive (f : ℝ → ℝ) := ∀ x, 0 < x → 0 < f x

private theorem positive {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (h₀ : f 0 = 0) (hp : Positive g) : Positive f := by
  intro x hx
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => h y)
  rw [h₀, sub_zero, sub_zero] at he
  exact (div_pos_iff_of_pos_right hx).mp (he ▸ hp u hu.1)

private theorem even_pos {a b c d e f g : ℝ} (h : c+e=0)
    (hp : Positive (odd (a+c) (3*b+d) (a+2*d) b (2*f) (4*g))) :
    Positive (even a b c d e f g) :=
  positive (even_deriv _ _ _ _ _ _ _) (by simpa [even] using h) hp

private theorem odd_pos {a b c d e f : ℝ}
    (hp : Positive (even (2*b+c) d (a+c) (b+3*d) e (3*f) 0)) :
    Positive (odd a b c d e f) := positive (odd_deriv _ _ _ _ _ _) (by simp [odd]) hp

def num (x : ℝ) := x*sinh x - 4*(cosh x-1) + x^2

def den (x : ℝ) := 2*x*sinh x - 2*(cosh x-1) - x^2

def ratio (x : ℝ) := 9*sinh (x/3)^3/(2*(sinh x-x))

/-- Affine excess at slope one quarter, with half-duration `x`. -/
def excess (x : ℝ) := num x / (3*den x) - 2/3*(ratio x-1)

theorem numerator {x : ℝ} (hx : 0 < x) : 90*num x ≤ x^2*den x := by
  have h : Positive (even (-90) 2 360 (-2) (-360) (-88) (-1)) := by
    apply even_pos (by norm_num)
    norm_num
    apply odd_pos
    norm_num
    apply even_pos (by norm_num)
    norm_num
    apply odd_pos
    norm_num
    apply even_pos (by norm_num)
    norm_num
    apply odd_pos
    norm_num
    intro y hy
    have hv : 0 < sinh y := sinh_pos_iff.mpr hy
    have hc := cosh_pos y
    unfold even
    positivity
  have hp := h x hx
  unfold even at hp
  unfold num den
  nlinarith only [hp]

end Affine


namespace Affine

open Set Real

theorem denominator {x : ℝ} (hx : 0 < x) : 0 < den x := by
  have h : Positive (even 2 0 (-2) 0 2 (-1) 0) := by
    apply even_pos (by norm_num)
    norm_num
    intro y hy
    have hc := one_lt_cosh.mpr hy.ne'
    unfold odd
    nlinarith only [mul_lt_mul_of_pos_left hc hy]
  have hv := h x hx
  unfold even at hv
  unfold den
  linarith only [hv]

/-- The affine clock at slope one quarter dominates the clock at
slope two ninths. -/
theorem clock_ratio {x : ℝ} (hx : 0 < x) : 1 ≤ ratio x := by
  have h : Positive (fun y => sinh y - 27*sinh (y/3) + 8*y) := by
    apply positive (g := fun y => cosh y - 9*cosh (y/3) + 8)
    · intro y
      convert! ((hasDerivAt_sinh y).sub (((hasDerivAt_id y).div_const 3).sinh.const_mul 27)).add
        ((hasDerivAt_id y).const_mul 8) using 1
      simp only [id_eq]; ring
    · simp
    apply positive (g := fun y => sinh y - 3*sinh (y/3))
    · intro y
      convert! ((hasDerivAt_cosh y).sub (((hasDerivAt_id y).div_const 3).cosh.const_mul 9)).add_const 8 using 1
      simp only [id_eq]; ring
    · norm_num
    intro y hy
    have hh := sinh_three_mul (y/3)
    rw [show 3*(y/3) = y by ring] at hh
    have hp := pow_pos (sinh_pos_iff.mpr (show 0 < y/3 by linarith)) 3
    linarith only [hh, hp]
  have he := sinh_three_mul (x/3)
  rw [show 3*(x/3)=x by ring] at he
  have hh := h x hx
  have hl : x < sinh x := self_lt_sinh_iff.mpr hx
  rw [ratio, le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hl))]
  linarith only [he, hh]

theorem short_bound {x : ℝ} (hx : 0 < x) : excess x ≤ x^2/270 := by
  have hd := denominator hx
  have hn : num x / (3*den x) ≤ x^2/270 := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith only [numerator hx])
  unfold excess
  linarith only [hn, clock_ratio hx]

end Affine


namespace Affine

open Set Real

private theorem exp_four : 54.597 ≤ exp 4 ∧ exp 4 ≤ 54.599 := by
  have hl := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4
  have hu := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4
  rw [← exp_nat_mul] at hl hu
  norm_num at hl hu
  constructor <;> linarith only [hl, hu]

private theorem exp_lower : 3.7936 ≤ exp (4/3) := by
  by_contra! hn
  have h := pow_le_pow_left₀ (exp_pos _).le hn.le 3
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith only [h, exp_four.1]

private theorem hyperbolic_four : 27.28 ≤ sinh 4 ∧ sinh 4 ≤ 27.3 ∧
    27.3 ≤ cosh 4 ∧ cosh 4 ≤ 27.32 ∧ 1.7649 ≤ sinh (4/3) := by
  obtain ⟨hl, hu⟩ := exp_four
  have lo := one_div_le_one_div_of_le (exp_pos _) hu
  have hi := one_div_le_one_div_of_le (by norm_num) hl
  have hs := one_div_le_one_div_of_le (by norm_num) exp_lower
  rw [sinh_eq, cosh_eq, sinh_eq, exp_neg, exp_neg]
  simp only [← one_div]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [hl, hu, lo, hi, exp_lower, hs]

theorem eight : excess 4 < 1/250 := by
  obtain ⟨hs, hs', hc, hc', hv⟩ := hyperbolic_four
  have hu : num 4 / (3*den 4) ≤ 0.0447 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) (denominator (by norm_num)))]
    unfold num den
    linarith only [hs, hs', hc, hc']
  have hr : 1.0615 ≤ ratio 4 := by
    rw [ratio, le_div_iff₀ (by linarith only [hs])]
    linarith only [hs', pow_le_pow_left₀ (by norm_num) hv 3]
  unfold excess
  linarith only [hu, hr]

end Affine


namespace Affine

open Set Real Filter
open scoped Topology

/-- The two simplified affine formulas at slope `1/4` and the
comparison from the turn required by Lemma 15.13. -/
structure QuarterFlight {T : ℝ} (e : Cut.CutPair T) where
  ref : Cut.CutPair T
  limit : Cut.AffineLimit ref 0
  nFormula : ∀ t, 0 < t → ref.N t-1/3 = num (t/2)/(3*den (t/2))
  fFormula : ∀ t, 0 < t → 9/2 * (1-Cut.base t)^3 * ref.F t = ratio (t/2)
  initial : Tendsto (e.F/ref.F) (𝓝[>] 0) (𝓝 1)
  order : ∀ t ∈ Ioo 0 T, ref.u t ≤ e.u t ∧ e.u t ≤ Cut.base t

theorem QuarterFlight.formula {T : ℝ} {e : Cut.CutPair T} (q : QuarterFlight e)
    {t : ℝ} (ht : 0 < t) : q.ref.energy t = excess (t/2) := by
  unfold Cut.CutPair.energy excess
  rw [← q.nFormula _ ht, ← q.fFormula _ ht]
  ring

theorem QuarterFlight.estimate {T : ℝ} {e : Cut.CutPair T} (q : QuarterFlight e)
    (hp : 0 < T) (ht : T ≤ 8) : e.energy T ≤ min (T^2/1080) (1/250) := by
  have ho : e.energy T ≤ q.ref.energy T := by
    apply Cut.CutPair.energy_le e q.ref hp
    intro x hx
    obtain ⟨hl, hu⟩ := q.order _ hx
    exact ⟨hl, hu, e.toClock.order q.ref.toClock q.initial (Ioo_subset_Ioc_self hx)
      (fun t h => (q.order t ⟨h.1, h.2.trans hx.2⟩).1)⟩
  have hm : MonotoneOn q.ref.energy (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun _ hx => (q.limit.derivative _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (q.limit.derivative _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(q.limit.derivative _ hx').deriv, Cut.CutPair.variation]
    exact mul_nonneg (q.limit.pos _ hx').le (Cut.phi_min (Late.base_mem hx') (q.limit.speed _ hx'))
  apply ho.trans
  apply le_min
  · rw [q.formula hp]
    linarith only [short_bound (show 0 < T/2 by linarith)]
  · have h := hm hp (by norm_num : (8:ℝ) ∈ Ioi 0) ht
    rw [q.formula (by norm_num : (0:ℝ) < 8), show (8:ℝ)/2 = 4 by norm_num] at h
    exact h.trans eight.le

end Affine


namespace Affine

open Set Real Filter
open scoped Topology

/-- Outgoing time at affine slope one quarter. -/
def time (t : ℝ) := 2-t/(exp (t/2)-1)

theorem gap_pos {t : ℝ} (ht : 0 < t) : 0 < exp (t/2)-1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr (half_pos ht))

theorem time_bounds {t : ℝ} (ht : 0 < t) : 2*t/(t+4) ≤ time t ∧ time t < 2 := by
  have he := gap_pos ht
  have hp : 0 < t+4 := by linarith
  unfold time
  constructor
  · rw [le_sub_iff_add_le]
    field_simp
    nlinarith only [quadratic_le_exp_of_nonneg (half_pos ht).le]
  · linarith only [div_pos ht he]

theorem time_pos {t : ℝ} (ht : 0 < t) : 0 < time t := lt_of_lt_of_le (by positivity) (time_bounds ht).1

theorem time_short {t : ℝ} (ht : 0 < t) : 1/time t ≤ 1/2+2/t := by
  calc
    _ ≤ 1/(2*t/(t+4)) := one_div_le_one_div_of_le (by positivity) (time_bounds ht).1
    _ = 1/2+2/t := by field_simp; ring

theorem time_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt time ((1-(1-t/2)*exp (t/2))/(exp (t/2)-1)^2) t := by
  convert! ((hasDerivAt_id t).div (((hasDerivAt_id t).div_const 2).exp.sub_const 1)
    (gap_pos ht).ne').const_sub 2 using 1
  simp only [id_eq]
  ring

theorem time_mono : MonotoneOn time (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun t ht => (time_deriv ht).continuousAt.continuousWithinAt)
    (fun t ht => (time_deriv (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(time_deriv (interior_subset ht)).deriv]
  apply div_nonneg _ (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t/2))) (exp_pos (t/2)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith only [h]

theorem time_long {t : ℝ} (ht : 8 ≤ t) : 1/time t ≤ 11/20 := by
  have h := time_mono (by norm_num : (8:ℝ) ∈ Ioi 0) (show 0 < t by linarith) ht
  have hh : 20/11 ≤ time 8 := by
    unfold time
    rw [show (8:ℝ)/2=4 by norm_num, le_sub_comm, div_le_iff₀ (by linarith only [exp_four.1])]
    linarith only [exp_four.1]
  rw [div_le_iff₀ (time_pos (by linarith))]
  linarith only [hh, h]

end Affine


namespace Visits

open Set Real Filter
open scoped Topology

variable {tE tiEE T : ℝ} {i : SingularFlight tE tiEE} (a : Visits i T)

/-- The chord estimate needed by the linear trial function. -/
def ArcBound (i : SingularFlight tE tiEE) :=
  ∀ x ∈ Ioo (0:ℝ) 1, (1/4-i.C.a (i.C.τ-i.C.τ*x))*(1-x^2)^2 ≤ i.δ

include a

/-- A Riccati form of the trial function argument for short flights.
The weight `(1-x)²` reduces the potential to at most
`δ/(1+x)²`; its primitive vanishes at zero and equals `δ/2` at one. -/
theorem trial_inner (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r) (h : ArcBound i)
    {d : ℝ} (hd : d ∈ Ioo 0 i.C.τ) : i.aTurn ≤ 1/d + i.δ*d/2 := by
  let v := Conjugate.V i.C
  let s := fun x => i.C.τ-d*x
  have hs : ∀ x ∈ Icc (0:ℝ) 1, s x ∈ Ioc 0 i.C.τ := by
    intro x hx
    unfold s
    exact ⟨sub_pos.mpr ((mul_le_of_le_one_right hd.1.le hx.2).trans_lt hd.2),
      sub_le_self _ (mul_nonneg hd.1.le hx.1)⟩
  have hv : ∀ x ∈ Icc (0:ℝ) 1, s x ∈ Ioo 0 i.C.t :=
    fun x hx => ⟨(hs x hx).1, (hs x hx).2.trans_lt i.C.turn.2⟩
  have hd' : ∀ x, HasDerivAt s (-d) x := by
    intro x
    convert! ((hasDerivAt_id x).const_mul d).const_sub i.C.τ using 1
    rw [mul_one]
  have hpot : ∀ x ∈ Ioo (0:ℝ) 1, (1-x)^2*(1/4-i.C.a (s x)) ≤ i.δ/(1+x)^2 := by
    intro x hx
    have hx' : i.C.τ-i.C.τ*x ∈ Ioc 0 i.C.τ :=
      ⟨by nlinarith only [mul_pos i.C.turn.1 (sub_pos.mpr hx.2)],
        sub_le_self _ (mul_nonneg i.C.turn.1.le hx.1.le)⟩
    have hle : i.C.τ-i.C.τ*x ≤ s x := sub_le_sub_left (mul_le_mul_of_nonneg_right hd.2.le hx.1.le) _
    have hm := (slope_order ext).1 hx' (hs _ (Ioo_subset_Icc_self hx)) hle
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hx.1]))]
    nlinarith only [h x hx, mul_le_mul_of_nonneg_right hm (sq_nonneg (1-x^2))]
  let r := fun x => v.D (s x)/v.X (s x)
  have hr : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt r (d*(r x ^2-(1/4-i.C.a (s x)))) x := by
    intro x hx
    have hpos : 0 < v.X (s x) := Conjugate.posV (hv _ hx)
    convert! (((v.second _ (hv _ hx)).div (v.first _ (hv _ hx)) hpos.ne').comp x (hd' x)) using 1
    unfold r
    field_simp
    ring
  let f := fun x => d*(1-x)^2*r x + x + i.δ*d^2*(x/(1+x))
  have hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f ((d*(1-x)*r x-1)^2 +
      d^2*(i.δ/(1+x)^2 - (1-x)^2*(1/4-i.C.a (s x)))) x := by
    intro x hx
    have hp : 0 < 1+x := by linarith only [hx.1]
    have hi := hasDerivAt_id x
    have h₁ := (((hi.const_sub 1).pow 2).const_mul d).mul (hr _ hx)
    have h₂ := (hi.div (hi.const_add 1) hp.ne').const_mul (i.δ*d^2)
    convert! (h₁.add hi).add h₂ using 1
    simp only [id_eq, Pi.pow_apply]
    ring
  have hm : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hf _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hf _ (Ioo_subset_Icc_self hx)).deriv]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hpot _ hx)))
  have h₀ : r 0 = i.aTurn := by
    simp only [r, s, v, mul_zero, sub_zero, a.turn_derivs.2.1, (Conjugate.turn_values (C := i.C)).2.1]
    exact mul_div_cancel_right₀ _ (i.C.columns_pos i.C.turn).1.ne'
  have hh := hm (show (0:ℝ) ∈ Icc 0 1 by norm_num) (show (1:ℝ) ∈ Icc 0 1 by norm_num) (by norm_num)
  norm_num [f, h₀] at hh
  have hp := hd.1
  field_simp
  linarith only [hh]

theorem trial (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r) (h : ArcBound i)
    {d : ℝ} (hd : d ∈ Ioc 0 i.C.τ) : i.aTurn ≤ 1/d + i.δ*d/2 := by
  have hp := hd.1.ne'
  have hc : ContinuousAt (fun y : ℝ => 1/y + i.δ*y/2) d := by fun_prop
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio d)))
  filter_upwards [Ioo_mem_nhdsLT hd.1] with x hx
  exact a.trial_inner ext h ⟨hx.1, hx.2.trans_le hd.2⟩

/-- The two outgoing slope bounds used in the early-switch test. -/
theorem slope_bounds (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r) (hδ : 0 ≤ i.δ)
    (h : ArcBound i) (htime : Affine.time T ≤ i.C.τ) :
    i.aTurn ≤ 1/2+i.δ+2/T ∧ (8 ≤ T → i.aTurn ≤ 11/20+i.δ) := by
  have hp := a.duration_pos
  have ht := a.trial ext h ⟨Affine.time_pos hp, htime⟩
  have hd := mul_le_mul_of_nonneg_left (Affine.time_bounds hp).2.le hδ
  constructor
  · linarith only [ht, hd, Affine.time_short hp]
  · intro hl
    linarith only [ht, hd, Affine.time_long hl]

end Visits


namespace Visits

open Set Real Filter

variable {tE tiEE T : ℝ} {i : SingularFlight tE tiEE} (a : Visits i T)

private theorem from_turn {f g : ℝ → ℝ} {u : ℝ} (hd : ∀ x ∈ Ioc 0 u, HasDerivAt f (g x) x)
    (hs : ∀ x ∈ Ioo 0 u, g x ≤ 0) (he : f u = 0) : ∀ x ∈ Ioo 0 u, 0 ≤ f x := by
  have hm : AntitoneOn f (Ioc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    rw [interior_Ioc]
    intro x hx
    rw [(hd _ (Ioo_subset_Ioc_self hx)).deriv]
    exact hs _ hx
  intro x hx
  exact he.symm.trans_le (hm (Ioo_subset_Ioc_self hx) ⟨hx.1.trans hx.2, le_rfl⟩ hx.2.le)

/-- Height dominates the parabolic chord. The proof differentiates
two auxiliary expressions that vanish at the turn. -/
theorem parabolic_height (hc : ContinuousOn a.Y (Icc 0 i.C.τ)) (hzero : a.Y 0 = 0)
    (hW : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ a.W (a.Y s)) (hs : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : a.Y i.C.τ * (1-x^2) ≤ a.Y (i.C.τ-i.C.τ*x) := by
  have ha : Ioc (0:ℝ) i.C.τ ⊆ Ioo 0 i.C.t := fun _ hx => ⟨hx.1, hx.2.trans_lt i.C.turn.2⟩
  have hb : Ioc (0:ℝ) i.C.τ ⊆ Ioo 0 T := fun _ hx => ⟨hx.1, (ha hx).2.trans_eq a.duration.symm⟩
  let g := fun s => (i.C.τ-s)*(i.vel s+a.W (a.Y s)) - i.vel s
  let k := fun s => (i.C.τ-s)*i.vel s - 2*(a.Y i.C.τ-a.Y s)
  have hg : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ g s := by
    apply from_turn (g := fun s => (i.C.τ-s)*((i.C.a s-1)*i.vel s-a.W (a.Y s)))
    · intro s h
      have hvel := a.force _ (hb h)
      convert! (((hasDerivAt_id s).const_sub i.C.τ).mul
        (hvel.add (a.force_deriv (ha h)))).sub hvel using 1
      simp only [id_eq, Function.comp_apply, Pi.add_apply]
      ring
    · intro s h
      have hv : 0 ≤ i.vel s := sub_nonneg.mpr (i.C.outgoing _ ⟨h.1.le, h.2⟩).le
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2.le)
        (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs _ h)) hv).trans (hW _ h)))
    · simp [g, turn_speed]
  have hk : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ k s := by
    apply from_turn (g := -g)
    · intro s h
      convert! ((((hasDerivAt_id s).const_sub i.C.τ).mul (a.force _ (hb h))).sub
        (((a.height _ (hb h)).const_sub (a.Y i.C.τ)).const_mul 2)) using 1
      simp only [g, Pi.neg_apply, id_eq]
      ring
    · exact fun _ h => neg_nonpos.mpr (hg _ h)
    · simp [k]
  let r := fun s => (a.Y i.C.τ-a.Y s)/(i.C.τ-s)^2
  have hr : ∀ s ∈ Ioo 0 i.C.τ, HasDerivAt r (-k s/(i.C.τ-s)^3) s := by
    intro s h
    have hv := sub_pos.mpr h.2
    convert! ((a.height _ (hb (Ioo_subset_Ioc_self h))).const_sub (a.Y i.C.τ)).div
      (((hasDerivAt_id s).const_sub i.C.τ).pow 2) (pow_ne_zero _ hv.ne') using 1
    simp only [k, Pi.pow_apply, id_eq]
    field_simp
    ring
  have hm : AntitoneOn r (Ico 0 i.C.τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      ((continuousOn_const.sub (hc.mono Ico_subset_Icc_self)).div
        ((continuousOn_const.sub continuousOn_id).pow 2) (fun _ h => pow_ne_zero _ (sub_pos.mpr h.2).ne'))
    · rw [interior_Ico]
      exact fun _ h => (hr _ h).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro s h
      change deriv r s ≤ 0
      rw [(hr _ h).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hk _ h)) (pow_nonneg (sub_nonneg.mpr h.2.le) _)
  have hτ := i.C.turn.1
  have hv := mul_pos hτ hx.1
  have ht : i.C.τ-i.C.τ*x ∈ Ico 0 i.C.τ := by
    constructor <;> nlinarith only [hv, mul_pos hτ (sub_pos.mpr hx.2)]
  have hh := hm ⟨le_rfl, hτ⟩ ht ht.1
  unfold r at hh
  rw [hzero, sub_zero, sub_zero, sub_sub_cancel, div_le_div_iff₀ (sq_pos_of_pos hv) (sq_pos_of_pos hτ)] at hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hτ)
  nlinarith only [hh]

end Visits


namespace Visits

open Set Real

variable {tE tiEE T : ℝ} {i : SingularFlight tE tiEE} (a : Visits i T)

theorem rising (hc : ContinuousOn a.Y (Icc 0 i.C.τ)) : StrictMonoOn a.Y (Icc 0 i.C.τ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  rw [interior_Icc]
  intro s hs
  rw [(a.height s ⟨hs.1, (hs.2.trans i.C.turn.2).trans_eq a.duration.symm⟩).deriv]
  exact sub_pos.mpr (i.C.outgoing _ ⟨hs.1.le, hs.2⟩)

theorem chord_square (c : ExteriorArc i.C.τ i.δ) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    (1/4-deriv c.V z)*z^2 ≤ i.δ := by
  have h := chord_estimate hz c.slope c.power c.section_nonneg c.concavity
  have he := Real.rpow_le_rpow_of_exponent_ge hz.1 hz.2 (show -(2:ℝ) ≤ -(3/2) by norm_num)
  rw [Real.rpow_neg hz.1.le (2:ℝ), Real.rpow_two] at he
  have ht := sub_pos.mpr (c.slope 1 (by norm_num))
  have hu := h.trans (mul_le_mul_of_nonneg_left he ht.le)
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hz.1)] at hu
  have hv : z^2 ≤ 1 := pow_le_one₀ hz.1.le hz.2
  linarith only [hu, mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr c.muBound.le), c.deficit]

/-- The parabolic height bound and the projected force chord together
give the potential bound for the trial argument. -/
theorem arc_bound (c : ExteriorArc i.C.τ i.δ) (hc : ContinuousOn a.Y (Icc 0 i.C.τ))
    (hzero : a.Y 0 = 0) (hW : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ a.W (a.Y s))
    (hslope : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s = deriv c.V (a.Y s/a.Y i.C.τ)) : ArcBound i := by
  have hm := a.rising hc
  have ht := i.C.turn.1
  have hH : 0 < a.Y i.C.τ := hzero ▸ hm ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hy : ∀ s ∈ Ioo 0 i.C.τ, a.Y s/a.Y i.C.τ ∈ Ioc (0:ℝ) 1 := by
    intro s h
    have hv := Ioo_subset_Icc_self h
    exact ⟨div_pos (hzero ▸ hm ⟨le_rfl, ht.le⟩ hv h.1) hH,
      (div_le_one hH).mpr (hm hv ⟨ht.le, le_rfl⟩ h.2).le⟩
  have hs : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1/4 := fun s h =>
    (hslope s h).trans_le ((c.slope _ (hy s h)).trans c.muBound).le
  intro x hx
  let s := i.C.τ-i.C.τ*x
  have h : s ∈ Ioo 0 i.C.τ := by
    unfold s
    constructor <;> nlinarith only [mul_pos ht hx.1, mul_pos ht (sub_pos.mpr hx.2)]
  have hv : 1-x^2 ≤ a.Y s/a.Y i.C.τ := by
    rw [le_div_iff₀ hH, mul_comm]
    exact a.parabolic_height hc hzero hW (fun t hu => (hs t hu).trans (by norm_num)) hx
  have hbound := chord_square c (hy s h)
  rw [← hslope s h] at hbound
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hx.1.le hx.2.le))
    hv 2) (sub_nonneg.mpr (hs _ h))).trans hbound

end Visits


namespace Affine

open Set Real Filter
open scoped Topology

theorem time_limit : Tendsto time (𝓝[>] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun t => exp (t/2)) (1/2) 0 := by
    convert! ((hasDerivAt_id (0:ℝ)).div_const 2).exp using 1
    norm_num
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  have he := (h.inv₀ (by norm_num)).const_sub 2
  rw [show (2:ℝ) - (1/2)⁻¹ = 0 by norm_num] at he
  refine he.congr' (.of_forall fun x => ?_)
  simp [time, slope, div_eq_mul_inv, mul_comm]

theorem time_response {t : ℝ} (ht : 0 < t) :
    HasDerivAt time ((1-Response.Order.Affine.Z 0 t)/2) t := by
  have hp := exp_pos (t/2)
  have hg := gap_pos ht
  have he : cosh (t/2)-1 = (exp (t/2)-1)^2 / (2*exp (t/2)) := by
    rw [cosh_eq, exp_neg]
    field_simp
    ring
  convert! time_deriv ht using 1
  simp only [Response.Order.Affine.Z, Response.Order.Affine.R, Response.Order.Affine.L,
    Response.Order.Affine.c, Response.Order.Affine.d, zero_mul, cos_zero, if_true, he, sinh_eq, exp_neg]
  field_simp
  ring

end Affine

namespace Visits

open Set Real Filter
open scoped Topology

variable {tE tiEE T : ℝ} {i : SingularFlight tE tiEE} (a : Visits i T)

include a in
/-- Cooperative comparison with the affine input `1/4` yields the
lower bound for the available outgoing duration. -/
theorem time_order (hs : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1/4) : Affine.time T ≤ i.C.τ := by
  have hz : ∀ t ∈ Ioo 0 T, a.z t ≤ Response.Order.Affine.Z 0 t := by
    intro t ht
    exact (a.response.forward (Response.Order.Affine.star T).toCurve le_rfl ht (by simp)
      (fun u hu => by
        change i.C.a (a.s u) ≤ Response.Order.Affine.lam 0
        simpa [Response.Order.Affine.lam] using hs _ (a.out _ ⟨hu.1, hu.2.trans_lt ht.2⟩))).1
  have hm : AntitoneOn (Affine.time + a.s) (Ioc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      ((show ContinuousOn Affine.time (Ioc 0 T) from fun _ hx =>
          (Affine.time_response hx.1).continuousAt.continuousWithinAt).add (a.cont.mono Ioc_subset_Icc_self))
    · rw [interior_Ioc]
      exact fun _ hx => ((Affine.time_response hx.1).add (a.times_z hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      change deriv (Affine.time+a.s) x ≤ 0
      rw [((Affine.time_response hx.1).add (a.times_z hx)).deriv]
      linarith only [hz _ hx]
  have h := Affine.time_limit.add a.s_limit
  rw [zero_add] at h
  apply ge_of_tendsto h
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with x hx
  simpa only [Pi.add_apply, a.launch, add_zero] using hm (Ioo_subset_Ioc_self hx) ⟨a.duration_pos, le_rfl⟩ hx.2.le

theorem slope_of_arc (c : ExteriorArc i.C.τ i.δ) (hc : ContinuousOn a.Y (Icc 0 i.C.τ))
    (hzero : a.Y 0 = 0) (hW : ∀ s ∈ Ioo 0 i.C.τ, 0 ≤ a.W (a.Y s))
    (hslope : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s = deriv c.V (a.Y s/a.Y i.C.τ))
    (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r) (hδ : 0 ≤ i.δ) :
    i.aTurn ≤ 1/2+i.δ+2/T ∧ (8 ≤ T → i.aTurn ≤ 11/20+i.δ) := by
  apply a.slope_bounds ext hδ (a.arc_bound c hc hzero hW hslope)
  apply a.time_order
  intro s hs
  unfold SingularFlight.δ at hδ
  linarith only [slope_max ext ⟨hs.1, hs.2.trans i.C.turn.2⟩, hδ]

end Visits

end FourCycles.Jacobi
