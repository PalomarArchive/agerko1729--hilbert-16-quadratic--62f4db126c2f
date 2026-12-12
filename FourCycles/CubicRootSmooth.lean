module

public import FourCycles.CubicRoot
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# Smooth dependence of the closure root

Over the compact reciprocal interval the denominators are units of
the Banach algebra of continuous functions. Inversion and integration
give a smooth map of all three polynomial parameters at once. The
positive b-derivative then gives a smooth implicit solution.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Root

open Set Filter MeasureTheory
open scoped Topology ContDiff

abbrev Param := (ℝ × ℝ) × ℝ
def equation (p : Param) := F p.1.1 p.1.2 p.2
def root (p : ℝ × ℝ) := solution p.1 p.2

theorem admissible_params {p : Param} (h : Admissible p.1.1 p.1.2 p.2) :
    ∀ᶠ q in 𝓝 p, Admissible q.1.1 q.1.2 q.2 := by
  have hp : Continuous (fun q : Param × ℝ => P q.1.1.1 q.1.1.2 q.1.2 q.2) := by
    unfold P k
    fun_prop
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  exact continuousAt_const.eventually_lt hp.continuousAt (h x hx)

namespace Banach

private abbrev K := Icc (0 : ℝ) 1
private abbrev A := C(K, ℝ)

private def clip (x : ℝ) : K :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem continuous_clip : Continuous clip :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def mean : A →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..1, f (clip x)
  map_add' f g := intervalIntegral.integral_add
    ((f.continuous.comp continuous_clip).intervalIntegrable 0 1)
    ((g.continuous.comp continuous_clip).intervalIntegrable 0 1)
  map_smul' r f := intervalIntegral.integral_const_mul r (fun x => f (clip x))

private def avg : A →L[ℝ] ℝ := mean.mkContinuous 1 (by
  intro f
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun x => f (clip x)) (fun x _ => f.norm_coe_le_norm _)
  simpa [mean] using h)

private def unitOf (f : A) (hf : ∀ x, f x ≠ 0) : Aˣ where
  val := f
  inv := ⟨fun x => (f x)⁻¹, f.continuous.inv₀ hf⟩
  val_inv := by ext x; exact mul_inv_cancel₀ (hf x)
  inv_val := by ext x; exact inv_mul_cancel₀ (hf x)

private theorem inverse_apply {f : A} (hf : ∀ x, f x ≠ 0) (x : K) :
    Ring.inverse f x = (f x)⁻¹ := by
  have he := Ring.inverse_unit (unitOf f hf)
  exact congrArg (fun g : A => g x) he

private def X : A := ⟨Subtype.val, continuous_subtype_val⟩
private def den (x : A) (p : Param) :=
  1 - x ^ 2 + p.1.1 • x ^ 2 + p.1.2 • x ^ 3 - p.2 • (x * (1 - x ^ 2))

private theorem den_eval (x : A) (p : Param) (t : K) :
    den x p t = P p.1.1 p.1.2 p.2 (x t) := by simp [den, P, k]

private def half (x : A) (p : Param) := x * Ring.inverse (den x p)
private def func (p : Param) := avg (half X p + half (-X) p)

variable {p : Param} (h : Admissible p.1.1 p.1.2 p.2)

include h in
private theorem den_ne (x : A) (hx : ∀ t, x t ∈ Icc (-1 : ℝ) 1) :
    ∀ t, den x p t ≠ 0 := by
  intro t
  rw [den_eval]
  exact (h _ (hx t)).ne'

private theorem pos_mem (t : K) : X t ∈ Icc (-1 : ℝ) 1 :=
  ⟨(neg_nonpos.mpr zero_le_one).trans t.property.1, t.property.2⟩

private theorem neg_mem (t : K) : (-X) t ∈ Icc (-1 : ℝ) 1 :=
  ⟨neg_le_neg t.property.2, (neg_nonpos.mpr t.property.1).trans zero_le_one⟩

include h in
private theorem func_eq : func p = equation p := by
  change (∫ t in (0 : ℝ)..1, half X p (clip t) + half (-X) p (clip t)) = _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have he : X (clip t) = t := by simp [X, clip, min_eq_right ht.2, max_eq_right ht.1]
  dsimp only
  simp only [half, ContinuousMap.mul_apply, inverse_apply (den_ne h _ pos_mem),
    inverse_apply (den_ne h _ neg_mem), den_eval, ContinuousMap.neg_apply, he, j, div_eq_mul_inv]

include h in
private theorem half_smooth (x : A) (hx : ∀ t, x t ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ (half x) p := by
  have he : ContDiffAt ℝ ∞ (den x) p := by unfold den; fun_prop
  have hi : ContDiffAt ℝ ∞ Ring.inverse (den x p) :=
    contDiffAt_ringInverse (𝕜 := ℝ) (R := A) (x := unitOf _ (den_ne h x hx))
  exact contDiffAt_const.mul (hi.comp p he)

include h in
theorem smooth : ContDiffAt ℝ ∞ equation p := by
  have hc : ContDiffAt ℝ ∞ func p :=
    avg.contDiff.contDiffAt.comp p ((half_smooth h X pos_mem).add (half_smooth h (-X) neg_mem))
  apply hc.congr_of_eventuallyEq
  filter_upwards [admissible_params h] with q hq
  exact (func_eq hq).symm

end Banach

/-- A transverse scalar equation on parameter space. -/
theorem second_inv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X × ℝ → ℝ} {x : X} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x, t)) (hd : deriv (fun y => f (x, y)) t ≠ 0) :
    (fderiv ℝ f (x, t) ∘L .inr ℝ X ℝ).IsInvertible := by
  have hh : HasDerivAt (fun y : ℝ => (x, y)) (0, 1) t :=
    HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t)
  have h := hf.hasFDerivAt.comp_hasDerivAt t hh
  change HasDerivAt (fun y => f (x, y)) (fderiv ℝ f (x, t) (0, 1)) t at h
  rw [h.deriv] at hd
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
  ext
  simp

theorem smooth {p : ℝ × ℝ} (hp : |p.2| < p.1) : ContDiffAt ℝ ∞ root p := by
  have h := solves hp
  have hs : ContDiffAt ℝ ∞ equation (p, root p) := Banach.smooth h.admissible
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : deriv (fun y => equation (p, y)) (root p) ≠ 0 :=
    (F_deriv_pos (admissible_near h.admissible)).ne'
  have hi := second_inv (hs.differentiableAt hn) hd
  let f := hs.implicitFunction hn hi
  have hf : ContDiffAt ℝ ∞ f p := hs.contDiffAt_implicitFunction hn hi
  have he : f p = root p := hs.implicitFunction_apply_self hn hi
  apply hf.congr_of_eventuallyEq
  have ha : ∀ᶠ q in 𝓝 p, Admissible q.1 q.2 (f q) := by
    have had : Admissible p.1 p.2 (f p) := by rw [he]; exact h.admissible
    exact (continuousAt_id.prodMk hf.continuousAt).eventually
      (admissible_params (p := (p, f p)) had)
  have hdom : ∀ᶠ q in 𝓝 p, |q.2| < q.1 :=
    continuousAt_snd.abs.eventually_lt continuousAt_fst hp
  filter_upwards [ha, hdom, hs.eventually_apply_implicitFunction hn hi] with q hq hd' hE
  exact (solves hd').unique ⟨hq, hE.trans h.zero⟩

def ray (q : Param) (x : ℝ) : Param := ((x * q.1.1, x * q.1.2), x * q.2)

theorem ray_self (q : Param) : ray q 1 = q := by simp [ray]

theorem ray_deriv (q : Param) (x : ℝ) : HasDerivAt (ray q) q x := by
  have h := hasDerivAt_id' x
  simpa only [one_mul, Prod.mk.eta] using!
    ((h.mul_const q.1.1).prodMk (h.mul_const q.1.2)).prodMk (h.mul_const q.2)

variable {a m b : ℝ}

private theorem j_ray {x : ℝ} (hp : 0 < P a m b x) :
    HasDerivAt (fun y => j (y * a) (y * m) (y * b) x)
      (x * (1 - x ^ 2) / P a m b x ^ 2 - j a m b x) 1 := by
  have h := hasDerivAt_id' (1 : ℝ)
  have hd : HasDerivAt (fun y => P (y * a) (y * m) (y * b) x)
      (P a m b x - (1 - x ^ 2)) 1 := by
    apply (((((h.mul_const a).mul_const (x ^ 2)).const_add (1 - x ^ 2)).add
      ((h.mul_const m).mul_const (x ^ 3))).sub ((h.mul_const b).mul_const (k x))).congr_deriv
    unfold P
    ring
  apply ((hasDerivAt_const 1 x).fun_div hd (by simpa using hp.ne')).congr_deriv
  simp only [j, one_mul]
  field_simp
  ring

/-- On a closure root the derivative under common scaling of a,m,b
is twice the signed moment N. -/
theorem ray_F {z : ℝ} (c : Coordinates z) (hp : c.Positive) (hc : c.Closed) :
    HasDerivAt (equation ∘ ray ((c.w.a, c.b * c.w.r), c.b)) (2 * c.N) 1 := by
  let a := c.w.a
  let m := c.b * c.w.r
  let b := c.b
  let p := ((a, m), b)
  have h : Solves a m b := (coordinates_iff c).mpr ⟨hp, hc⟩
  have he (x : ℝ) : P a m b x = c.poly x := by
    unfold a m b P k Coordinates.poly Weights.s Weights.δ Weights.h
    ring
  let f := fun q : ℝ × ℝ => j (q.1 * a) (q.1 * m) (q.1 * b) q.2 +
    j (q.1 * a) (q.1 * m) (q.1 * b) (-q.2)
  have hh : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ x ∈ Icc 0 1, ContDiffAt ℝ 1 f (r, x) := by
    have hnear := admissible_params (p := p) h.admissible
    rw [← ray_self p] at hnear
    filter_upwards [(ray_deriv p 1).continuousAt.eventually hnear] with r hr x hx
    have h₁ : P (r * a) (r * m) (r * b) x ≠ 0 :=
      (hr _ ⟨by linarith only [hx.1], hx.2⟩).ne'
    have h₂ : P (r * a) (r * m) (r * b) (-x) ≠ 0 :=
      (hr _ ⟨by linarith only [hx.2], by linarith only [hx.1]⟩).ne'
    have hp' : ContDiff ℝ 1 (fun q : ℝ × ℝ => P (q.1 * a) (q.1 * m) (q.1 * b) q.2) :=
      by unfold P k; fun_prop
    have hn' : ContDiff ℝ 1 (fun q : ℝ × ℝ => P (q.1 * a) (q.1 * m) (q.1 * b) (-q.2)) :=
      by unfold P k; fun_prop
    exact (contDiffAt_snd.div hp'.contDiffAt h₁).add (contDiffAt_snd.neg.div hn'.contDiffAt h₂)
  have hdir (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivAt (fun t => f (t, x)) (2 * b * c.w.n x - (j a m b x + j a m b (-x))) 1 := by
    have h₁ := h.admissible x ⟨by linarith only [hx.1], hx.2⟩
    have h₂ := h.admissible (-x) ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
    apply ((j_ray h₁).add (j_ray h₂)).congr_deriv
    rw [he] at h₁ h₂
    simp only [he, Weights.n, ← (c.pair x).1]
    field_simp
    unfold Weights.h b
    linear_combination x * (1 - x ^ 2) * (c.pair x).2.2.2
  have hn : ContinuousOn c.w.n (Icc 0 1) := by
    have hi (x : ℝ) (hx : x ∈ Icc 0 1) : c.w.q x ^ 2 ≠ 0 := pow_ne_zero _ (c.admissible hp x hx).ne'
    have hs : Continuous c.w.s := by unfold Weights.s Weights.h; fun_prop
    have hr : Continuous c.w.δ := by unfold Weights.δ Weights.h; fun_prop
    have hq : Continuous c.w.q := by unfold Weights.q; fun_prop
    unfold Weights.n Weights.h
    fun_prop (disch := assumption)
  have hi := (hn.intervalIntegrable_of_Icc (μ := volume) zero_le_one).const_mul (2 * b)
  have hj := ((regular h.admissible).1.add (regular h.admissible).2).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  change IntervalIntegrable (fun x => j a m b x + j a m b (-x)) volume 0 1 at hj
  apply (parameter_deriv hh hdir).congr_deriv
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul]
  change _ - F a m b = _
  rw [h.zero, c.N_eq]
  unfold b
  ring

theorem Solves.ray_pos (h : Solves a m b) (hm : |m| < a) (hm' : 0 < m) :
    0 < fderiv ℝ equation ((a, m), b) ((a, m), b) := by
  let c := coordinates hm hm'.ne' (z := 1 / 4) (a₀ := 1) (d := 16 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨he, hp, hc⟩ := coordinates_solves hm hm'.ne' (z := 1 / 4) (a₀ := 1) (d := 16 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change c.b * c.w.r = m at he
  have hb : c.b = b := (solves hm).unique h
  have ha : c.w.a = a := rfl
  have hn : 0 < c.N := by
    unfold Coordinates.N
    rw [hb]
    exact mul_pos (div_pos (h.pos hm hm') c.w.b_pos)
      (c.w.integral_inequalities (c.admissible hp) ((c.closed_iff hp).mp hc)).1
  have hd := ray_F c hp hc
  rw [ha, he, hb] at hd
  let q := ((a, m), b)
  have hr : HasFDerivAt equation (fderiv ℝ equation q) (ray q 1) := by
    rw [ray_self]
    exact ((Banach.smooth (p := q) h.admissible).differentiableAt (by simp)).hasFDerivAt
  rw [(hr.comp_hasDerivAt 1 (ray_deriv q 1)).unique hd]
  positivity

/-- Closure parameter b at fixed σ. -/
def branch (σ a : ℝ) := solution a (σ * a)
def ratio (σ a : ℝ) := branch σ a / a

private theorem domain {σ a : ℝ} (hσ : |σ| < 1) (ha : 0 < a) : |σ * a| < a := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_lt_of_lt_one_left ha hσ

theorem branch_smooth {σ a : ℝ} (hσ : |σ| < 1) (ha : 0 < a) : ContDiffAt ℝ ∞ (branch σ) a :=
  (smooth (p := (a, σ * a)) (domain hσ ha)).comp a
    (contDiffAt_id.prodMk (contDiffAt_const.mul contDiffAt_id))

theorem ratio_smooth {σ a : ℝ} (hσ : |σ| < 1) (ha : 0 < a) : ContDiffAt ℝ ∞ (ratio σ) a :=
  (branch_smooth hσ ha).div contDiffAt_id ha.ne'

/-- Strict decrease of b/a on the ordinary branch of
Proposition 4.5. The sign follows from N and the b-derivative. -/
theorem ratio_neg {σ a : ℝ} (hσ : |σ| < 1) (hs : 0 < σ) (ha : 0 < a) :
    deriv (ratio σ) a < 0 := by
  let b := branch σ
  let p := ((a, σ * a), b a)
  let L := fderiv ℝ equation p
  have h : Solves a (σ * a) (b a) := solves (domain hσ ha)
  have hF : HasFDerivAt equation L p :=
    ((Banach.smooth (p := p) h.admissible).differentiableAt (by simp)).hasFDerivAt
  have hb : HasDerivAt b (deriv b a) a := ((branch_smooth hσ ha).differentiableAt (by simp)).hasDerivAt
  have hrad : 0 < L p := h.ray_pos (domain hσ ha) (mul_pos hs ha)
  have hv : 0 < L (0, 1) := by
    have hd := hF.comp_hasDerivAt (b a) ((hasDerivAt_const (b a) (a, σ * a)).prodMk
      (hasDerivAt_id' (b a)))
    change HasDerivAt (F a (σ * a)) (L (0, 1)) (b a) at hd
    rw [← hd.deriv]
    exact F_deriv_pos (admissible_near h.admissible)
  have he : L ((1, σ), deriv b a) = 0 := by
    have hd := hF.comp_hasDerivAt a
      (((hasDerivAt_id' a).prodMk ((hasDerivAt_id' a).const_mul σ)).prodMk hb)
    have heq : (fun t => F t (σ * t) (b t)) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [eventually_gt_nhds ha] with t ht
      exact (solves (domain hσ ht)).zero
    simpa only [mul_one] using hd.unique ((hasDerivAt_const a 0).congr_of_eventuallyEq heq)
  have hp : p = a • ((1, σ), deriv b a) + (b a - a * deriv b a) • ((0, 1) : Param) := by
    ext <;> simp [p, mul_comm]
  rw [hp, map_add, map_smul, map_smul, he, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hrad
  have hr := pos_of_mul_pos_left hrad hv.le
  have hd := hb.fun_div (hasDerivAt_id' a) ha.ne'
  change deriv (fun x => b x / x) a < 0
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (by linarith only [hr]) (pow_pos ha 2)

theorem ratio_anti {σ : ℝ} (hσ : |σ| < 1) (hs : 0 < σ) : StrictAntiOn (ratio σ) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ hx => (ratio_smooth hσ hx).continuousAt.continuousWithinAt)
  exact fun _ hx => ratio_neg hσ hs (interior_subset hx)

theorem ratio_mirror {σ a : ℝ} (hσ : |σ| < 1) (ha : 0 < a) : ratio (-σ) a = -ratio σ a := by
  unfold ratio branch
  rw [neg_mul, (solves (by rw [abs_neg]; exact domain hσ ha)).unique (solves (domain hσ ha)).mirror, neg_div]

theorem ratio_injective {σ : ℝ} (hσ : |σ| < 1) (hs : σ ≠ 0) : InjOn (ratio σ) (Ioi 0) := by
  rcases lt_or_gt_of_ne hs with hn | hp
  · intro x hx y hy he
    apply (ratio_anti (by rwa [abs_neg]) (neg_pos.mpr hn)).injOn hx hy
    rw [ratio_mirror hσ hx, ratio_mirror hσ hy, he]
  · exact (ratio_anti hσ hp).injOn

end FourCycles.Cubic.Closure.Root
