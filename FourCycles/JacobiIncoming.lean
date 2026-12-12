module

public import FourCycles.JacobiRoot
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Exterior incoming speed (Lemma 14.2)

The bound uses the last zero of `W - 3n/5` before the ordinary turn.
On the interval of slope at least `6/25` we compare a normalized
differential expression with two explicit primitives. This avoids a
singular integral at the section.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

/-- The scale `T` bounds the height on the part of the return with
slope at least `6/25`. The concave transform of the deficit only
has to extend continuously enough to satisfy the chord inequality. -/
structure Incoming where
  W : ℝ → ℝ
  n : ℝ → ℝ
  H : ℝ
  μ : ℝ
  Φ : ℝ → ℝ
  height : 0 < H
  positive : ∀ x ∈ Ioc 0 H, 0 < W x
  cont : ContinuousOn W (Ioc 0 H)
  diff : ∀ x ∈ Ioo 0 H, DifferentiableAt ℝ W x
  slope : MonotoneOn (deriv W) (Ioo 0 H)
  upper : ∀ x ∈ Ioo 0 H, deriv W x < μ
  below : μ < 1/4
  formula : ∀ x ∈ Ioo 0 H, Φ x = (μ - deriv W x)^(-(2/3 : ℝ))
  start : 0 ≤ Φ 0
  chord : ConcaveOn ℝ (Icc 0 H) Φ
  nCont : ContinuousOn n (Ioc 0 H)
  nPos : ∀ x ∈ Ioo 0 H, 0 < n x
  turn : n H = 0
  speed : ∀ x ∈ Ioo 0 H, HasDerivAt n (1-W x/n x) x
  scale : (∃ x ∈ Ioo 0 H, 6/25 ≤ deriv W x) → ∃ T : ℝ, 0 < T ∧ H ≤ 8*T ∧
    ∀ x ∈ Ioo 0 H, deriv W x - 6/25 ≤ min 1 (x/T) / 375

namespace Incoming

variable (a : Incoming)

def ε (x : ℝ) := deriv a.W x - 6/25

def D (x : ℝ) := a.W x - 3*a.n x/5

def E (x : ℝ) := a.W x - 2*a.n x/5

def gap (x : ℝ) := Real.sqrt (a.W a.H) * a.D x / (a.E x * Real.sqrt (a.E x))

/-- At any height of sufficiently large slope, the chord to zero
gives a lower bound for the force. -/
theorem force_lower {x : ℝ} (hx : x ∈ Ioo 0 a.H) (hs : 0 ≤ a.ε x) :
    9*x/50 < a.W x := by
  let V := fun u => a.W (x*u) / x
  let ψ := fun u => a.Φ (x*u)
  have hm : ∀ u ∈ Ioc (0:ℝ) 1, x*u ∈ Ioo 0 a.H :=
    fun u hu => ⟨mul_pos hx.1 hu.1, (mul_le_of_le_one_right hx.1.le hu.2).trans_lt hx.2⟩
  have hm' : ∀ u ∈ Icc (0:ℝ) 1, x*u ∈ Icc 0 a.H :=
    fun u hu => ⟨mul_nonneg hx.1.le hu.1, (mul_le_of_le_one_right hx.1.le hu.2).trans hx.2.le⟩
  have hd : ∀ u ∈ Ioc (0:ℝ) 1, HasDerivAt V (deriv a.W (x*u)) u := by
    intro u hu
    convert! (((a.diff _ (hm u hu)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul x)).div_const x) using 1
    simp only [mul_one, mul_div_cancel_right₀ _ hx.1.ne']
  have hc : ConcaveOn ℝ (Icc 0 1) ψ := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv j k hj hk he
    have h := a.chord.2 (hm' _ hu) (hm' _ hv) hj hk he
    unfold ψ
    simp only [smul_eq_mul] at h ⊢
    rwa [show x*(j*u+k*v) = j*(x*u)+k*(x*v) by ring]
  have h := chord_force_lower (μ := a.μ) (fun u hu => (hd u hu).differentiableAt)
    (fun u hu => by rw [(hd u hu).deriv]; exact a.upper _ (hm u hu))
    (fun u hu => by rw [(hd u hu).deriv]; exact a.formula _ (hm u hu))
    (show 0 ≤ ψ 0 by simpa [ψ] using a.start) hc
    (div_pos (a.positive _ (Ioo_subset_Ioc_self (hm (1/9) (by norm_num)))) hx.1)
  rw [(hd _ (by norm_num)).deriv] at h
  simp only [V, mul_one] at h
  unfold ε at hs
  have hl : 9/50 < a.W x / x := by linarith only [h, hs, a.below]
  linarith only [(lt_div_iff₀ hx.1).mp hl]

theorem force_upper {x : ℝ} (hx : x ∈ Ioo 0 a.H) (hs : 0 ≤ a.ε x) :
    a.W a.H * x ≤ 25/18 * a.W x * a.H := by
  have hsub : Icc x a.H ⊆ Ioc 0 a.H := fun _ hu => ⟨hx.1.trans_le hu.1, hu.2⟩
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope a.W hx.2 (a.cont.mono hsub)
    (fun u hu => (a.diff _ ⟨hx.1.trans hu.1, hu.2⟩).differentiableWithinAt)
  have hu := (a.upper _ ⟨hx.1.trans hz.1, hz.2⟩).trans a.below
  rw [he, div_lt_iff₀ (sub_pos.mpr hx.2)] at hu
  have hl := a.force_lower hx hs
  nlinarith only [mul_le_mul_of_nonneg_right hl.le (sub_nonneg.mpr hx.2.le),
    mul_le_mul_of_nonneg_right hu.le hx.1.le, mul_nonneg (a.positive _ (Ioo_subset_Ioc_self hx)).le hx.1.le]

theorem E_bound {x : ℝ} (h : 0 ≤ a.D x) : a.W x/3 ≤ a.E x := by
  unfold D at h
  unfold E
  linarith

theorem E_pos {x : ℝ} (hx : x ∈ Ioc 0 a.H) (h : 0 ≤ a.D x) : 0 < a.E x :=
  (div_pos (a.positive _ hx) (by norm_num)).trans_le (a.E_bound h)

theorem D_cont : ContinuousOn a.D (Ioc 0 a.H) :=
  a.cont.sub ((continuousOn_const.mul a.nCont).div_const 5)

theorem E_cont : ContinuousOn a.E (Ioc 0 a.H) :=
  a.cont.sub ((continuousOn_const.mul a.nCont).div_const 5)

theorem gap_cont {x : ℝ} (hx : 0 < x) (h : ∀ u ∈ Icc x a.H, 0 ≤ a.D u) :
    ContinuousOn a.gap (Icc x a.H) := by
  have hsub : Icc x a.H ⊆ Ioc 0 a.H := fun u hu => ⟨hx.trans_le hu.1, hu.2⟩
  have he := a.E_cont.mono hsub
  exact (continuousOn_const.mul (a.D_cont.mono hsub)).div (he.mul he.sqrt)
    (fun _ hu => (mul_pos (a.E_pos (hsub hu) (h _ hu)) (Real.sqrt_pos.mpr (a.E_pos (hsub hu) (h _ hu)))).ne')

theorem D_deriv {x : ℝ} (hx : x ∈ Ioo 0 a.H) :
    HasDerivAt a.D (deriv a.W x - 3*(1-a.W x/a.n x)/5) x :=
  (a.diff _ hx).hasDerivAt.sub (((a.speed _ hx).const_mul 3).div_const 5)

theorem E_deriv {x : ℝ} (hx : x ∈ Ioo 0 a.H) :
    HasDerivAt a.E (deriv a.W x - 2*(1-a.W x/a.n x)/5) x :=
  (a.diff _ hx).hasDerivAt.sub (((a.speed _ hx).const_mul 2).div_const 5)

/-- The factor `sqrt(W(H))` normalizes the value at the turn to one. -/
theorem gap_deriv {x : ℝ} (hx : x ∈ Ioo 0 a.H) (h : 0 ≤ a.D x) :
    HasDerivAt a.gap (Real.sqrt (a.W a.H) / (a.E x * Real.sqrt (a.E x)) * a.ε x *
      (1-3*a.D x/(2*a.E x))) x := by
  have he := a.E_pos (Ioo_subset_Ioc_self hx) h
  have hn := a.nPos _ hx
  have hs := Real.sqrt_pos.mpr he
  have he' := a.E_deriv hx
  convert! ((a.D_deriv hx).const_mul (Real.sqrt (a.W a.H))).div
    (he'.mul (he'.sqrt he.ne')) (mul_pos he hs).ne' using 1
  simp only [Pi.mul_apply]
  field_simp
  rw [Real.sq_sqrt he.le]
  unfold ε D E
  ring

theorem end_gap : a.gap a.H = 1 := by
  have h := a.positive _ ⟨a.height, le_rfl⟩
  simp only [gap, D, E, a.turn, mul_zero, zero_div, sub_zero]
  field_simp

end Incoming


namespace Incoming

variable (a : Incoming)

def radical (T x : ℝ) := Real.sqrt (x/T)

def small (T x : ℝ) := 8/15 * radical T x

def large (T x : ℝ) := 8/15 * (2-1/radical T x)

theorem radical_pos {x T : ℝ} (hx : 0 < x) (ht : 0 < T) : 0 < radical T x :=
  Real.sqrt_pos.mpr (div_pos hx ht)

theorem radical_sq {x T : ℝ} (hx : 0 < x) (ht : 0 < T) : radical T x ^2 * T = x := by
  rw [radical, Real.sq_sqrt (div_pos hx ht).le, div_mul_cancel₀ _ ht.ne']

theorem small_deriv {x T : ℝ} (hx : 0 < x) (ht : 0 < T) :
    HasDerivAt (small T) (4/(15*T*radical T x)) x := by
  have hr := ((hasDerivAt_id x).div_const T).sqrt (div_pos hx ht).ne'
  convert! hr.const_mul (8/15) using 1
  simp only [id_eq, radical]
  field_simp
  ring

theorem large_deriv {x T : ℝ} (hx : 0 < x) (ht : 0 < T) :
    HasDerivAt (large T) (4/(15*x*radical T x)) x := by
  have hr := ((hasDerivAt_id x).div_const T).sqrt (div_pos hx ht).ne'
  have hp := radical_pos hx ht
  convert! (((hasDerivAt_const x 1).div hr hp.ne').const_sub 2).const_mul (8/15) using 1
  simp only [id_eq]
  rw [← radical]
  field_simp
  nlinarith only [radical_sq hx ht]

theorem scale_bound {x T : ℝ} (hx : x ∈ Ioo 0 a.H) (ht : 0 < T) (hH : a.H ≤ 8*T)
    (h : 0 ≤ a.D x) (he : 0 ≤ a.ε x) :
    Real.sqrt (a.W a.H) / (a.E x * Real.sqrt (a.E x)) ≤ 100 / (x * radical T x) := by
  have hw := a.positive _ (Ioo_subset_Ioc_self hx)
  have hW := a.positive _ ⟨a.height, le_rfl⟩
  have hE := a.E_pos (Ioo_subset_Ioc_self hx) h
  have h₁ : x ≤ 50/3 * a.E x := by linarith only [a.force_lower hx he, a.E_bound h]
  have h₂ : a.W a.H * x ≤ 36 * a.E x * T := by
    nlinarith only [a.force_upper hx he, mul_le_mul_of_nonneg_left hH hw.le,
      mul_le_mul_of_nonneg_right (a.E_bound h) ht.le, mul_nonneg hE.le ht.le]
  have hr := radical_pos hx.1 ht
  have h₃ : Real.sqrt (a.W a.H) * radical T x ≤ 6 * Real.sqrt (a.E x) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hW.le, Real.sq_sqrt hE.le]
    apply le_of_mul_le_mul_right _ ht
    rw [mul_assoc, radical_sq hx.1 ht]
    norm_num
    exact h₂
  rw [div_le_div_iff₀ (by positivity) (mul_pos hx.1 hr)]
  nlinarith only [mul_le_mul h₁ h₃ (mul_nonneg (Real.sqrt_nonneg _) hr.le) (by positivity)]

/-- Both derivative bounds hold throughout the high-slope region.
Splitting at `T` uses the more efficient primitive on each side. -/
theorem bounds {x T : ℝ} (hx : x ∈ Ioo 0 a.H) (ht : 0 < T) (hH : a.H ≤ 8*T)
    (h : 0 ≤ a.D x) (he : 0 ≤ a.ε x) (hε : a.ε x ≤ min 1 (x/T) / 375) :
    deriv a.gap x ≤ 4 / (15*T*radical T x) ∧ deriv a.gap x ≤ 4 / (15*x*radical T x) := by
  have hp := a.E_pos (Ioo_subset_Ioc_self hx) h
  have hx₀ := hx.1
  have hr := radical_pos hx₀ ht
  have hu := a.scale_bound hx ht hH h he
  have hj : deriv a.gap x ≤ 100 / (x * radical T x) * a.ε x := by
    rw [(a.gap_deriv hx h).deriv]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (mul_le_mul_of_nonneg_right hu he)
    exact sub_le_self _ (by positivity)
  have hk : ∀ c : ℝ, min 1 (x/T) ≤ c → deriv a.gap x ≤ 100/(x*radical T x)*(c/375) := by
    intro c hc
    exact hj.trans (mul_le_mul_of_nonneg_left
      (hε.trans (div_le_div_of_nonneg_right hc (by norm_num))) (by positivity))
  constructor
  · convert! hk (x/T) (min_le_right _ _) using 1
    field_simp
    ring
  · convert! hk 1 (min_le_left _ _) using 1
    field_simp
    ring

end Incoming


namespace Incoming

variable (a : Incoming)

private theorem by_primitive {f g : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hc : ContinuousOn f (Icc x y)) (hd : ∀ z ∈ Ioo x y, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ Icc x y, DifferentiableAt ℝ g z)
    (hle : ∀ z ∈ Ioo x y, deriv f z ≤ deriv g z) :
    f y - f x ≤ g y - g x := by
  have hcont : ContinuousOn g (Icc x y) := fun z hz => (hg _ hz).continuousAt.continuousWithinAt
  have hm : MonotoneOn (g-f) (Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.sub hc)
    · rw [interior_Icc]
      exact fun z hz => ((hg z (Ioo_subset_Icc_self hz)).sub (hd z hz)).differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      change 0 ≤ deriv (g-f) z
      rw [((hg z (Ioo_subset_Icc_self hz)).hasDerivAt.sub (hd z hz).hasDerivAt).deriv]
      exact sub_nonneg.mpr (hle z hz)
  have hh := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  change g x - f x ≤ g y - f y at hh
  linarith

/-- Starting at a putative last zero in the high-slope region, even
the maximum possible gain in the gap is less than one. -/
theorem gain {z : ℝ} (hz : z ∈ Ioo 0 a.H) (he : 0 ≤ a.ε z)
    (hp : ∀ x ∈ Icc z a.H, 0 ≤ a.D x) : a.gap a.H - a.gap z < 1 := by
  obtain ⟨T, ht, hH, hε⟩ := a.scale ⟨z, hz, sub_nonneg.mp he⟩
  have hs : ∀ x ∈ Ioo z a.H, 0 ≤ a.ε x := fun x hx =>
    sub_nonneg.mpr ((sub_nonneg.mp he).trans (a.slope hz ⟨hz.1.trans hx.1, hx.2⟩ hx.1.le))
  have hc := a.gap_cont hz.1 hp
  have hbounds : ∀ x ∈ Ioo z a.H, deriv a.gap x ≤ deriv (small T) x ∧
      deriv a.gap x ≤ deriv (large T) x := by
    intro x hx
    have hx' : x ∈ Ioo 0 a.H := ⟨hz.1.trans hx.1, hx.2⟩
    rw [(small_deriv hx'.1 ht).deriv, (large_deriv hx'.1 ht).deriv]
    exact a.bounds hx' ht hH (hp _ (Ioo_subset_Icc_self hx)) (hs _ hx) (hε _ hx')
  have hgain : ∀ x y, z ≤ x → x ≤ y → y ≤ a.H →
      a.gap y - a.gap x ≤ small T y - small T x ∧
      a.gap y - a.gap x ≤ large T y - large T x := by
    intro x y hzx hxy hy
    have hm := Icc_subset_Icc hzx hy
    have hi := Ioo_subset_Ioo hzx hy
    have hd : ∀ u ∈ Ioo x y, DifferentiableAt ℝ a.gap u := by
      intro u hu
      exact (a.gap_deriv ⟨hz.1.trans (hi hu).1, (hi hu).2⟩
        (hp _ (Ioo_subset_Icc_self (hi hu)))).differentiableAt
    constructor
    · exact by_primitive hxy (hc.mono hm) hd
        (fun u hu => (small_deriv (hz.1.trans_le (hm hu).1) ht).differentiableAt)
        (fun u hu => (hbounds u (hi hu)).1)
    · exact by_primitive hxy (hc.mono hm) hd
        (fun u hu => (large_deriv (hz.1.trans_le (hm hu).1) ht).differentiableAt)
        (fun u hu => (hbounds u (hi hu)).2)
  have hsmall : 0 ≤ small T z := mul_nonneg (by norm_num) (radical_pos hz.1 ht).le
  rcases le_total a.H T with hh | hh
  · have h := (hgain z a.H le_rfl hz.2.le le_rfl).1
    have hle : radical T a.H ≤ 1 := by
      simpa only [Real.sqrt_one, radical] using Real.sqrt_le_sqrt ((div_le_one ht).mpr hh)
    have hv : small T a.H < 1 := by unfold small; linarith only [hle]
    linarith only [h, hsmall, hv]
  have hlarge : large T a.H < 1 := by
    have hl : a.H/T ≤ 8 := (div_le_iff₀ ht).mpr hH
    have hrad := radical_pos a.height ht
    have hu : radical T a.H ≤ 3 := by
      unfold radical
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hl]⟩
    have hr : 1/3 ≤ 1/radical T a.H := one_div_le_one_div_of_le hrad hu
    unfold large
    linarith only [hr]
  rcases le_total T z with hg | hg
  · have h := (hgain z a.H le_rfl hz.2.le le_rfl).2
    have hu : 1 ≤ radical T z := by
      simpa only [radical, Real.sqrt_one] using Real.sqrt_le_sqrt ((one_le_div ht).mpr hg)
    have hv : 0 ≤ large T z := by
      have := one_div_le_one_div_of_le zero_lt_one hu
      unfold large
      linarith
    linarith only [h, hlarge, hv]
  have heq : small T T = large T T := by simp [small, large, radical, ht.ne']; ring
  have h₁ := (hgain z T le_rfl hg hh).1
  have h₂ := (hgain T a.H hg hh le_rfl).2
  linarith only [heq, h₁, h₂, hlarge, hsmall]

end Incoming

variable {tE tiEE teEE : ℝ}

namespace Incoming

variable (a : Incoming)

private theorem last_zero {x : ℝ} (hx : x ∈ Ioo 0 a.H) (hneg : a.D x ≤ 0) :
    ∃ z ∈ Ioo 0 a.H, a.D z = 0 ∧ ∀ y ∈ Icc z a.H, 0 ≤ a.D y := by
  have hc : ContinuousOn a.D (Icc x a.H) := a.D_cont.mono (fun _ hu => ⟨hx.1.trans_le hu.1, hu.2⟩)
  have hp : 0 < a.D a.H := by simpa [D, a.turn] using a.positive _ ⟨a.height, le_rfl⟩
  let S := Icc x a.H ∩ a.D ⁻¹' Iic 0
  have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨z, hz, hmax⟩ := hs.exists_isGreatest (show S.Nonempty from ⟨x, ⟨le_rfl, hx.2.le⟩, hneg⟩)
  have hlt : z < a.H := hz.1.2.lt_of_ne (by rintro rfl; exact hp.not_ge hz.2)
  have he : a.D z = 0 := by
    obtain ⟨u, hu, hv⟩ := intermediate_value_Icc hlt.le
      (hc.mono (Icc_subset_Icc_left hz.1.1)) ⟨hz.2, hp.le⟩
    have hm : u ≤ z := hmax ⟨⟨hz.1.1.trans hu.1, hu.2⟩, hv.le⟩
    rwa [le_antisymm hm hu.1] at hv
  refine ⟨z, ⟨hx.1.trans_le hz.1.1, hlt⟩, he, ?_⟩
  intro y hy
  by_contra! hh
  have h₁ : y ≤ z := hmax ⟨⟨hz.1.1.trans hy.1, hy.2⟩, hh.le⟩
  rw [le_antisymm h₁ hy.1, he] at hh
  exact lt_irrefl _ hh

/-- The exterior incoming speed is strictly below `5W/3`. -/
theorem bound {x : ℝ} (hx : x ∈ Ioc 0 a.H) : a.n x < 5*a.W x/3 := by
  rcases eq_or_lt_of_le hx.2 with rfl | ht
  · rw [a.turn]
    linarith only [a.positive _ hx]
  by_contra! hn
  have hn' : a.D x ≤ 0 := by unfold D; linarith only [hn]
  obtain ⟨z, hz, he, hp⟩ := a.last_zero ⟨hx.1, ht⟩ hn'
  rcases le_or_gt 0 (a.ε z) with h | h
  · have hv := a.gain hz h hp
    have h₀ : a.gap z = 0 := by simp [gap, he]
    rw [a.end_gap, h₀, sub_zero] at hv
    exact lt_irrefl _ hv
  have hh : a.W z / a.n z = 3/5 := by
    unfold D at he
    rw [div_eq_iff (a.nPos _ hz).ne']
    linarith only [he]
  have hd : 0 < deriv (-a.D) z := by
    rw [(a.D_deriv hz).neg.deriv, hh]
    unfold ε at h
    linarith
  obtain ⟨u, hu, hv⟩ := ((grows hd).and (Ioo_mem_nhdsGT hz.2)).exists
  change -a.D z < -a.D u at hu
  linarith only [hu, he, hp _ (Ioo_subset_Icc_self hv)]

/-- In particular the weighted kinetic energy increases on the
returning leg, as required by Lemma 15.5. -/
theorem kinetic {i : SingularFlight tE tiEE} {Y : ℝ → ℝ}
    (hm : ∀ s ∈ Ioo i.C.τ i.C.t, Y s ∈ Ioc 0 a.H)
    (hv : ∀ s ∈ Ioo i.C.τ i.C.t, -i.vel s = a.n (Y s))
    (hd : ∀ s ∈ Ioo i.C.τ i.C.t, HasDerivAt i.vel (-i.vel s - a.W (Y s)) s) :
    StrictMonoOn i.kinetic (Icc i.C.τ i.C.t) := by
  apply i.return_rise hd
  intro s hs
  rw [hv _ hs]
  linarith only [a.bound (hm _ hs), a.positive _ (hm _ hs)]

theorem root_speed {e : SingularFlight tE teEE} {σ x : ℝ} (b : RootData e σ x)
    (hy : b.y ∈ Ioc 0 a.H) (hW : b.W = a.W b.y) (hr : b.v < 0 → -b.v = a.n b.y) :
    -5*b.W/3 < b.v := by
  rw [hW]
  rcases le_or_gt 0 b.v with h | h
  · linarith only [a.positive _ hy, h]
  · linarith only [hr h, a.bound hy]

end Incoming


/-- Normalized position is `z = w / w₀`. This structure uses the
logarithm `L` of the normalized density in the exterior projection. -/
structure ProjectedDensity (W : ℝ → ℝ) (H : ℝ) where
  D : ℝ
  σ : ℝ
  j : ℝ
  w : ℝ
  b : ℝ
  T : ℝ
  Y : ℝ → ℝ
  L : ℝ → ℝ
  domain : ProjectedDomain D σ j w
  pos : 0 < T
  cut : b ∈ Ioc (0:ℝ) 1
  cont : ContinuousOn Y (Icc 0 b)
  start : Y 0 = 0
  turn : Y b = H
  height : ∀ z ∈ Ioo 0 b, HasDerivAt Y (2*T*z*Real.exp (L z)) z
  order : ∀ z ∈ Ioo 0 b, deriv W (Y z) ≤ refSlope D σ j (w*z)
  zero : L 0 = 0
  high : L 1 ≤ 8/3
  lower : ∀ z ∈ Ioo 0 b, 0 ≤ L z
  convex : ConvexOn ℝ (Icc 0 1) L

namespace ProjectedDensity

variable {W : ℝ → ℝ} {H : ℝ} (p : ProjectedDensity W H)

theorem upper {z : ℝ} (hz : z ∈ Ioo 0 p.b) : p.L z ≤ 8*z/3 := by
  have h := p.convex.2 (show (1:ℝ) ∈ Icc 0 1 by norm_num) (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    hz.1.le (sub_nonneg.mpr (hz.2.le.trans p.cut.2)) (show z+(1-z)=1 by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, p.zero] at h
  linarith only [h, mul_le_mul_of_nonneg_left p.high hz.1.le]

/-- Cubing reduces the exponential estimate to the standard bound for Euler's number. -/
private theorem exp_eight : Real.exp (8/3) < 15 := by
  by_contra! h
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15) h 3
  have hi := pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 11/4 by linarith only [Real.exp_one_lt_d9]) 8
  rw [← Real.exp_nat_mul] at lo hi
  norm_num at lo hi
  linarith only [lo, hi]

theorem upper_height : H ≤ 8*p.T := by
  let g := fun z : ℝ => 3/4*p.T*((z-3/8)*Real.exp (8*z/3)+3/8)
  have hd : ∀ z, HasDerivAt g (2*p.T*z*Real.exp (8*z/3)) z := by
    intro z
    have hh := (((hasDerivAt_id z).const_mul 8).div_const 3).exp
    convert! ((((hasDerivAt_id z).sub_const (3/8)).mul hh).add_const (3/8)).const_mul (3/4*p.T) using 1
    simp only [id_eq]
    ring
  have h := Incoming.by_primitive (g := g) p.cut.1.le p.cont
    (fun z hz => (p.height _ hz).differentiableAt) (fun z _ => (hd z).differentiableAt) (by
      intro z hz
      rw [(p.height _ hz).deriv, (hd _).deriv]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (p.upper hz))
        (mul_nonneg (mul_nonneg (by norm_num) p.pos.le) hz.1.le))
  have hm : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]
    intro z hz
    rw [(hd _).deriv]
    have hp := p.pos
    have hz' := hz.1
    positivity
  have hv := hm (Ioc_subset_Icc_self p.cut) (show (1:ℝ) ∈ Icc 0 1 by norm_num) p.cut.2
  have he : g 0 = 0 := by norm_num [g]
  have hu : g 1 ≤ 8*p.T := by
    unfold g
    rw [mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left exp_eight.le p.pos.le, p.pos]
  rw [p.turn, p.start, he] at h
  linarith only [h, hv, hu]

theorem lower_height {z : ℝ} (hz : z ∈ Ioo 0 p.b) : p.T*z^2 ≤ p.Y z := by
  let g := fun x : ℝ => p.T*x^2
  have hd : ∀ x, HasDerivAt g (2*p.T*x) x := by
    intro x
    convert! ((hasDerivAt_id x).pow 2).const_mul p.T using 1
    simp only [id_eq]; ring
  have hm : MonotoneOn (p.Y-g) (Icc 0 p.b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (p.cont.sub (fun x _ => (hd x).continuousAt.continuousWithinAt))
    · rw [interior_Icc]
      exact fun x hx => ((p.height _ hx).sub (hd x)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      change 0 ≤ deriv (p.Y-g) x
      rw [((p.height _ hx).sub (hd x)).deriv]
      apply sub_nonneg.mpr
      exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) p.pos.le) hx.1.le)
        (Real.one_le_exp_iff.mpr (p.lower _ hx))
  have h := hm ⟨le_rfl, p.cut.1.le⟩ (Ioo_subset_Icc_self hz) hz.1.le
  simpa [g, p.start, sub_nonneg] using h

end ProjectedDensity


namespace ProjectedDensity

variable {W : ℝ → ℝ} {H : ℝ} (p : ProjectedDensity W H)

theorem estimate {z : ℝ} (hz : z ∈ Ioo 0 p.b) :
    deriv W (p.Y z) - 6/25 ≤ z^2 / 375 := by
  have hz' := hz.2.le.trans p.cut.2
  have hw := p.domain.wPos
  have hw' := mul_le_of_le_one_right hw.le hz'
  have hdm : ProjectedDomain p.D p.σ p.j (p.w*z) := by
    refine ⟨?_, p.domain.jPos, p.domain.jBound, mul_pos hw hz.1, hw'.trans_lt p.domain.wBound⟩
    rcases p.domain.side with ⟨hs, hD, hb⟩ | ⟨hs, hD, hb⟩
    · exact Or.inl ⟨hs, hD, hw'.trans hb⟩
    · exact Or.inr ⟨hs, hD, hw'.trans hb⟩
  let k := gamma (2*p.D+5*p.σ)-6/25
  have ht : 0 ≤ 3-2*(p.w*z) := by linarith only [hdm.wBound]
  have hu : 3-2*(p.w*z) ≤ 3 := by linarith only [hdm.wPos]
  have hh : deriv W (p.Y z)-6/25 ≤ k*(p.w*z)^2*(3-2*(p.w*z)) :=
    (sub_le_sub_right (p.order _ hz) _).trans (refSlope_cap hdm)
  have hc : k*p.w^2 ≤ 1/1125 := by
    rcases le_total k 0 with h | h
    · linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg p.w)]
    obtain ⟨u, hwu, _, _, h₁⟩ := p.domain.width
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hwu 2) h).trans h₁
  nlinarith only [hh, mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg z) ht),
      mul_le_mul_of_nonneg_left hu (sq_nonneg z)]

/-- The slope deficit bound for `Incoming.scale` follows at every
strictly positive height, by surjectivity of the height coordinate. -/
theorem scale : 0 < p.T ∧ H ≤ 8*p.T ∧
    ∀ x ∈ Ioo 0 H, deriv W x - 6/25 ≤ min 1 (x/p.T) / 375 := by
  refine ⟨p.pos, p.upper_height, ?_⟩
  intro x hx
  have hx' : x ∈ Icc (p.Y 0) (p.Y p.b) := by rw [p.start, p.turn]; exact Ioo_subset_Icc_self hx
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc p.cut.1.le p.cont hx'
  have hz' : z ∈ Ioo 0 p.b := by
    refine ⟨hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_⟩
    · rintro rfl; rw [p.start] at he; exact hx.1.ne he
    · intro h; rw [h, p.turn] at he; exact hx.2.ne' he
  have lo := p.lower_height hz'
  have h := p.estimate hz'
  rw [he] at h lo
  refine h.trans (div_le_div_of_nonneg_right (le_min ?_ ?_) (by norm_num))
  · exact pow_le_one₀ hz.1 (hz.2.trans p.cut.2)
  · rw [le_div_iff₀ p.pos, mul_comm]; exact lo

end ProjectedDensity


/-! ## Density in the two projections (Lemma 14.2) -/

/-- Both logarithmic density formulas have the same sign pattern. -/
structure LogDensity where
  A : ℝ
  s : ℝ
  t : ℝ
  exponent : 0 ≤ A
  nonneg : 0 ≤ s
  order : s ≤ t
  cap : t < 1

namespace LogDensity

variable (p : LogDensity)

def L (z : ℝ) := p.A * Real.log (1-p.s*z) - (p.A+4) * Real.log (1-p.t*z)

def quotient (q z : ℝ) := q/(1-q*z)

def slope (z : ℝ) := (p.A+4)*quotient p.t z - p.A*quotient p.s z

theorem zero : p.L 0 = 0 := by simp [L]

theorem domain {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 < 1-p.t*z ∧ 1-p.t*z ≤ 1-p.s*z := by
  constructor
  · exact sub_pos.mpr ((mul_le_of_le_one_right (p.nonneg.trans p.order) hz.2).trans_lt p.cap)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_right p.order hz.1) _

theorem ordered {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    0 ≤ quotient p.s z ∧ quotient p.s z ≤ quotient p.t z := by
  obtain ⟨ht, hs⟩ := p.domain hz
  refine ⟨div_nonneg p.nonneg (ht.le.trans hs), ?_⟩
  rw [quotient, quotient, div_le_div_iff₀ (ht.trans_le hs) ht]
  nlinarith only [p.order]

private theorem weighted {u v : ℝ} (h : 0 ≤ u) (hle : u ≤ v) :
    0 ≤ (p.A+4)*v - p.A*u :=
  sub_nonneg.mpr (mul_le_mul (by linarith) hle h (by linarith only [p.exponent]))

theorem first {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : HasDerivAt p.L (p.slope z) z := by
  obtain ⟨ht, hs⟩ := p.domain hz
  have h : ∀ u : ℝ, 0 < 1-u*z → HasDerivAt (fun v => Real.log (1-u*v)) (-quotient u z) z := by
    intro u hu
    convert! (((hasDerivAt_id z).const_mul u).const_sub 1).log hu.ne' using 1
    simp [id_eq, quotient, neg_div]
  convert! ((h _ (ht.trans_le hs)).const_mul p.A).sub ((h _ ht).const_mul (p.A+4)) using 1
  unfold slope
  ring

theorem second {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt p.slope ((p.A+4)*quotient p.t z ^2 - p.A*quotient p.s z ^2) z := by
  obtain ⟨ht, hs⟩ := p.domain hz
  have h : ∀ u : ℝ, 0 < 1-u*z → HasDerivAt (quotient u) (quotient u z ^2) z := by
    intro u hu
    convert! (hasDerivAt_const z u).div (((hasDerivAt_id z).const_mul u).const_sub 1) hu.ne' using 1
    simp only [quotient, id_eq, div_pow]
    ring
  exact ((h _ ht).const_mul (p.A+4)).sub ((h _ (ht.trans_le hs)).const_mul p.A)

theorem lower {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ p.L z := by
  have hm : MonotoneOn p.L (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hx => (p.first hx).continuousAt.continuousWithinAt)
      (fun _ hx => (p.first (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(p.first (interior_subset hx)).deriv]
    obtain ⟨hu, hv⟩ := p.ordered (interior_subset hx)
    exact p.weighted hu hv
  rw [← p.zero]
  exact hm (by norm_num) hz hz.1

theorem convex : ConvexOn ℝ (Icc 0 1) p.L := by
  have hm : MonotoneOn p.slope (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun _ hx => (p.second hx).continuousAt.continuousWithinAt)
      (fun _ hx => (p.second (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(p.second (interior_subset hx)).deriv]
    obtain ⟨hu, hv⟩ := p.ordered (interior_subset hx)
    exact p.weighted (sq_nonneg _) (pow_le_pow_left₀ hu hv 2)
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun _ hx => (p.first hx).continuousAt.continuousWithinAt)
    (fun _ hx => (p.first (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy hxy
  rw [(p.first (interior_subset hx)).deriv, (p.first (interior_subset hy)).deriv]
  exact hm (interior_subset hx) (interior_subset hy) hxy

/-- Bounding each logarithm by its tangent at one suffices in both projections. -/
theorem upper : p.L 1 ≤ p.A*((1-p.s)/(1-p.t)-1) + 4*(1/(1-p.t)-1) ∧
    p.L 1 ≤ (p.A+4)*((1-p.s)/(1-p.t)-1) + 4*(1/(1-p.s)-1) := by
  have ht := sub_pos.mpr p.cap
  have hs := sub_pos.mpr (p.order.trans_lt p.cap)
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht)
  have h₁ := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
  have h₂ := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  rw [Real.log_div hs.ne' ht.ne'] at h
  rw [Real.log_div one_ne_zero ht.ne', Real.log_one] at h₁
  rw [Real.log_div one_ne_zero hs.ne', Real.log_one] at h₂
  simp only [L, mul_one]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h p.exponent, h₁]
  · nlinarith only [mul_le_mul_of_nonneg_left h p.exponent, h, h₂]

end LogDensity


namespace LogDensity

/-- Lower projection with the section parameter `j`. -/
def lowerPair (P j : ℝ) (h : 5 < P) (h' : 0 < j) : LogDensity where
  A := (P-5)/2
  s := 2*j/(P+2*j)
  t := 2*(j+1)/(P+2*j)
  exponent := by linarith
  nonneg := by positivity
  order := div_le_div_of_nonneg_right (by linarith) (by positivity)
  cap := (div_lt_one (by positivity)).mpr (by linarith)

/-- Upper projection on the branch where the exterior slope can
exceed `6/25`. Here `j = 1 + b`. -/
def upperPair (a b : ℝ) (h : 3 < a) (h' : 0 < b) : LogDensity where
  A := a-2
  s := b/(a+1+b)
  t := (1+b)/(a+1+b)
  exponent := by linarith
  nonneg := by positivity
  order := div_le_div_of_nonneg_right (by linarith) (by positivity)
  cap := (div_lt_one (by positivity)).mpr (by linarith)

theorem lower_clip {P j : ℝ} (h : 5 < P) (h' : 0 < j) (hmax : j < (P-5)/5) :
    let p := lowerPair P j h h'
    ProjectedDomain ((P-5)/2) 1 j p.t ∧ p.L 1 ≤ 8/3 := by
  let p := lowerPair P j h h'
  have hu : 0 < P+2*j := by linarith
  have hv : 0 < P-2 := by linarith
  have he : 1-p.t = (P-2)/(P+2*j) := by
    simp only [p, lowerPair]
    field_simp
    ring
  have hs : 1-p.s = P/(P+2*j) := by
    simp only [p, lowerPair]
    field_simp
    ring
  constructor
  · have hle : p.t ≤ 2*P/(7*P-10) := by
      change 2*(j+1)/(P+2*j) ≤ _
      rw [div_le_div_iff₀ hu (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right hmax.le hv.le]
    refine ⟨Or.inl ⟨rfl, by linarith, ?_⟩, h', by linarith, ?_, ?_⟩
    · rwa [show 2*((P-5)/2)+5 = P by ring]
    · exact div_pos (by linarith) hu
    · exact hle.trans_lt ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  · have heq : p.A*((1-p.s)/(1-p.t)-1) + 4*(1/(1-p.t)-1) = (P-5+8*(j+1))/(P-2) := by
      rw [he, hs]
      change (P-5)/2 * _ + _ = _
      field_simp
      ring
    have hh := p.upper.1
    rw [heq] at hh
    exact hh.trans ((div_le_iff₀ hv).mpr (by linarith))

theorem upper_clip {a b : ℝ} (h : 3 < a) (h' : 0 < b) (hmax : b < (2*a-1)/5) :
    let p := upperPair a b h h'
    ProjectedDomain (a+2) (-1) (1+b) p.s ∧ p.L 1 ≤ 8/3 := by
  let p := upperPair a b h h'
  have hu : 0 < a+1+b := by linarith
  have hv : 0 < a+1 := by linarith
  have ha : 0 < a := by linarith
  have he : 1-p.t = a/(a+1+b) := by
    simp only [p, upperPair]
    field_simp
    ring
  have hs : 1-p.s = (a+1)/(a+1+b) := by
    simp only [p, upperPair]
    field_simp
    ring
  constructor
  · have hle : p.s ≤ 2/7 := (div_le_iff₀ hu).mpr (by linarith)
    exact ⟨Or.inr ⟨rfl, by linarith, hle⟩, by linarith, by linarith, div_pos h' hu, hle.trans_lt (by norm_num)⟩
  · have heq : (p.A+4)*((1-p.s)/(1-p.t)-1) + 4*(1/(1-p.s)-1) =
        ((a+2)*(a+1)+4*b*a)/(a*(a+1)) := by
      rw [he, hs]
      change (a-2+4)*_ + _ = _
      field_simp
      ring
    have hh := p.upper.2
    rw [heq] at hh
    apply hh.trans
    rw [div_le_iff₀ (mul_pos ha hv)]
    nlinarith only [mul_le_mul_of_nonneg_right hmax.le ha.le, h, sq_nonneg (a-3)]

end LogDensity


def ProjectedDensity.ofLog {W : ℝ → ℝ} {H D σ j w b T : ℝ} {Y : ℝ → ℝ}
    (p : LogDensity) (clip : ProjectedDomain D σ j w ∧ p.L 1 ≤ 8/3)
    (pos : 0 < T) (cut : b ∈ Ioc (0:ℝ) 1) (hc : ContinuousOn Y (Icc 0 b))
    (start : Y 0 = 0) (turn : Y b = H)
    (height : ∀ z ∈ Ioo 0 b, HasDerivAt Y (2*T*z*Real.exp (p.L z)) z)
    (order : ∀ z ∈ Ioo 0 b, deriv W (Y z) ≤ refSlope D σ j (w*z)) :
    ProjectedDensity W H :=
  ⟨D, σ, j, w, b, T, Y, p.L, clip.1, pos, cut, hc, start, turn, height, order, p.zero, clip.2,
    fun _ hz => p.lower ⟨hz.1.le, hz.2.le.trans cut.2⟩, p.convex⟩

end FourCycles.Jacobi
