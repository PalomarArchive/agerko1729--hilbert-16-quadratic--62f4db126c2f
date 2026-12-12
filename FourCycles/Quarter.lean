module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import FourCycles.QuarterBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter
open scoped Topology
/-!
# The small-slope branch, §13

The comparison below treats the fitted response as a differentiable function of
duration, speed asymmetry and first variation. The construction of that fit
from ordinary excursions is a separate hypothesis. We use the signed ninth
order coefficient to start comparison at a positive time. Only continuity is
needed at the terminal section, where the tested force can have a pole.
-/

noncomputable section

namespace FourCycles
namespace Quarter

/-- Matching the order-seven asymmetry and order-eight first variation
determines the leading coefficients of both gaps in the proof of Theorem 13.9. -/
theorem short_match_coefficients {a b D ζ : ℝ}
    (hD : 7 * D = -2 * D + ζ / (3 * 3584))
    (hz : a + b = D) (hT : a + b / 3 = D / 5) :
    180 * a = -ζ / 2688 ∧ 32 * (D / 3 + a - b) = -ζ / 2835 := by
  constructor <;> linarith

/-- A positive leading coefficient starts a comparison strictly to the right
of the turn. -/
lemma positive_near_turn {f : ℝ → ℝ} {k : ℕ} {c u : ℝ}
    (hu : 0 < u) (hc : 0 < c)
    (h : Tendsto (fun t => f t / t ^ k) (𝓝[>] 0) (𝓝 c)) :
    ∃ t ∈ Ioo 0 u, 0 < f t := by
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 u := Ioo_mem_nhdsGT hu
  obtain ⟨t, ht, hq⟩ := (hs.and (h.eventually (eventually_gt_nhds hc))).exists
  exact ⟨t, ht, (div_pos_iff_of_pos_right (pow_pos ht.1 k)).mp hq⟩

/-- A constant lower barrier only needs an inward derivative at its contacts. -/
lemma lower_barrier {f : ℝ → ℝ} {a b v : ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ t ∈ Ico a b, DifferentiableAt ℝ f t)
    (ha : v ≤ f a)
    (hcross : ∀ t ∈ Ico a b, f t = v → 0 < deriv f t) :
    ∀ t ∈ Icc a b, v ≤ f t := by
  intro t ht
  exact image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun _ => v) (f' := fun _ => 0)
    continuousOn_const (fun x _ => (hasDerivAt_const x v).hasDerivWithinAt)
    ha hcont (fun x hx => (hdiff x hx).hasDerivAt.hasDerivWithinAt)
    (fun x hx eq => hcross x hx eq.symm) ht

/-- A continuous function which starts positive stays positive if its
derivative is strictly positive at every zero, including a terminal zero. -/
lemma positive_of_upcrossing {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ t ∈ Ico a b, DifferentiableAt ℝ f t)
    (ha : 0 < f a)
    (hcross : ∀ t ∈ Icc a b, f t = 0 → 0 < deriv f t) :
    0 < f b := by
  have hl := lower_barrier hcont hdiff ha.le
    (fun t ht => hcross t ⟨ht.1, ht.2.le⟩)
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  rcases (hl b hb).eq_or_lt with heq | hpos
  · have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (hcross b hb heq.symm) heq.symm
    have hr : ∀ᶠ x : ℝ in 𝓝[<] b, x ∈ Ioo a b := Ioo_mem_nhdsLT hab
    obtain ⟨x, hx, hx'⟩ := (hr.and (hs.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hx.2), sign_eq_neg_one_iff] at hx'
    exact False.elim ((not_lt_of_ge (hl x ⟨hx.1.le, hx.2.le⟩)) hx')
  · exact hpos

/-- Strict terminal comparison from signed transport on the open interval.
The proof fences the gap below by a positive constant. No boundedness of
its derivative at either endpoint is required. -/
theorem positive_terminal_gap {f z k : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (ha : 0 < f a) (hf : ContinuousOn f (Icc a b))
    (hz : ∀ x ∈ Ico a b, 0 < z x)
    (hk : ∀ x ∈ Ico a b, 0 < k x)
    (h : ∀ x ∈ Ico a b, HasDerivAt f (f x / z x + k x) x) :
    0 < f b := by
  have hh := lower_barrier hf (fun x hx => (h x hx).differentiableAt) le_rfl
    (fun x hx he => by
      rw [(h x hx).deriv, he]
      exact add_pos (div_pos ha (hz x hx)) (hk x hx))
  exact ha.trans_le (hh b ⟨hab.le, le_rfl⟩)

/-- Proposition 13.8 at a zero of the partial derivative of the fitted
second variation. Here `H` denotes Γ_T and `b` denotes (1−f⁻²)/(rD).
The stronger ratio and impulse bounds are needed only when X is negative.
This includes the affine case, where X is positive. -/
theorem zero_rhs_pos {T z F A X N J G H b : ℝ}
    (ht : 0 < T) (hz : 0 < z) (ha : 0 < T / 2 + A)
    (hg : G = T ^ 2 * X - T * N)
    (hu : G ≤ T * (T / (2 * z) - J))
    (hp : 0 < F + T * N)
    (hq : 0 < F + T * (A / z + N) + 2 * A * (N - J))
    (hh : 2 * T * X ≤ H)
    (hl : X < 0 → 2 * T * X - T * X / 2 ≤ H)
    (hi : X < 0 → T < 6 * A →
      0 < b ∧ 0 < X + b / 2 ∧ 2 * T * X + T * b ≤ H) :
    0 < F - G + (T / 2 + A) * H := by
  have h0 : F + T * N + 2 * A * T * X ≤ F - G + (T / 2 + A) * H := by
    rw [hg]
    nlinarith only [mul_le_mul_of_nonneg_left hh ha.le]
  rcases lt_or_ge A 0 with hneg | hnon
  · have hx : T * X ≤ T / (2 * z) + N - J := by
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [hg] at hu
      nlinarith only [hu]
    refine lt_of_lt_of_le ?_ h0
    calc
      0 < F + T * (A / z + N) + 2 * A * (N - J) := hq
      _ = F + T * N + 2 * A * (T / (2 * z) + N - J) := by field_simp; ring
      _ ≤ F + T * N + 2 * A * T * X := by
        nlinarith only [mul_le_mul_of_nonpos_left hx hneg.le]
  rcases le_or_gt 0 X with hx | hx
  · exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg hp (by positivity)) h0
  rcases le_or_gt (6 * A) T with hsmall | hlarge
  · have hv : 0 ≤ T * (3 * A / 2 - T / 4) * X :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)) hx.le
    rw [hg]
    nlinarith only [hp, hv, mul_le_mul_of_nonneg_left (hl hx) ha.le]
  · obtain ⟨hb, hc, hd⟩ := hi hx hlarge
    have hv : 0 ≤ 2 * A * T * (X + b / 2) + T ^ 2 * b / 2 := by positivity
    rw [hg]
    nlinarith only [hp, hv, mul_le_mul_of_nonneg_left hd ha.le]

/-- At a zero on a frozen quadratic, the comparison with the affine
quarter-slope flight gives the two bounds involving rStar and TStar.
The other inputs are the endpoint estimates and the impulse bound. -/
structure ZeroData (t w T G H : ℝ) where
  r : ℝ
  f : ℝ
  X : ℝ
  D : ℝ
  r_gt : 1 < r
  exp_eq : Real.exp (t / 2) = f * r
  asymmetry : w = z r
  affine_r : r ≤ rStar t
  affine_T : TStar t ≤ T
  response : G = T ^ 2 * X - T * N r f
  upper : G ≤ T * (T / (2 * w) - J r f)
  ratio : 2 * T * X ≤ H
  ratio_neg : X < 0 → 2 * T * X - T * X / 2 ≤ H
  impulse : X < 0 → T < 6 * A r f →
    0 < D ∧ 0 < X + (1 - 1 / f ^ 2) / (r * D) / 2 ∧
      2 * T * X + T * ((1 - 1 / f ^ 2) / (r * D)) ≤ H

theorem ZeroData.pos {t w T G H v : ℝ} (h : ZeroData t w T G H)
    (ht : 0 < t) (htr : w ^ 2 * v = w ^ 2 * deriv (Response.C t) w - G +
      (T / 2 + w ^ 2 * deriv (Response.B t) w) * H) : 0 < v := by
  have hr := h.r_gt
  have hf : 1 < h.f := by
    have hp := lt_of_le_of_lt h.affine_r (rStar_lt ht)
    rw [h.exp_eq] at hp
    nlinarith
  have hl := (TStar_lower ht hr h.affine_r h.exp_eq).trans_le h.affine_T
  obtain ⟨hc, h₁, h₂⟩ := algebraic_bounds hr hf hl.le
  have hu := h.upper
  simp only [h.asymmetry] at hu
  have hp := zero_rhs_pos (b := (1 - 1 / h.f ^ 2) / (h.r * h.D))
    ((lowerT_pos hr hf).trans hl) (z_pos hr) hc h.response hu
    h₁ h₂ h.ratio h.ratio_neg (fun hx hA => by
      obtain ⟨hd, hrest⟩ := h.impulse hx hA
      refine ⟨div_pos ?_ (by positivity), hrest⟩
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith)
  obtain ⟨ha, hF, _⟩ := transport_coefficients hr hf h.exp_eq
  simp only [h.asymmetry, ha, hF] at htr
  rw [← htr] at hp
  exact pos_of_mul_pos_right hp (sq_nonneg _)

/-- The differentiation in z holding t and T fixed. -/
def slope (Γ : ℝ × ℝ × ℝ → ℝ) (t z T : ℝ) : ℝ :=
  fderiv ℝ Γ (t, z, T) (0, 1, 0)

/-- Transport along a moving match (Lemma 3.6 and §13). The derivatives
of T along the frozen and moving paths must coincide. -/
theorem moving_derivative {Γ : ℝ × ℝ × ℝ → ℝ} {z T zc Tc : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ Γ (t, z t, T t))
    (hz : DifferentiableAt ℝ z t) (hT : DifferentiableAt ℝ T t)
    (hzc : DifferentiableAt ℝ zc t) (hTc : HasDerivAt Tc (deriv T t) t)
    (heqz : zc t = z t) (heqT : Tc t = T t) :
    HasDerivAt (fun u => Γ (u, z u, T u))
      (deriv (fun u => Γ (u, zc u, Tc u)) t +
        slope Γ t (z t) (T t) * (deriv z t - deriv zc t)) t := by
  have hc : HasFDerivAt Γ (fderiv ℝ Γ (t, z t, T t)) (t, zc t, Tc t) := by
    rw [heqz, heqT]
    exact hd.hasFDerivAt
  have hm := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hz.hasDerivAt.prodMk hT.hasDerivAt))
  have hfreeze := hc.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hzc.hasDerivAt.prodMk hTc))
  change HasDerivAt (fun u => Γ (u, zc u, Tc u)) _ _ at hfreeze
  have hvec : (1, deriv z t, deriv T t) =
      (1, deriv zc t, deriv T t) +
        (deriv z t - deriv zc t) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    ext <;> simp
  rw [hfreeze.deriv, slope, mul_comm]
  rw [hvec, map_add, map_smul, smul_eq_mul] at hm
  exact hm

private theorem direction_change {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Γ : V → ℝ} {x v : ℝ → V} {x' v' : V} {t : ℝ}
    (h : ContDiffAt ℝ 2 Γ (x t))
    (hx : HasDerivAt x x' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => fderiv ℝ Γ (x s) (v s))
      (fderiv ℝ (fderiv ℝ Γ) (x t) x' (v t) + fderiv ℝ Γ (x t) v') t := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hx).clm_apply hv

set_option maxHeartbeats 1500000 in
/-- The equation at a zero of Γ_z in Proposition 13.8, obtained by
differentiating the quadratic transport surface transversely. -/
theorem transport_at_zero {Γ : ℝ × ℝ × ℝ → ℝ} {z T Z : ℝ → ℝ} {t : ℝ}
    (hw : 0 < z t) (hw' : z t < 1)
    (hz : HasDerivAt z (Z (z t)) t)
    (hT : HasDerivAt T (T t / (2 * z t) - Response.B t (z t)) t)
    (hZ : DifferentiableAt ℝ Z (z t))
    (hΓ : ContDiffAt ℝ 2 Γ (t, z t, T t))
    (htr : ∀ᶠ w in 𝓝 (z t),
      fderiv ℝ Γ (t, w, T t) (1, Z w, T t / (2 * w) - Response.B t w) =
        Γ (t, w, T t) / w + Response.C t w)
    (hzero : slope Γ t (z t) (T t) = 0) :
    z t ^ 2 * deriv (fun s => slope Γ s (z s) (T s)) t =
      z t ^ 2 * deriv (Response.C t) (z t) - Γ (t, z t, T t) +
      (T t / 2 + z t ^ 2 * deriv (Response.B t) (z t)) *
        fderiv ℝ Γ (t, z t, T t) (0, 0, 1) := by
  have hd := hΓ.differentiableAt (by norm_num)
  have hsym := hΓ.isSymmSndFDerivAt (by simp)
  let L := fderiv ℝ Γ (t, z t, T t)
  let K := fderiv ℝ (fderiv ℝ Γ) (t, z t, T t)
  let e : ℝ × ℝ × ℝ := (0, 1, 0)
  let v : ℝ × ℝ × ℝ := (1, Z (z t), T t / (2 * z t) - Response.B t (z t))
  let m := - T t / (2 * z t ^ 2) - deriv (Response.B t) (z t)
  let a : ℝ × ℝ × ℝ := (0, deriv Z (z t), m)
  change L e = 0 at hzero
  have hc : HasDerivAt (fun s => (s, z s, T s)) v t :=
    (hasDerivAt_id' t).prodMk (hz.prodMk hT)
  have hh := direction_change (x := fun s => (s, z s, T s)) hΓ hc (hasDerivAt_const t e)
  change HasDerivAt (fun s => slope Γ s (z s) (T s)) (K v e + L 0) t at hh
  rw [map_zero, add_zero] at hh
  have hv : HasDerivAt (fun w : ℝ => (t, w, T t)) e (z t) :=
    (hasDerivAt_const (z t) t).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const (z t) (T t)))
  have htmp : HasDerivAt (fun w => T t / (2 * w) - Response.B t w) m (z t) := by
    convert! ((hasDerivAt_const (z t) (T t)).div ((hasDerivAt_id' (z t)).const_mul 2)
      (by positivity)).sub (B_deriv t hw hw').differentiableAt.hasDerivAt using 1
    dsimp [m]
    field_simp
    ring
  have ha : HasDerivAt (fun w : ℝ => (1, Z w, T t / (2 * w) - Response.B t w)) a (z t) :=
    (hasDerivAt_const (z t) 1).prodMk (hZ.hasDerivAt.prodMk htmp)
  have hl := direction_change (x := fun w => (t, w, T t)) hΓ hv ha
  have hr := ((hd.hasFDerivAt.comp_hasDerivAt (z t) hv).div (hasDerivAt_id' (z t)) hw.ne').add
    (C_deriv t hw hw').differentiableAt.hasDerivAt
  have he := hl.unique (hr.congr_of_eventuallyEq htr)
  change K e v + L a = (L e * z t - Γ (t, z t, T t) * 1) / z t ^ 2 +
    deriv (Response.C t) (z t) at he
  have ha' : a = deriv Z (z t) • e + m • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    ext <;> simp [e, a]
  have hs : K e v = K v e := hsym.eq _ _
  rw [hs, ha', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hzero] at he
  rw [hh.deriv]
  change z t ^ 2 * K v e = _ - _ + _ * L (0, 0, 1)
  dsimp only [m] at he
  field_simp at he
  linarith only [he]

/-- Data along the quadratic whose parameters are frozen at duration u.
The short-time limit is Lemma 13.3. At a zero, the smooth surface
transport equation is only used locally with t and T fixed. -/
structure Frozen (Γ : ℝ × ℝ × ℝ → ℝ) (u : ℝ) where
  z : ℝ → ℝ
  T : ℝ → ℝ
  dz : ∀ t ∈ Ioc 0 u, DifferentiableAt ℝ z t
  dT : ∀ t ∈ Ioc 0 u, HasDerivAt T (T t / (2 * z t) - Response.B t (z t)) t
  dG : HasDerivAt (fun t => Γ (t, z t, T t))
    (Γ (u, z u, T u) / z u + Response.C u (z u)) u
  short : Tendsto (fun t => slope Γ t (z t) (T t) / t ^ 2) (𝓝[>] 0) (𝓝 64)
  smooth : ∀ t ∈ Ioc 0 u, ContDiffAt ℝ 2 Γ (t, z t, T t)
  surface : ∀ t ∈ Ioc 0 u, slope Γ t (z t) (T t) = 0 →
    ∃ Z : ℝ → ℝ, DifferentiableAt ℝ Z (z t) ∧ Z (z t) = deriv z t ∧
      ∀ᶠ w in 𝓝 (z t),
        fderiv ℝ Γ (t, w, T t) (1, Z w, T t / (2 * w) - Response.B t w) =
          Γ (t, w, T t) / w + Response.C t w
  estimates : ∀ t ∈ Ioc 0 u, slope Γ t (z t) (T t) = 0 →
    Nonempty (ZeroData t (z t) (T t) (Γ (t, z t, T t))
      (fderiv ℝ Γ (t, z t, T t) (0, 0, 1)))

set_option maxHeartbeats 900000 in
/-- Proposition 13.8, first-zero argument along the frozen fit. -/
theorem Frozen.slope_pos {Γ : ℝ × ℝ × ℝ → ℝ} {u : ℝ} (c : Frozen Γ u) (hu : 0 < u) :
    0 < slope Γ u (c.z u) (c.T u) := by
  let g := fun t => slope Γ t (c.z t) (c.T t)
  obtain ⟨a, ha, hp⟩ := positive_near_turn (f := g) hu (by norm_num : (0 : ℝ) < 64) c.short
  have hsub : Icc a u ⊆ Ioc 0 u := fun t ht => ⟨ha.1.trans_le ht.1, ht.2⟩
  have hd (t : ℝ) (ht : t ∈ Ioc 0 u) : DifferentiableAt ℝ g t := by
    have hz := (hasDerivAt_id' t).prodMk ((c.dz t ht).hasDerivAt.prodMk (c.dT t ht))
    exact (direction_change (x := fun s => (s, c.z s, c.T s)) (c.smooth t ht)
      hz (hasDerivAt_const t (0, 1, 0))).differentiableAt
  apply positive_of_upcrossing ha.2
    (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (hsub ⟨ht.1, ht.2.le⟩)) hp
  intro t ht hzero
  have hi := hsub ht
  obtain ⟨e⟩ := c.estimates t hi hzero
  obtain ⟨Z, hZ, hdz, htr⟩ := c.surface t hi hzero
  have hr := e.r_gt
  have hw : 0 < c.z t := e.asymmetry.symm ▸ z_pos hr
  have hw' : c.z t < 1 := by
    rw [e.asymmetry]
    exact (div_lt_one (by positivity : 0 < e.r + 1)).mpr (by linarith)
  exact e.pos hi.1 (transport_at_zero hw hw' (by rw [hdz]; exact (c.dz t hi).hasDerivAt)
    (c.dT t hi) hZ (c.smooth t hi) htr hzero)

/-- Comparison data for one tested path. The sign is −1 on the interior
and +1 on the exterior. A fit is needed at each *open* time, with the
derivatives of z ordered as in the proof of Theorem 13.9. -/
structure Path (Γ : ℝ × ℝ × ℝ → ℝ) (σ τ : ℝ) where
  z : ℝ → ℝ
  T : ℝ → ℝ
  G : ℝ → ℝ
  ζ : ℝ
  curvature : 0 < σ * (-ζ / 2835)
  short : Tendsto (fun t => (G t - Γ (t, z t, T t)) / t ^ 9)
    (𝓝[>] 0) (𝓝 (-ζ / 2835))
  continuous : ContinuousOn (fun t => G t - Γ (t, z t, T t)) (Ioc 0 τ)
  z_pos : ∀ t ∈ Ioo 0 τ, 0 < z t
  dz : ∀ t ∈ Ioo 0 τ, DifferentiableAt ℝ z t
  dT : ∀ t ∈ Ioo 0 τ, HasDerivAt T (T t / (2 * z t) - Response.B t (z t)) t
  dG : ∀ t ∈ Ioo 0 τ, HasDerivAt G (G t / z t + Response.C t (z t)) t
  fits : ∀ t ∈ Ioo 0 τ, ∃ c : Frozen Γ t,
    c.z t = z t ∧ c.T t = T t ∧ 0 < σ * (deriv c.z t - deriv z t)

/-- Transport gives a positive forcing of the signed gap. -/
theorem Path.transport {Γ : ℝ × ℝ × ℝ → ℝ} {σ τ : ℝ} (p : Path Γ σ τ)
    {t : ℝ} (ht : t ∈ Ioo 0 τ) :
    ∃ k > 0, HasDerivAt (fun s => σ * (p.G s - Γ (s, p.z s, p.T s)))
      (σ * (p.G t - Γ (t, p.z t, p.T t)) / p.z t + k) t := by
  obtain ⟨c, hz, hT, hgap⟩ := p.fits t ht
  have hi : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  have hs := c.slope_pos ht.1
  have hd := (c.smooth t hi).differentiableAt (by norm_num)
  rw [hz, hT] at hs hd
  refine ⟨_, mul_pos hs hgap, ?_⟩
  have hct : HasDerivAt c.T (deriv p.T t) t := by
    rw [(p.dT t ht).deriv, ← hz, ← hT]
    exact c.dT t hi
  have hm := moving_derivative hd (p.dz t ht)
    (p.dT t ht).differentiableAt (c.dz t hi) hct hz hT
  rw [c.dG.deriv, hz, hT] at hm
  convert! ((p.dG t ht).sub hm).const_mul σ using 1
  ring

theorem Path.terminal_gap {Γ : ℝ × ℝ × ℝ → ℝ} {σ τ : ℝ} (p : Path Γ σ τ)
    (hτ : 0 < τ) : 0 < σ * (p.G τ - Γ (τ, p.z τ, p.T τ)) := by
  let f := fun t => σ * (p.G t - Γ (t, p.z t, p.T t))
  have hshort : Tendsto (fun t => f t / t ^ 9) (𝓝[>] 0) (𝓝 (σ * (-p.ζ / 2835))) := by
    simpa only [f, mul_div_assoc] using (tendsto_const_nhds.mul p.short)
  obtain ⟨a, ha, hp⟩ := positive_near_turn hτ p.curvature hshort
  have hsub : Ico a τ ⊆ Ioo 0 τ := fun t ht => ⟨ha.1.trans_le ht.1, ht.2⟩
  have hc : ContinuousOn f (Icc a τ) :=
    continuousOn_const.mul (p.continuous.mono (fun t ht => ⟨ha.1.trans_le ht.1, ht.2⟩))
  apply positive_terminal_gap (z := p.z) (k := fun t => deriv f t - f t / p.z t)
    ha.2 hp hc (fun t ht => p.z_pos t (hsub ht))
  · intro t ht
    obtain ⟨k, hk, hd⟩ := p.transport (hsub ht)
    change HasDerivAt f (f t / p.z t + k) t at hd
    rw [hd.deriv]
    linarith
  · intro t ht
    obtain ⟨k, _, hd⟩ := p.transport (hsub ht)
    rw [add_sub_cancel]
    exact hd.differentiableAt.hasDerivAt

end Quarter

/-- Common fit at launch energy E in Theorem 13.9. Constructing these
data from the force hypotheses, in particular both continuations, the
short-time limits and the frozen estimates, remains an analytic obligation.
The positive returning speed n is common. -/
structure QuarterFit (ti te : ℝ → ℝ) (E : ℝ) where
  p : ℝ
  n : ℝ
  n_pos : 0 < n
  loss : n < p
  energy : E = p ^ 2 / 2
  duration : 0 < ti E
  Γ : ℝ × ℝ × ℝ → ℝ
  i : Quarter.Path Γ (-1) (ti E)
  e : Quarter.Path Γ 1 (te E)
  iz : i.z (ti E) = Response.z p n
  ez : e.z (te E) = Response.z p n
  iT : i.T (ti E) = Response.T (Response.Q (ti E) p n) (deriv ti E)
  eT : e.T (te E) = Response.T (Response.Q (te E) p n) (deriv te E)
  iG : i.G (ti E) = Response.G (Response.Q (ti E) p n) (deriv ti E) (iteratedDeriv 2 ti E)
  eG : e.G (te E) = Response.G (Response.Q (te E) p n) (deriv te E) (iteratedDeriv 2 te E)

/-- The common terminal fit separates the duration second derivatives. -/
theorem QuarterFit.duration_second_lt {ti te : ℝ → ℝ} {E : ℝ}
    (fit : QuarterFit ti te E) (ht : ti E = te E) (ht' : deriv ti E = deriv te E) :
    iteratedDeriv 2 ti E < iteratedDeriv 2 te E := by
  have hi := fit.i.terminal_gap fit.duration
  have he := fit.e.terminal_gap (ht ▸ fit.duration)
  rw [fit.iz, fit.iT, fit.iG, ht, ht'] at hi
  rw [fit.ez, fit.eT, fit.eG] at he
  have hm : Response.G (Response.Q (te E) fit.p fit.n) (deriv te E) (iteratedDeriv 2 ti E) <
      Response.G (Response.Q (te E) fit.p fit.n) (deriv te E) (iteratedDeriv 2 te E) := by
    linarith only [hi, he]
  have hq := Response.Q_pos (t := te E) fit.n_pos fit.loss
  exact lt_of_add_lt_add_right ((div_lt_div_iff_of_pos_right (sq_pos_of_pos hq)).mp hm)

end FourCycles
