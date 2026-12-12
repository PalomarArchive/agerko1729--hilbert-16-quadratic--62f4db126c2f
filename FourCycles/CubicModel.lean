module

public import FourCycles.CubicVelocity

@[expose] public section

/-!
# Realization of the comparison polynomials

Write the section polynomial as A² + 3As v + c v² + d v³.
In the auxiliary coordinate r the height is 3sr + 3dr²/2 and
the square root of the constant coefficient is a(r). The change
of velocity v = a(r)u/(A−dru) reduces the two kinetic equations
to inversion of scalar primitives. The same parametrization
also treats s = 0, the positive pole.
-/

noncomputable section

namespace FourCycles.Cubic.ModelFlight

open Set Filter MeasureTheory
open scoped Topology

structure Polynomial where
  A : ℝ
  s : ℝ
  c : ℝ
  d : ℝ
  A_pos : 0 < A
  s_nonneg : 0 ≤ s
  d_nonneg : 0 ≤ d
  regular : 0 < s ∨ 0 < d

namespace Polynomial

variable (q : Polynomial)

def f (v : ℝ) := q.A ^ 2 + 3 * q.A * q.s * v + q.c * v ^ 2 + q.d * v ^ 3
def a (r : ℝ) := q.A + q.c * r + 3 * q.s * q.d * r ^ 2 + q.d ^ 2 * r ^ 3
def X (r : ℝ) := 3 * q.s * r + 3 / 2 * q.d * r ^ 2
def b (r : ℝ) := 3 * (q.s + q.d * r)
def k (r : ℝ) := q.c + 6 * q.s * q.d * r + 3 * q.d ^ 2 * r ^ 2
def ρ (u : ℝ) := ∫ v in (0 : ℝ)..u, v / q.f v
def phase (r : ℝ) := ∫ y in (0 : ℝ)..r, 1 / q.a y

@[simp] theorem a_zero : q.a 0 = q.A := by simp [a]
@[simp] theorem X_zero : q.X 0 = 0 := by simp [X]
@[simp] theorem ρ_zero : q.ρ 0 = 0 := by simp [ρ]
@[simp] theorem phase_zero : q.phase 0 = 0 := by simp [phase]

theorem f_cont : Continuous q.f := by unfold f; fun_prop

theorem a_deriv (r : ℝ) : HasDerivAt q.a (q.k r) r := by
  have he := hasDerivAt_id' r
  apply ((((he.const_mul q.c).const_add q.A).add
    ((he.pow 2).const_mul (3 * q.s * q.d))).add ((he.pow 3).const_mul (q.d ^ 2))).congr_deriv
  dsimp [k]
  ring

theorem X_deriv (r : ℝ) : HasDerivAt q.X (q.b r) r := by
  have he := hasDerivAt_id' r
  apply ((he.const_mul (3 * q.s)).add ((he.pow 2).const_mul (3 / 2 * q.d))).congr_deriv
  dsimp [b]
  ring

theorem b_deriv (r : ℝ) : HasDerivAt q.b (3 * q.d) r := by
  exact (((hasDerivAt_id' r).const_mul q.d).const_add q.s |>.const_mul 3).congr_deriv (by ring)

theorem k_deriv (r : ℝ) : HasDerivAt q.k (2 * q.d * q.b r) r := by
  have he := hasDerivAt_id' r
  apply (((he.const_mul (6 * q.s * q.d)).const_add q.c).add
    ((he.pow 2).const_mul (3 * q.d ^ 2))).congr_deriv
  dsimp [b]
  ring

theorem a_cont : Continuous q.a := continuous_iff_continuousAt.mpr (fun r => (q.a_deriv r).continuousAt)
theorem X_cont : Continuous q.X := continuous_iff_continuousAt.mpr (fun r => (q.X_deriv r).continuousAt)

theorem b_pos {r : ℝ} (hr : 0 < r) : 0 < q.b r := by
  have hm := q.s_nonneg
  have hn := q.d_nonneg
  unfold b
  rcases q.regular with h | h <;> positivity

theorem X_mono : StrictMonoOn q.X (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) q.X_cont.continuousOn
  rw [interior_Ici]
  exact fun r hr => (q.X_deriv r).deriv.symm ▸ q.b_pos hr

def ready (r : ℝ) := 0 ≤ r ∧ ∀ x ∈ Icc 0 r, 0 < q.a x

variable {q} {r u : ℝ}

theorem ready.of_le (hr : q.ready r) (hu : u ∈ Icc 0 r) : q.ready u :=
  ⟨hu.1, fun x hx => hr.2 x ⟨hx.1, hx.2.trans hu.2⟩⟩

theorem ready.pos (hr : q.ready r) : 0 < q.a r := hr.2 r ⟨hr.1, le_rfl⟩

private theorem gradient {F G : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hn : ∀ x ∈ uIcc 0 u, G x ≠ 0) :
    HasDerivAt (fun v => ∫ x in (0 : ℝ)..v, F x / G x) (F u / G u) u := by
  refine intervalIntegral.integral_hasDerivAt_right
    ((hf.continuousOn.div hg.continuousOn hn).intervalIntegrable) ?_ ?_
  · exact (hf.measurable.div hg.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hf.continuousAt.div hg.continuousAt (hn _ right_mem_uIcc)

theorem ready.phase_deriv (hr : q.ready r) : HasDerivAt q.phase (1 / q.a r) r :=
  gradient continuous_const q.a_cont (by rw [uIcc_of_le hr.1]; exact fun x hx => (hr.2 x hx).ne')

theorem ρ_deriv (hu : ∀ x ∈ uIcc 0 u, 0 < q.f x) : HasDerivAt q.ρ (u / q.f u) u :=
  gradient continuous_id q.f_cont (fun x hx => (hu x hx).ne')

theorem ready.phase_cont (hr : q.ready r) : ContinuousOn q.phase (Icc 0 r) :=
  fun _ hu => (hr.of_le hu).phase_deriv.continuousAt.continuousWithinAt

theorem ready.phase_mono (hr : q.ready r) : StrictMonoOn q.phase (Icc 0 r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hr.phase_cont
  intro u hu
  have h := hr.of_le (interior_subset hu)
  rw [h.phase_deriv.deriv]
  exact one_div_pos.mpr h.pos

theorem ready.phase_pos (hr : q.ready r) (hp : 0 < r) : 0 < q.phase r := by
  simpa only [phase_zero] using hr.phase_mono ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hp

theorem ready.lower (hr : q.ready r) :
    Real.log q.A + q.c * q.phase r ≤ Real.log (q.a r) := by
  let F := fun x => Real.log (q.a x) - q.c * q.phase x
  have hd (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt F ((q.k x - q.c) / q.a x) x := by
    have h := hr.of_le hx
    exact (((q.a_deriv x).log h.pos.ne').sub (h.phase_deriv.const_mul q.c)).congr_deriv (by ring)
  have hh : MonotoneOn F (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    apply div_nonneg _ (hr.2 x hx').le
    have hs := q.s_nonneg
    have hv := q.d_nonneg
    have hu := hx'.1
    unfold k
    linarith only [show 0 ≤ 6 * q.s * q.d * x by positivity, show 0 ≤ 3 * q.d ^ 2 * x ^ 2 by positivity]
  have hi := hh ⟨le_rfl, hr.1⟩ ⟨hr.1, le_rfl⟩ hr.1
  simp only [F, phase_zero, a_zero, mul_zero, sub_zero] at hi
  linarith only [hi]

/-- If the phase remains bounded there is no first zero of the
constant coefficient. -/
theorem no_wall {B : ℝ} (hb : ∀ r, q.ready r → q.phase r ≤ B) : ∀ r, 0 ≤ r → q.ready r := by
  intro r hr
  refine ⟨hr, ?_⟩
  by_contra! h
  obtain ⟨u, hu, hn⟩ := h
  let S := Icc 0 r ∩ {x | q.a x ≤ 0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_le q.a_cont continuous_const)
  obtain ⟨v, ⟨hv, he⟩, hm⟩ := hc.exists_isMinOn ⟨u, hu, hn⟩ continuousOn_id
  have hp : 0 < v := lt_of_le_of_ne hv.1 (by rintro rfl; simpa using q.A_pos.not_ge (q.a_zero ▸ he))
  have hh (x : ℝ) (hx : x ∈ Ioo 0 v) : q.ready x := by
    refine ⟨hx.1.le, fun y hy => ?_⟩
    by_contra! hn
    exact (hy.2.trans_lt hx.2).not_ge (hm ⟨⟨hy.1, (hy.2.trans hx.2.le).trans hv.2⟩, hn⟩)
  have hv' : Real.exp (Real.log q.A - |q.c| * B) ≤ q.a v := by
    apply ge_of_tendsto (q.a_cont.continuousAt.continuousWithinAt (s := Iio v))
    filter_upwards [Ioo_mem_nhdsLT hp] with x hx
    have hr := hh x hx
    rw [← Real.exp_log hr.pos, Real.exp_le_exp]
    have h₁ := mul_le_mul_of_nonneg_left (hb x hr) (abs_nonneg q.c)
    have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le q.c) (hr.phase_pos hx.1).le
    linarith only [hr.lower, h₁, h₂]
  exact (Real.exp_pos _).not_ge (hv'.trans he)

def dual (q : Polynomial) (v : ℝ) := q.A / (q.d * v)

theorem dual_pos (hd : 0 < q.d) (hu : 0 < u) : 0 < q.dual u := div_pos q.A_pos (mul_pos hd hu)
theorem dual_anti (hd : 0 < q.d) : StrictAntiOn q.dual (Ioi 0) := by
  intro x hx y hy hxy
  exact div_lt_div_of_pos_left q.A_pos (mul_pos hd hx) (mul_lt_mul_of_pos_left hxy hd)

theorem dual_eval (hd : 0 < q.d) (hu : 0 < u) :
    q.a (q.dual u) = q.A * q.f u / (q.d * u ^ 3) := by
  unfold a dual f
  field_simp
  ring

theorem dual_deriv (hd : 0 < q.d) (hu : 0 < u) :
    HasDerivAt q.dual (-q.A / (q.d * u ^ 2)) u := by
  apply ((hasDerivAt_const u q.A).div ((hasDerivAt_id' u).const_mul q.d) (mul_pos hd hu).ne').congr_deriv
  field_simp
  ring

theorem ρ_of_le (hf : ∀ x ∈ Icc 0 u, 0 < q.f x) (hr : r ∈ Icc 0 u) :
    HasDerivAt q.ρ (r / q.f r) r := by
  apply ρ_deriv
  rw [uIcc_of_le hr.1]
  exact fun x hx => hf x ⟨hx.1, hx.2.trans hr.2⟩

/-- The two primitives add to a constant on the reciprocal locus.
This puts the turn before a possible pole of the velocity change. -/
theorem dual_identity {p : ℝ} (hd : 0 < q.d) (hu : u ∈ Ioc 0 p)
    (hf : ∀ v ∈ Icc 0 p, 0 < q.f v) (hr : q.ready (q.dual u)) :
    q.phase (q.dual u) + q.ρ u = q.phase (q.dual p) + q.ρ p := by
  rcases hu.2.eq_or_lt with he | hlt
  · rw [he]
  let g := fun x => q.phase (q.dual x) + q.ρ x
  have he (x : ℝ) (hx : x ∈ Icc u p) : HasDerivAt g 0 x := by
    have hp := hu.1.trans_le hx.1
    have hh := hr.of_le ⟨(dual_pos hd hp).le, (dual_anti hd).antitoneOn hu.1 hp hx.1⟩
    have hg := ρ_of_le hf ⟨hp.le, hx.2⟩
    apply ((hh.phase_deriv.comp x (dual_deriv hd hp)).add hg).congr_deriv
    rw [dual_eval hd hp]
    have hA := q.A_pos
    have hB := hf x ⟨hp.le, hx.2⟩
    field_simp
    ring
  obtain ⟨_, _, hv⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hlt
    (fun x hx => (he x hx).continuousAt.continuousWithinAt) (fun x hx => he x (Ioo_subset_Icc_self hx))
  exact (sub_eq_zero.mp ((div_eq_zero_iff).mp hv.symm |>.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm

theorem affine_large {B : ℝ} (hd : q.d = 0) : ∃ r, q.ready r ∧ B < q.phase r := by
  by_contra! hb
  have h := no_wall hb
  have hc : 0 ≤ q.c := by
    by_contra! hn
    have hA := q.A_pos
    have hp : 0 < -q.A / q.c := div_pos_of_neg_of_neg (neg_neg_of_pos hA) hn
    have hv := (h _ hp.le).pos
    have he : q.a (-q.A / q.c) = 0 := by unfold a; rw [hd]; field_simp [hn.ne]; ring
    rw [he] at hv
    exact lt_irrefl 0 hv
  rcases hc.eq_or_lt with he | hc
  · have hf : q.a = fun _ => q.A := by ext x; simp [a, hd, ← he]
    let r := (|B| + 1) * q.A
    have hr : 0 ≤ r := (mul_pos (by positivity) q.A_pos).le
    have hv := hb r (h r hr)
    have hh : q.phase r = |B| + 1 := by
      rw [phase, hf, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, r]
      field_simp [q.A_pos.ne']
    rw [hh] at hv
    linarith only [hv, le_abs_self B]
  let r := Real.exp (Real.log q.A + q.c * B) / q.c
  have hr : 0 < r := by unfold r; positivity
  let g := fun x => Real.log (q.a x) - q.c * q.phase x
  have he (x : ℝ) (hx : x ∈ Icc 0 r) : HasDerivAt g 0 x := by
    have hh := h x hx.1
    apply (((q.a_deriv x).log hh.pos.ne').sub (hh.phase_deriv.const_mul q.c)).congr_deriv
    simp [k, hd, div_eq_mul_inv]
  obtain ⟨_, _, hv⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hr
    (fun x hx => (he x hx).continuousAt.continuousWithinAt) (fun x hx => he x (Ioo_subset_Icc_self hx))
  have hh := (eq_div_iff (sub_pos.mpr hr).ne').mp hv
  simp only [g, a_zero, phase_zero, mul_zero, zero_mul, sub_zero] at hh
  have hx : Real.log (q.a r) ≤ Real.log q.A + q.c * B := by
    linarith only [hh, mul_le_mul_of_nonneg_left (hb r (h r hr.le)) hc.le]
  have hx' := Real.exp_le_exp.mpr hx
  rw [Real.exp_log (h r hr.le).pos] at hx'
  have hh' : q.a r = q.A + Real.exp (Real.log q.A + q.c * B) := by
    simp only [a, hd, r]
    field_simp
    ring
  rw [hh'] at hx'
  linarith only [hx', q.A_pos]

theorem phase_large {p : ℝ} (hp : 0 < p) (hf : ∀ v ∈ Icc 0 p, 0 < q.f v) :
    ∃ r, q.ready r ∧ q.ρ p < q.phase r := by
  rcases q.d_nonneg.eq_or_lt with he | hd
  · exact affine_large he.symm
  by_contra! hb
  have h := no_wall hb
  have hr := dual_pos hd hp
  have ht := (h _ hr.le).phase_pos hr
  have hc := (ρ_of_le hf ⟨le_rfl, hp.le⟩).continuousAt
  have hv : ∀ᶠ u in 𝓝 (0 : ℝ), q.ρ u < q.phase (q.dual p) :=
    hc.eventually_lt_const (by rwa [ρ_zero])
  obtain ⟨u, hu, hu'⟩ := ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 p from Ioo_mem_nhdsGT hp).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hm := h _ (dual_pos hd hu.1).le
  have he := dual_identity hd ⟨hu.1, hu.2.le⟩ hf hm
  linarith only [hu', he, hb _ hm]

def valid (q : Polynomial) (δ v : ℝ) :=
  δ ^ 2 = 1 ∧ 0 < v ∧ ∀ u ∈ Icc 0 v, 0 < q.f (δ * u)

def η (q : Polynomial) (δ u : ℝ) := q.ρ (δ * u)

variable {δ v : ℝ}

theorem valid.δ_ne (h : q.valid δ v) : δ ≠ 0 := by rintro rfl; norm_num [valid] at h

theorem valid.deriv (h : q.valid δ v) (hu : u ∈ Icc 0 v) :
    HasDerivAt (q.η δ) (u / q.f (δ * u)) u := by
  have hh : ∀ x ∈ uIcc 0 (δ * u), 0 < q.f x := by
    rcases sq_eq_one_iff.mp h.1 with he | he
    · subst δ
      simp only [one_mul, uIcc_of_le hu.1]
      exact fun x hx => by simpa using h.2.2 x ⟨hx.1, hx.2.trans hu.2⟩
    · subst δ
      rw [neg_one_mul, uIcc_of_ge (neg_nonpos.mpr hu.1)]
      intro x hx
      have hv : -x ∈ Icc 0 v := ⟨neg_nonneg.mpr hx.2, by linarith only [hx.1, hu.2]⟩
      simpa using h.2.2 _ hv
  apply ((ρ_deriv hh).comp u ((hasDerivAt_id' u).const_mul δ)).congr_deriv
  rw [show δ * u / q.f (δ * u) * (δ * 1) = δ ^ 2 * u / q.f (δ * u) by ring, h.1, one_mul]

theorem valid.cont (h : q.valid δ v) : ContinuousOn (q.η δ) (Icc 0 v) :=
  fun _ hx => (h.deriv hx).continuousAt.continuousWithinAt

theorem valid.mono (h : q.valid δ v) : StrictMonoOn (q.η δ) (Icc 0 v) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) h.cont
  rw [interior_Icc]
  intro y hy
  rw [(h.deriv (Ioo_subset_Icc_self hy)).deriv]
  exact div_pos hy.1 (h.2.2 y (Ioo_subset_Icc_self hy))

@[simp] theorem η_zero (q : Polynomial) (δ : ℝ) : q.η δ 0 = 0 := by simp [η]

theorem valid.pos (h : q.valid δ v) : 0 < q.η δ v := by
  simpa only [η_zero] using h.mono ⟨le_rfl, h.2.1.le⟩ ⟨h.2.1.le, le_rfl⟩ h.2.1

structure Turn (q : Polynomial) (B : ℝ) where
  r : ℝ
  pos : 0 < r
  regular : q.ready r
  value : q.phase r = B

theorem turn (h : q.valid 1 v) : Nonempty (q.Turn (q.η 1 v)) := by
  obtain ⟨r, hr, hlt⟩ := phase_large h.2.1 (by simpa using h.2.2)
  have hh : q.η 1 v ∈ Icc (q.phase 0) (q.phase r) := by
    exact ⟨by simpa using h.pos.le, by simpa only [η, one_mul] using hlt.le⟩
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hr.1 hr.phase_cont hh
  have hp : 0 < s := hs.1.lt_of_ne (by rintro rfl; rw [phase_zero] at he; exact h.pos.ne he)
  exact ⟨⟨s, hp, hr.of_le hs, he⟩⟩

def den (q : Polynomial) (r u : ℝ) := q.A - q.d * r * u

theorem valid.den_pos (h : q.valid δ v) (hr : q.ready r) (hu : u ∈ Icc 0 v)
    (hm : q.phase r + q.η δ u = q.η δ v) : 0 < q.den r (δ * u) := by
  have ha := q.A_pos
  have hd := q.d_nonneg
  have hx := hr.1
  have hy := hu.1
  rcases sq_eq_one_iff.mp h.1 with he | he
  swap
  · rw [den, he, neg_one_mul, mul_neg, sub_neg_eq_add]
    positivity
  subst δ
  simp only [η, one_mul] at hm
  rw [den, one_mul, sub_pos]
  rcases hd.eq_or_lt with he | hd
  · simpa [← he] using ha
  rcases hy.eq_or_lt with he | hy
  · simpa [← he] using ha
  by_contra! hbad
  have he : q.dual u ≤ r := (div_le_iff₀ (mul_pos hd hy)).mpr (by nlinarith only [hbad])
  have h₁ : q.dual u ∈ Icc 0 r := ⟨(dual_pos hd hy).le, he⟩
  have h₂ : q.dual v ∈ Icc 0 r :=
    ⟨(dual_pos hd h.2.1).le, ((dual_anti hd).antitoneOn hy h.2.1 hu.2).trans he⟩
  have hh := dual_identity hd ⟨hy, hu.2⟩ (by simpa using h.2.2) (hr.of_le h₁)
  have hv := (hr.of_le h₂).phase_pos (dual_pos hd h.2.1)
  have hw := hr.phase_mono.monotoneOn h₁ ⟨hr.1, le_rfl⟩ he
  linarith only [hh, hv, hw, hm]

end Polynomial
end FourCycles.Cubic.ModelFlight
