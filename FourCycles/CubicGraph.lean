module

public import FourCycles.CubicMotion

@[expose] public section

/-!
# Derivatives of the coefficient boundaries in §4.2

Implicit differentiation of the coefficients a₁ and a₃ gives
smooth local graphs for the pole and the affine endpoint. Their
derivatives at fixed duration are negative. The computation uses
the full coefficient variation, including its residue at zero.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Chart

open Set Filter
open scoped Topology ContDiff

def A₁ (E M z T : ℝ) := (coeff E M z T).a₁
def A₃ (E M z T : ℝ) := (coeff E M z T).a₃
def ε (z : ℝ) := -(1 - z ^ 2) / (8 * z ^ 2)

variable {E M z T : ℝ} (q : Match E M z T)

include q in
theorem Match.ε_neg : ε z < 0 :=
  div_neg_of_neg_of_pos (neg_neg_of_pos q.section_data.h_pos) (mul_pos (by norm_num) (pow_pos q.c.z_pos _))

private def gZ := q.varyZ.a.g z (ε z)
private def gT := q.varyT.a.g T 0

private theorem gZ_eq :
    gZ q = q.c.shape (ε z * q.c.coeff.a₁ / (q.c.p * q.c.n) ^ 2) 0
      (ε z * q.c.coeff.a₁ * z * q.c.d ^ 2 * q.c.w.I₂ / (q.c.p * q.c.n * q.c.N)) := by
  let u := q.varyZ
  have h := u.through.linearized ((Family.terminal_deriv q.c.z_pos).congr_of_eventuallyEq u.energy)
    ((hasDerivAt_const z T).congr_of_eventuallyEq u.first)
  have he := q.c.linearized_shape q.positive q.closed h.1
  simpa only [zero_mul, zero_div, sub_zero, ε, gZ, u] using he

private theorem gT_eq :
    gT q = q.c.shape 0 (1 / (2 * (q.c.p + q.c.n)))
      (-(z * q.c.w.I₁ / (2 * (q.c.p + q.c.n) * q.c.N))) := by
  let u := q.varyT
  have h₀ : (fun y => u.a.R y ^ 2 / 2) =ᶠ[𝓝 T] fun _ => (-u.c.n) ^ 2 / 2 := by
    filter_upwards [u.energy] with y hy
    rw [hy]
  have h := u.through.linearized ((hasDerivAt_const T _).congr_of_eventuallyEq h₀)
    ((hasDerivAt_id' T).congr_of_eventuallyEq u.first)
  have he := q.c.linearized_shape q.positive q.closed h.1
  simpa only [zero_mul, zero_div, zero_sub, one_mul, gT, u] using he

theorem Match.deriv₃z :
    deriv (fun y => A₃ E M y T) z = ε z * q.c.coeff.a₁ / (q.c.p * q.c.n) ^ 2 *
      (1 + z * q.c.w.I₂ / ((1 - z ^ 2) * q.c.N)) := by
  change (gZ q).a₃ = _
  rw [gZ_eq]
  have hN := q.c.N_ne q.positive q.closed
  have hp := q.c.p_pos
  have hn := q.c.n_pos
  have hh := q.section_data.h_pos
  have he : q.c.p * q.c.n * q.c.d ^ 2 * (1 - z ^ 2) = 1 := by
    have hd := q.c.d_pos
    have hz := q.c.z_pos
    have ho := sub_pos.mpr q.c.z_lt_one
    unfold Coordinates.p Coordinates.n
    field_simp
    ring
  simp only [Coordinates.shape, Variation.combination, Coordinates.square,
    Coordinates.kinetic, Coordinates.mixed, mul_one, add_zero]
  field_simp
  linear_combination ε z * q.c.coeff.a₁ * z * q.c.w.I₂ * he

theorem Match.deriv₃T :
    deriv (A₃ E M z) T = (1 - z * q.c.w.I₁ / q.c.N) / (2 * (q.c.p + q.c.n)) := by
  change (gT q).a₃ = _
  rw [gT_eq]
  have hN := q.c.N_ne q.positive q.closed
  have hp := q.c.p_pos
  have hn := q.c.n_pos
  simp only [Coordinates.shape, Variation.combination, Coordinates.square,
    Coordinates.kinetic, Coordinates.mixed, mul_one, zero_add]
  field_simp
  ring

theorem Match.deriv₁z (he : q.c.coeff.a₁ = 0) :
    deriv (fun y => A₁ E M y T) z = -3 * ε z * q.c.coeff.a₃ := by
  have hz := congrArg Variation.a₁ (gZ_eq q)
  rw [he] at hz
  simp only [mul_zero, zero_mul, zero_div, Coordinates.shape, Variation.combination, zero_add] at hz
  change deriv (fun y => A₁ E M y T) z + 3 * ε z * (coeff E M z T).a₃ = 0 at hz
  rw [q.coeff_eq] at hz
  linarith only [hz]

theorem Match.deriv₁T :
    deriv (A₁ E M z) T =
      q.c.p * q.c.n * (3 * z * q.c.w.I₁ / q.c.N - 1) / (2 * (q.c.p + q.c.n)) := by
  have hd := q.c.d_pos
  have hz := q.c.z_pos
  have ho := sub_pos.mpr q.c.z_lt_one
  have hN := q.c.N_ne q.positive q.closed
  have hp := q.c.p_pos
  have hn := q.c.n_pos
  have he : (q.c.n - q.c.p) / (z * q.c.d) = -2 * q.c.p * q.c.n := by
    unfold Coordinates.p Coordinates.n
    field_simp
    ring
  have hm : deriv (A₁ E M z) T = (gT q).a₁ := by
    simp only [gT, Family.g, mul_zero, zero_mul, add_zero]
    rfl
  rw [hm, gT_eq]
  simp only [Coordinates.shape, Variation.combination, Coordinates.square,
    Coordinates.kinetic, Coordinates.mixed, he, zero_mul, zero_add]
  field_simp
  ring

theorem Match.conjugate :
    (q.c.b = q.c.w.b ∧ q.c.N = q.c.w.N) ∨
    (q.c.b = -q.c.w.b ∧ q.c.N = -q.c.w.N) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q.c.mirror with h | h
  · exact Or.inl ⟨h, by simp [Coordinates.N, h, q.c.w.b_pos.ne']⟩
  · exact Or.inr ⟨h, by simp [Coordinates.N, h, q.c.w.b_pos.ne']⟩

theorem Match.positive_integrals : 0 < q.c.w.N ∧ 0 < q.c.w.I₁ ∧ 0 < q.c.w.I₂ ∧
    q.c.w.N < q.c.w.b * q.c.w.I₁ ∧
    4 * q.c.w.a * q.c.w.N < (2 + 3 * q.c.w.r) * q.c.w.b * q.c.w.I₂ := by
  have ha := q.c.admissible q.positive
  have hc := (q.c.closed_iff q.positive).mp q.closed
  obtain ⟨h₀, h₂, _⟩ := q.c.w.integral_inequalities ha hc
  have h₁ := q.c.w.first_gain ha hc
  have hr := q.c.w.r_pos
  have hb := q.c.w.b_pos
  have hh := q.c.w.a_pos
  exact ⟨h₀, pos_of_mul_pos_right (h₀.trans h₁) hb.le,
    pos_of_mul_pos_right (lt_trans (by positivity) h₂) (by positivity), h₁, h₂⟩

theorem Match.pole_signs (he : q.c.coeff.a₁ = 0) :
    0 < deriv (fun y => A₁ E M y T) z ∧ 0 < deriv (A₁ E M z) T := by
  have hz := q.c.z_pos
  have ha := q.c.a₀_pos
  have hd := q.c.d_pos
  have hp := q.c.p_pos
  have hn := q.c.n_pos
  have hu := q.section_data.h_pos
  have hA := q.c.w.a_pos
  have hB := q.c.w.b_pos
  have hR := q.c.w.r_pos
  have hb : q.c.b = 3 * z :=
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_pos ha hd).ne')).symm
  obtain ⟨hb', hN⟩ := q.conjugate.resolve_right (fun h => by linarith only [h.1, hb, hz, hB])
  have h₃ : 0 < q.c.coeff.a₃ := by
    have hf : q.c.coeff.a₃ = q.c.a₀ * q.c.d ^ 3 * z *
        (q.c.w.a + 2 * (1 - z ^ 2) + 3 * q.c.w.r) := by
      simp only [Coordinates.coeff, hb]
      ring
    rw [hf]
    positivity
  obtain ⟨h₀, _, _, h₁, _⟩ := q.positive_integrals
  have hr : 0 < 3 * z * q.c.w.I₁ / q.c.N - 1 := by
    rw [hN, sub_pos, lt_div_iff₀ h₀, one_mul, ← hb, hb']
    exact h₁
  rw [q.deriv₁z he, q.deriv₁T]
  exact ⟨mul_pos (mul_pos_of_neg_of_neg (by norm_num) q.ε_neg) h₃, by positivity⟩

/-- The signs of the two derivatives of a₃ coincide. Reflection
reverses both signs. -/
theorem Match.affine_signs (he : q.c.coeff.a₃ = 0) :
    0 < q.c.coeff.a₁ ∧ 0 < deriv (fun y => A₃ E M y T) z * deriv (A₃ E M z) T := by
  have hz := q.c.z_pos
  have ha := q.c.a₀_pos
  have hd := q.c.d_pos
  have hp := q.c.p_pos
  have hn := q.c.n_pos
  have hu := q.section_data.h_pos
  have hA := q.c.w.a_pos
  have hB := q.c.w.b_pos
  have hR := q.c.w.r_pos
  have hP : q.c.w.a * z + q.c.b * q.c.w.r + (q.c.b - z) * (1 - z ^ 2) = 0 := by
    have hc := (mul_eq_zero.mp he).resolve_left (mul_pos ha (pow_pos hd 3)).ne'
    linarith only [hc]
  have hb : q.c.b < z := by
    by_contra! hu'
    have ht := mul_nonneg (sub_nonneg.mpr hu') hu.le
    linarith only [ht, hP, mul_pos hA hz, mul_pos (hz.trans_le hu') hR]
  have h₁ : 0 < q.c.coeff.a₁ :=
    mul_pos (mul_pos ha hd) (by linarith only [hb, hz])
  have hpre : ε z * q.c.coeff.a₁ / (q.c.p * q.c.n) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos q.ε_neg h₁) (by positivity)
  obtain ⟨hN, hi₁, hi₂, h₃, h₄⟩ := q.positive_integrals
  refine ⟨h₁, ?_⟩
  rw [q.deriv₃z, q.deriv₃T]
  rcases q.conjugate with ⟨hB', hN'⟩ | ⟨hB', hN'⟩
  · rw [hB'] at hb hP
    rw [hN']
    have hh : 1 - z * q.c.w.I₁ / q.c.w.N < 0 := by
      rw [sub_neg, lt_div_iff₀ hN, one_mul]
      exact h₃.trans (mul_lt_mul_of_pos_right hb hi₁)
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hpre (by positivity))
      (div_neg_of_neg_of_pos hh (by positivity))
  · rw [hB'] at hb hP
    rw [hN']
    have hkey : (2 + 3 * q.c.w.r) * q.c.w.b * (1 - z ^ 2) < 4 * q.c.w.a * z := by
      linarith only [hP, mul_pos hz hu, mul_pos hB hu,
        mul_pos (mul_pos hB hR) (pow_pos hz 2), mul_pos hA hz]
    have hlt : (1 - z ^ 2) * q.c.w.N < z * q.c.w.I₂ := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4 * q.c.w.a by positivity)
      linarith only [mul_lt_mul_of_pos_right hkey hi₂, mul_lt_mul_of_pos_right h₄ hu]
    have hh : 1 + z * q.c.w.I₂ / ((1 - z ^ 2) * -q.c.w.N) < 0 := by
      rw [mul_neg, div_neg, ← sub_eq_add_neg, sub_neg, lt_div_iff₀ (mul_pos hu hN), one_mul]
      exact hlt
    have hj : 0 < 1 - z * q.c.w.I₁ / -q.c.w.N := by rw [div_neg, sub_neg_eq_add]; positivity
    exact mul_pos (mul_pos_of_neg_of_neg hpre hh) (div_pos hj (by positivity))

/-- The two coefficient tests determining the boundary of the
physical range of the normalized polynomial. -/
inductive Edge where
  | affine
  | pole

namespace Edge

def A : Edge → ℝ → ℝ → ℝ → ℝ → ℝ
  | .affine => A₃
  | .pole => A₁

def Hit (e : Edge) (E M z T : ℝ) : Prop := Nonempty (Match E M z T) ∧ e.A E M z T = 0

theorem Hit.unique {e : Edge} {U : ℝ} (h : e.Hit E M z T) (k : e.Hit E M z U) : T = U := by
  obtain ⟨⟨p⟩, hp⟩ := h
  obtain ⟨⟨q⟩, hq⟩ := k
  let σ := Chart.sigma E M z
  have hσ := p.section_data.sigma
  have hn : σ ≠ 0 := div_ne_zero p.J_ne p.H_pos.ne'
  have hu := p.c.w.a_pos
  have hv := q.c.w.a_pos
  have he : p.c.w.a = q.c.w.a := by
    cases e with
    | affine =>
      have hP := p.coefficient_signs.2.2.2.mp hp
      have hQ := q.coefficient_signs.2.2.2.mp hq
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · rw [P_eq_scaled hu, mul_eq_zero, or_iff_right hu.ne'] at hP
        rw [P_eq_scaled hv, mul_eq_zero, or_iff_right hv.ne'] at hQ
        exact (scaledP_mono hσ hneg p.c.z_pos p.c.z_lt_one).injOn hu hv (hP.trans hQ.symm)
      · exact (P_mono hσ hpos p.c.z_pos p.c.z_lt_one).injOn hu hv (hP.trans hQ.symm)
    | pole =>
      have hP := p.coefficient_signs.2.1.mp hp
      have hQ := q.coefficient_signs.2.1.mp hq
      rcases lt_or_gt_of_ne hn with hneg | hpos
      · exact (Root.branch_anti hσ hneg).injOn hu hv (hP.trans hQ.symm)
      · exact (Root.branch_mono hσ hpos).injOn hu hv (hP.trans hQ.symm)
  exact p.parameter.2.1.symm.trans ((congrArg (first E M z) he).trans q.parameter.2.1)

theorem Hit.transverse {e : Edge} (h : e.Hit E M z T) :
    0 < deriv (fun y => e.A E M y T) z * deriv (e.A E M z) T := by
  obtain ⟨⟨p⟩, hp⟩ := h
  cases e with
  | affine =>
    apply (p.affine_signs ?_).2
    exact p.coeff_eq ▸ hp
  | pole =>
    have he := p.pole_signs (p.coeff_eq ▸ hp)
    exact mul_pos he.1 he.2

/-- The graph is used only where the coefficient equation has a
solution on the normalized chart. -/
def graph (e : Edge) (x : ℝ × ℝ) : ℝ := by
  classical
  exact if h : ∃ T, e.Hit (Motion.E x.1) (Motion.M x.1) x.2 T then h.choose else 0

variable {t : ℝ} {e : Edge}

theorem Hit.graph_eq (h : e.Hit (Motion.E t) (Motion.M t) z T) : e.graph (t, z) = T := by
  classical
  have he : ∃ U, e.Hit (Motion.E t) (Motion.M t) z U := ⟨T, h⟩
  rw [graph, dif_pos he]
  exact he.choose_spec.unique h

def scalar (e : Edge) (x : Motion.Point) := e.A (Motion.E x.1) (Motion.M x.1) x.2.1 x.2.2

theorem smooth (e : Edge) {x : Motion.Point} (h : Motion.Match x) :
    ContDiffAt ℝ ∞ e.scalar x := by
  cases e with
  | affine => exact (Motion.smooth h).a₃
  | pole => exact (Motion.smooth h).a₁

def coords (x : (ℝ × ℝ) × ℝ) : Motion.Point := (x.1.1, x.1.2, x.2)

/-- Smoothness and local uniqueness of the graphs. -/
theorem Hit.local_graph (h : e.Hit (Motion.E t) (Motion.M t) z T) :
    ContDiffAt ℝ ∞ e.graph (t, z) ∧
      ∀ᶠ x in 𝓝 (t, z), e.Hit (Motion.E x.1) (Motion.M x.1) x.2 (e.graph x) := by
  obtain ⟨p⟩ := h.1
  let x := ((t, z), T)
  let f := e.scalar ∘ coords
  have hf₀ : ContDiffAt ℝ ∞ e.scalar (coords x) := e.smooth p
  have hco : ContDiff ℝ ∞ coords := by unfold coords; fun_prop
  have hf : ContDiffAt ℝ ∞ f x := hf₀.comp x hco.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : deriv (fun y => f ((t, z), y)) T ≠ 0 := right_ne_zero_of_mul h.transverse.ne'
  have hi := Root.second_inv (hf.differentiableAt hn) hd
  let g := hf.implicitFunction hn hi
  have hg : ContDiffAt ℝ ∞ g (t, z) := hf.contDiffAt_implicitFunction hn hi
  have he : g (t, z) = T := hf.implicitFunction_apply_self hn hi
  have hm : Tendsto (fun y => coords (y, g y)) (𝓝 (t, z)) (𝓝 (t, z, T)) := by
    rw [← he]
    exact (hco.continuous.continuousAt.comp (continuousAt_id.prodMk hg.continuousAt)).tendsto
  have hnear : ∀ᶠ y in 𝓝 (t, z), e.Hit (Motion.E y.1) (Motion.M y.1) y.2 (g y) := by
    filter_upwards [hm.eventually (Motion.local_surface (u := (t, z, T)) p).2,
      hf.eventually_apply_implicitFunction hn hi] with y hy hu
    exact ⟨hy, hu.trans h.2⟩
  have hEq : e.graph =ᶠ[𝓝 (t, z)] g := by
    filter_upwards [hnear] with y hy
    exact hy.graph_eq
  refine ⟨hg.congr_of_eventuallyEq hEq, ?_⟩
  filter_upwards [hnear, hEq] with y hy he
  rwa [he]

/-- Section derivative along a boundary graph. -/
theorem Hit.deriv_neg (h : e.Hit (Motion.E t) (Motion.M t) z T) :
    deriv (fun y => e.graph (t, y)) z < 0 := by
  let L := fderiv ℝ e.scalar (t, z, T)
  obtain ⟨q⟩ := h.1
  have hs : HasFDerivAt e.scalar L (t, z, T) :=
    ((e.smooth (x := (t, z, T)) q).differentiableAt (by simp)).hasFDerivAt
  have hz := hs.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T)))
  have hT := hs.comp_hasDerivAt T
    ((hasDerivAt_const T t).prodMk ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T)))
  change HasDerivAt (fun y => e.A (Motion.E t) (Motion.M t) y T) (L (0, 1, 0)) z at hz
  change HasDerivAt (e.A (Motion.E t) (Motion.M t) z) (L (0, 0, 1)) T at hT
  have hp := h.transverse
  rw [hz.deriv, hT.deriv] at hp
  let g := fun y => e.graph (t, y)
  have hv := (hasDerivAt_const z t).prodMk (hasDerivAt_id' z)
  have hg : DifferentiableAt ℝ g z :=
    ((h.local_graph.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z hv).differentiableAt
  have he : (fun y => e.scalar (t, y, g y)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hv.continuousAt.eventually h.local_graph.2] with y hy
    exact hy.2
  rw [← show g z = T from h.graph_eq] at hs
  have hd := hs.comp_hasDerivAt z
    ((hasDerivAt_const z t).prodMk ((hasDerivAt_id' z).prodMk hg.hasDerivAt))
  have hh := hd.unique ((hasDerivAt_const z 0).congr_of_eventuallyEq he)
  have hj : ((0, 1, deriv g z) : Motion.Point) = (0, 1, 0) + deriv g z • ((0, 0, 1) : Motion.Point) := by
    ext <;> simp
  rw [hj, map_add, map_smul, smul_eq_mul] at hh
  change deriv g z < 0
  by_contra! hn
  linarith only [hp, congrArg (fun x : ℝ => x * L (0, 0, 1)) hh,
    mul_nonneg hn (sq_nonneg (L (0, 0, 1)))]

theorem ordinary_affine (p : Ordinary E M z) : affine.Hit E M z p.Ta :=
  ⟨(p.range.mpr ⟨p.order.le, le_rfl⟩).1.exists_match, p.affine_eq⟩

theorem ordinary_pole (p : Ordinary E M z) : pole.Hit E M z p.Tb :=
  ⟨(p.range.mpr ⟨le_rfl, p.order.le⟩).1.exists_match, p.pole_eq⟩

theorem reflected_affine (p : Reflected E M z) : affine.Hit E M z p.Ta :=
  ⟨(p.range.mpr ⟨le_rfl, p.order⟩).1.exists_match, p.affine_eq⟩

def G (e : Edge) (p : ℝ × ℝ) := Motion.response (p.1, p.2, e.graph p)

theorem Hit.response_smooth (h : e.Hit (Motion.E t) (Motion.M t) z T) :
    ContDiffAt ℝ ∞ e.G (t, z) := by
  obtain ⟨q⟩ := h.1
  have hs := Motion.response_smooth (u := (t, z, T)) q
  rw [← h.graph_eq] at hs
  exact hs.comp (t, z) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk h.local_graph.1))

/-- The fixed-model tangent lies on the graph a₃=0 and transports
its response by the two scalar equations of §3.2. -/
theorem affine_transport (h : affine.Hit (Motion.E t) (Motion.M t) z T) :
    fderiv ℝ affine.graph (t, z) (1, Motion.velocity (t, z, T)) = T / (2 * z) - Response.B t z ∧
    fderiv ℝ affine.G (t, z) (1, Motion.velocity (t, z, T)) = affine.G (t, z) / z + Response.C t z := by
  obtain ⟨p⟩ := h.1
  let q : Motion.Match (t, z, T) := p
  have ha : q.c.coeff.a₃ = 0 := p.coeff_eq ▸ h.2
  have hr := (p.affine_signs ha).1
  let x := Motion.velocity (t, z, T)
  let y := T / (2 * z) - Response.B t z
  let L := fderiv ℝ affine.scalar (t, z, T)
  have hL : HasFDerivAt affine.scalar L (t, z, T) :=
    ((affine.smooth q).differentiableAt (by simp)).hasFDerivAt
  have hy : L (1, x, y) = 0 := Motion.affine_tangent q hr.ne' ha
  have hne : L (0, 0, 1) ≠ 0 := by
    have ht := hL.comp_hasDerivAt T
      ((hasDerivAt_const T t).prodMk ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T)))
    change HasDerivAt (affine.A (Motion.E t) (Motion.M t) z) (L (0, 0, 1)) T at ht
    rw [← ht.deriv]
    exact right_ne_zero_of_mul h.transverse.ne'
  let X := fun s => z + x * (s - t)
  let v := fun s => (s, X s)
  let Y := affine.graph ∘ v
  let V := Motion.path X Y
  let η := fderiv ℝ affine.graph (t, z) (1, x)
  have hx : HasDerivAt X x t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const t).const_mul x).const_add z)
  have hv : HasDerivAt v (1, x) t := (hasDerivAt_id' t).prodMk hx
  have hv₀ : v t = (t, z) := by simp [v, X]
  have hV₀ : V t = (t, z, T) := by simp [V, Motion.path, X, Y, hv₀, h.graph_eq]
  have hY : HasDerivAt Y η t := by
    have hg := (h.local_graph.1.differentiableAt (by simp)).hasFDerivAt
    rw [← hv₀] at hg
    simpa only [hv₀] using hg.comp_hasDerivAt t hv
  have hV : HasDerivAt V (1, x, η) t := (hasDerivAt_id' t).prodMk (hx.prodMk hY)
  have hzero : affine.scalar ∘ V =ᶠ[𝓝 t] fun _ => 0 := by
    have he := h.local_graph.2
    rw [← hv₀] at he
    filter_upwards [hv.continuousAt.eventually he] with s hs
    exact hs.2
  have h₀ : L (1, x, η) = 0 := by
    rw [← hV₀] at hL
    exact (hL.comp_hasDerivAt t hV).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq hzero)
  have he : η = y := by
    have hj : ((1, x, η) : Motion.Point) = (1, x, y) + (η - y) • ((0, 0, 1) : Motion.Point) := by
      ext <;> simp
    rw [hj, map_add, map_smul, smul_eq_mul, hy, zero_add, mul_eq_zero] at h₀
    exact sub_eq_zero.mp (h₀.resolve_right hne)
  refine ⟨he, ?_⟩
  have hG := (h.response_smooth.differentiableAt (by simp)).hasFDerivAt
  have hF := ((Motion.response_smooth q).differentiableAt (by simp)).hasFDerivAt
  rw [← hv₀] at hG
  rw [← hV₀] at hF
  have hd := (hG.comp_hasDerivAt t hv).unique (hF.comp_hasDerivAt t hV)
  rw [hv₀, hV₀, he, Motion.differential q, Motion.regular_rate q x hr.ne'] at hd
  simpa only [x, G, h.graph_eq, sub_self, mul_zero, add_zero] using hd

end Edge
end FourCycles.Cubic.Closure.Chart
