module

public import FourCycles.CubicEdges
public import FourCycles.CubicQuadratic

@[expose] public section

/-!
# Identifying the affine response and its trigonometric parameter

The normalization gives opposite endpoint speeds of different
magnitudes. For the quadratic section polynomial the affine
parameter b in §4.1 is minus its polarization at these speeds.
Here b is distinct from the closure parameter of §4.2.
-/

noncomputable section

namespace FourCycles.Cubic.Affine

open Set Filter
open scoped Topology ContDiff
open Closure (Coordinates Variation Quadratic)
open Closure.Chart (Edge)

abbrev Hit (t z T : ℝ) := Edge.affine.Hit (Closure.Motion.E t) (Closure.Motion.M t) z T
abbrev Point (t z T : ℝ) := Closure.Motion.Match (t, z, T)

def code (t z : ℝ) := (Real.sinh (t / 2) - (1 - z ^ 2) * Edge.affine.graph (t, z) / (8 * z)) / z -
  Real.cosh (t / 2)

variable {t z T : ℝ}

private theorem quad_value (q : Point t z T) (ha : q.c.coeff.a₃ = 0) (v : ℝ) :
    q.c.f v = q.c.a₀ + q.c.coeff.a₁ * v + q.c.coeff.a₂ * v ^ 2 := by
  rw [← q.c.coeff_value]
  simp only [Variation.value, show q.c.coeff.res = 0 from rfl, show q.c.coeff.a₀ = q.c.a₀ from rfl,
    ha, zero_div, zero_add, zero_mul, add_zero]

def quad (q : Point t z T) (ha : q.c.coeff.a₃ = 0) : Quadratic where
  A := q.c.a₀
  B := q.c.coeff.a₁
  C := q.c.coeff.a₂
  p := q.c.p
  n := q.c.n
  hp := q.c.p_pos
  hn := q.c.n_pos
  positive := by intro v hv; rw [← quad_value q ha]; exact q.positive v hv
  closed := by simp only [← quad_value q ha]; exact q.closed
  prod := by
    rw [← quad_value q ha, ← quad_value q ha, q.c.end_values.1, q.c.end_values.2, q.launch, q.terminal]
    unfold Closure.Motion.E Closure.Motion.M
    rw [neg_div, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]

theorem quad_ends (q : Point t z T) (ha : q.c.coeff.a₃ = 0) :
    (quad q ha).E = Real.exp (t / 2) ∧ (quad q ha).M = Real.exp (-t / 2) := by
  simp only [Quadratic.E, Quadratic.M, Quadratic.f, quad, ← quad_value q ha,
    q.c.end_values.1, q.c.end_values.2, q.launch, q.terminal]
  exact ⟨rfl, rfl⟩

theorem coeff_one (q : Point t z T) (ha : q.c.coeff.a₃ = 0) :
    q.c.coeff.a₁ = q.c.μ * T := by
  have he : q.c.coeff.a₁ = q.c.μ * q.c.T := by
    simp only [Coordinates.T, Variation.D, ha, show q.c.coeff.res = 0 from rfl, neg_zero, zero_div,
      zero_add, mul_zero, zero_mul, add_zero, div_neg]
    obtain ⟨hl, hr, _⟩ := q.c.mu_ratios
    linear_combination -q.c.coeff.a₁ * hl - q.c.coeff.a₁ * hr
  simpa only [q.first] using he

theorem coeff_two (q : Point t z T) (ha : q.c.coeff.a₃ = 0) :
    q.c.coeff.a₂ = q.c.E - q.c.M - T * q.c.α := by
  obtain ⟨hl, hr⟩ := q.c.end_values
  rw [quad_value q ha, coeff_one q ha, q.c.mu_eq] at hl hr
  linear_combination hl - hr - (q.c.coeff.a₂ + q.c.α * T) * q.c.normalized_energy.1

theorem affine_G (q : Point t z T) (ha : q.c.coeff.a₃ = 0) :
    q.c.G = T * (T / (2 * z) - J t z) := by
  have hz := q.c.z_pos
  obtain ⟨hl, hr, h₃, h₄, _⟩ := q.c.mu_ratios
  have he : q.c.G = -T * (q.c.E * (q.c.μ / q.c.p ^ 3) + q.c.M * (q.c.μ / q.c.n ^ 3)) -
      T / 2 * (T * (q.c.μ / q.c.p - q.c.μ / q.c.n) + 4 * q.c.coeff.a₂) := by
    have hd : q.c.coeff.D q.c.p - q.c.coeff.D (-q.c.n) = T := q.first
    have hsq : q.c.coeff.D q.c.p ^ 2 - q.c.coeff.D (-q.c.n) ^ 2 =
        T * (q.c.coeff.D q.c.p + q.c.coeff.D (-q.c.n)) := by
      linear_combination (q.c.coeff.D q.c.p + q.c.coeff.D (-q.c.n)) * hd
    rw [Coordinates.G, hsq]
    simp only [Variation.D, Variation.DD, show q.c.coeff.res = 0 from rfl, ha,
      coeff_one q ha, show (-q.c.n) ^ 3 = -(q.c.n ^ 3) by ring, div_neg]
    ring
  have hi : z + 4 * q.c.α = 1 / z := by
    rw [q.c.alpha_eq]
    change z + 4 * ((1 - z ^ 2) / (4 * z)) = _
    field_simp
    ring
  rw [he, coeff_two q ha, hl, hr, h₃, h₄, q.launch, q.terminal]
  generalize q.c.α = e at hi ⊢
  unfold Closure.Motion.E Closure.Motion.M J Response.B
  dsimp only
  rw [neg_div, Real.exp_neg]
  linear_combination T ^ 2 / 2 * hi

theorem code_first (hz : 0 < z) (hu : z < 1) : first t (code t) z = Edge.affine.graph (t, z) := by
  have hi : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  unfold first distance code
  field_simp
  ring

theorem code_distance (q : Point t z T) (ha : q.c.coeff.a₃ = 0) (h : Hit t z T) :
    distance t (code t) z = (quad q ha).B * (q.c.p + q.c.n) / 2 := by
  have hu : q.c.μ * (q.c.p + q.c.n) = q.c.α := by
    rw [q.c.mu_eq]
    linear_combination q.c.α * q.c.normalized_energy.1
  change distance t (code t) z = q.c.coeff.a₁ * (q.c.p + q.c.n) / 2
  rw [coeff_one q ha, mul_comm q.c.μ T, mul_assoc, hu, q.c.alpha_eq]
  have hz := q.c.z_pos
  rw [distance, code, h.graph_eq]
  field_simp
  ring

theorem code_polar (q : Point t z T) (ha : q.c.coeff.a₃ = 0) (h : Hit t z T) :
    code t z = -(quad q ha).polar := by
  let v := quad q ha
  have hz : 0 < z := q.c.z_pos
  have he : z * (v.p + v.n) = v.p - v.n := by
    change z * (q.c.p + q.c.n) = q.c.p - q.c.n
    have hd := q.c.d_pos
    have ho : 0 < 1 - z := sub_pos.mpr q.c.z_lt_one
    unfold Coordinates.p Coordinates.n
    field_simp
    ring
  have hD := code_distance q ha h
  change Real.sinh (t / 2) - z * (Real.cosh (t / 2) + code t z) = v.B * (v.p + v.n) / 2 at hD
  have h₁ : Real.exp (t / 2) = v.E := (quad_ends q ha).1.symm
  have h₂ : Real.exp (-(t / 2)) = v.M := by rw [← neg_div]; exact (quad_ends q ha).2.symm
  rw [Real.sinh_eq, Real.cosh_eq, h₁, h₂] at hD
  change code t z = -v.polar
  apply mul_left_cancel₀ hz.ne'
  unfold Quadratic.E Quadratic.M Quadratic.f at hD
  unfold Quadratic.polar
  linear_combination -hD - v.C * (v.p + v.n) / 2 * he

theorem code_data (h : Hit t z T) :
    0 < z ∧ z < 1 ∧ code t z < 1 ∧ 0 < distance t (code t) z ∧
    first t (code t) z = T ∧ second t (code t) z = Edge.affine.G (t, z) := by
  obtain ⟨p⟩ := h.1
  let q : Point t z T := p
  have ha : q.c.coeff.a₃ = 0 := p.coeff_eq ▸ h.2
  have hB := (p.affine_signs ha).1
  have hT := (code_first (t := t) p.c.z_pos p.c.z_lt_one).trans h.graph_eq
  refine ⟨p.c.z_pos, p.c.z_lt_one, ?_, ?_, hT, ?_⟩
  · rw [code_polar q ha h]
    linarith only [(quad q ha).polar_lower]
  · rw [code_distance q ha h]
    exact div_pos (mul_pos hB (add_pos p.c.p_pos p.c.n_pos)) (by norm_num)
  · rw [second, hT, ← affine_G q ha, Edge.G, h.graph_eq]
    exact p.response_eq.symm

theorem code_near (h : Hit t z T) :
    first t (code t) =ᶠ[𝓝 z] (fun y => Edge.affine.graph (t, y)) ∧
    second t (code t) =ᶠ[𝓝 z] (fun y => Edge.affine.G (t, y)) := by
  have he := (continuousAt_const.prodMk continuousAt_id).eventually h.local_graph.2
  exact ⟨he.mono (fun _ hp => (code_data hp).2.2.2.2.1), he.mono (fun _ hp => (code_data hp).2.2.2.2.2)⟩

theorem code_smooth (h : Hit t z T) : DifferentiableAt ℝ (code t) z := by
  have hz := (code_data h).1
  have hd := h.local_graph.1.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (fun y => Edge.affine.graph (t, y)) z :=
    hd.comp z ((differentiableAt_const t).prodMk differentiableAt_id)
  unfold code
  fun_prop (disch := positivity)

def phase (t z : ℝ) := t * Real.sqrt (1 - code t z ^ 2) / (2 * distance t (code t) z)

theorem angle_eq (h : Hit t z T) (hl : -1 < code t z) :
    0 < phase t z ∧ phase t z < Real.pi ∧ code t z = -Real.cos (phase t z) ∧
      distance t (code t) z = t / 2 * Real.sin (phase t z) / phase t z := by
  obtain ⟨p⟩ := h.1
  let q : Point t z T := p
  have ha : q.c.coeff.a₃ = 0 := p.coeff_eq ▸ h.2
  let v := quad q ha
  have hb : code t z = -v.polar := code_polar q ha h
  have hd : 0 < v.Δ := v.delta_pos (by linarith only [hb, hl])
  have hB : 0 < v.B := (p.affine_signs ha).1
  have hp := v.hp
  have hn := v.hn
  have hD : distance t (code t) z = v.B * (v.p + v.n) / 2 := code_distance q ha h
  have ht : t * Real.sqrt v.Δ = v.B * v.angle := by
    have hu := v.phase hd
    have h₁ : v.E = Real.exp (t / 2) := (quad_ends q ha).1
    have h₂ : v.M = Real.exp (-t / 2) := (quad_ends q ha).2
    rw [h₁, h₂, Real.log_exp, Real.log_exp] at hu
    linarith only [hu]
  have he : phase t z = v.angle := by
    rw [phase, hb, neg_sq, v.det, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (add_pos hp hn).le, hD]
    field_simp
    linarith only [ht]
  obtain ⟨hu, hv⟩ := v.angle_bounds hd
  obtain ⟨hc, hs⟩ := v.trig hd
  rw [he]
  refine ⟨hu, hv, hb.trans (congrArg Neg.neg hc.symm), ?_⟩
  rw [hD, hs]
  field_simp
  linarith only [ht]

/-- The trigonometric input of Lemma 4.1 follows from quadratic
closure on the part of the graph where b > −1. -/
theorem trig_of_hit (h : Hit t z T) (hl : -1 < code t z) : Trig t (code t) z := by
  have hd := code_smooth h
  have hc := code_data h
  have hp := (distance_deriv (t := t) hd).differentiableAt
  have hs : 0 < 1 - code t z ^ 2 := by nlinarith only [hl, hc.2.2.1]
  have hD := hc.2.2.2.1
  have hφ : DifferentiableAt ℝ (phase t) z := by
    unfold phase
    exact (differentiableAt_const _ |>.mul
      (((differentiableAt_const _).sub (hd.pow 2)).sqrt hs.ne')).div
        ((differentiableAt_const _).mul hp) (by positivity)
  have hnear := (continuousAt_const.prodMk continuousAt_id).eventually h.local_graph.2
  have hn := continuousAt_const.eventually_lt hd.continuousAt hl
  obtain ⟨hu, hv, _⟩ := angle_eq h hl
  refine ⟨phase t, hφ, hu, hv, ?_, ?_⟩
  · filter_upwards [hnear, hn] with y hy h₁
    exact (angle_eq hy h₁).2.2.1
  · filter_upwards [hnear, hn] with y hy h₁
    exact (angle_eq hy h₁).2.2.2

/-- On the affine edge the ratio of section speeds is strictly
below exp(t/2). -/
theorem speed_gap (h : Hit t z T) : ratio z < Real.exp (t / 2) := by
  obtain ⟨p⟩ := h.1
  let E := Closure.Motion.E t
  let M := Closure.Motion.M t
  let H := Closure.Chart.H E M z
  let J := Closure.Chart.J E M z
  let σ := Closure.Chart.sigma E M z
  have he : Closure.Chart.P σ z p.c.w.a = 0 := p.coefficient_signs.2.2.2.mp h.2
  have hs : 0 < σ + z := by
    by_contra! hn
    have hneg : σ < 0 := by linarith only [hn, p.c.z_pos]
    have hb := Closure.Chart.branch_negative p.section_data.sigma hneg p.c.w.a_pos
    unfold Closure.Chart.P at he
    have hB : Closure.Root.branch σ p.c.w.a - z < 0 := sub_neg.mpr (hb.trans p.c.z_pos)
    linarith only [he, mul_nonpos_of_nonneg_of_nonpos p.c.w.a_pos.le hn,
      mul_neg_of_neg_of_pos hB p.section_data.h_pos]
  have hH : 0 < H := p.H_pos
  have hE := Real.exp_pos (t / 2)
  have hm : E * M = 1 := by
    unfold E M Closure.Motion.E Closure.Motion.M
    rw [neg_div, Real.exp_neg, mul_inv_cancel₀ hE.ne']
  have hz := p.c.z_pos
  have hu := sub_pos.mpr p.c.z_lt_one
  have hh := p.section_data.h_pos
  have ht : 0 < J + z * H := by
    have hd : σ * H = J := div_mul_cancel₀ _ hH.ne'
    linarith only [mul_pos hs hH, hd]
  have hv : M * (1 + z) ^ 2 < E * (1 - z) ^ 2 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    unfold J H Closure.Chart.J Closure.Chart.H at ht
    linarith only [ht]
  apply (div_lt_iff₀ hu).mpr
  change 1 + z < E * (1 - z)
  change 0 < E at hE
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  linarith only [mul_lt_mul_of_pos_left hv hE, congrArg (fun y => y * (1 + z) ^ 2) hm]

private theorem path_deriv {F : ℝ × ℝ → ℝ} {X : ℝ → ℝ} {w q : ℝ}
    (hF : DifferentiableAt ℝ F (t, z)) (hx : DifferentiableAt ℝ X t) (h₀ : X t = z)
    (hW : fderiv ℝ F (t, z) (1, w) = q) :
    HasDerivAt (fun y => F (y, X y))
      (q + deriv (fun y => F (t, y)) z * (deriv X t - w)) t := by
  have hd := hF.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z))
  change HasDerivAt (fun y => F (t, y)) (fderiv ℝ F (t, z) (0, 1)) z at hd
  have he : ((1, deriv X t) : ℝ × ℝ) = (1, w) + (deriv X t - w) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hm : HasFDerivAt F (fderiv ℝ F (t, z)) (t, X t) := by rw [h₀]; exact hF.hasFDerivAt
  apply (hm.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hx.hasDerivAt)).congr_deriv
  rw [he, map_add, map_smul, smul_eq_mul, hW, hd.deriv, mul_comm]

theorem along {X : ℝ → ℝ} (h : Hit t z T) (hx : DifferentiableAt ℝ X t) (h₀ : X t = z) :
    let v := deriv X t - Closure.Motion.velocity (t, z, T)
    HasDerivAt (fun y => Edge.affine.graph (y, X y))
      (T / (2 * z) - Response.B t z + deriv (first t (code t)) z * v) t ∧
    HasDerivAt (fun y => Edge.affine.G (y, X y))
      (Edge.affine.G (t, z) / z + Response.C t z + deriv (second t (code t)) z * v) t := by
  obtain ⟨h₁, h₂⟩ := Edge.affine_transport h
  rw [(code_near h).1.deriv_eq, (code_near h).2.deriv_eq]
  exact ⟨path_deriv (h.local_graph.1.differentiableAt (by simp)) hx h₀ h₁,
    path_deriv (h.response_smooth.differentiableAt (by simp)) hx h₀ h₂⟩

def slope (t z : ℝ) := deriv (second t (code t)) z / deriv (first t (code t)) z

theorem first_neg (h : Hit t z T) : deriv (first t (code t)) z < 0 := by
  rw [(code_near h).1.deriv_eq]
  exact h.deriv_neg

private theorem section_coords (h : Hit t z T) :
    ∃ u f, 1 < u ∧ 1 < f ∧ Quarter.z u = z ∧ Real.exp (t / 2) = f * u := by
  obtain ⟨hz, hz', _⟩ := code_data h
  obtain ⟨hu, he⟩ := ratio_bounds hz hz'
  have hp := zero_lt_one.trans hu
  exact ⟨ratio z, Real.exp (t / 2) / ratio z, hu, (one_lt_div hp).mpr (speed_gap h),
    he, (div_mul_cancel₀ _ hp.ne').symm⟩

/-- Lemma 4.1 for the affine graph of the normalized polynomial chart.
All slope, monotonicity and trigonometric inputs have been derived. -/
theorem bracket_of_hit {v : ℝ} (h : Hit t z T) (hv : 0 < v) (hv' : v < 1) :
    0 < bracket t v z T (Edge.affine.G (t, z)) (slope t z) := by
  obtain ⟨u, f, hu, hf, rfl, he⟩ := section_coords h
  obtain ⟨hw, hvw⟩ := ratio_bounds hv hv'
  obtain ⟨_, _, hb, _, h₁, h₂⟩ := code_data h
  have hpos : -1 < b₁ u f := by
    have ht : 0 < b₁ u f := by unfold b₁; positivity
    linarith only [ht]
  have hp := graph_bracket_pos hu hw hf he (code_smooth h) hb (first_neg h)
    (fun ht => trig_of_hit h (hpos.trans ht))
  rw [hvw, h₁, h₂] at hp
  exact hp

theorem second_neg (h : Hit t z T) (hz : z ≤ zStar t) (hT : TStar t ≤ T) :
    deriv (second t (code t)) z < 0 := by
  obtain ⟨u, f, hu, hf, rfl, he⟩ := section_coords h
  obtain ⟨_, _, hb, _, h₁, _⟩ := code_data h
  exact second_deriv_neg hu hf he hz hb (code_smooth h) (first_neg h) (h₁.symm ▸ hT)

end FourCycles.Cubic.Affine
