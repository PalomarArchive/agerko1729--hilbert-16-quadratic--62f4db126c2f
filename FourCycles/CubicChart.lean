module

public import FourCycles.CubicRootSmooth
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# The local smooth comparison surface

At fixed duration the two positive endpoint values are E and M.
The three quantities H, J and K below are fixed by z and T. They
are the coefficients a, σa and b multiplied by the common scale
`A = a₀`. The scalar closure equation determines at most one A.
At a nonneutral solution its derivative in A is nonzero. This
gives a local smooth family and the derivatives of its response.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Chart

open Set Filter
open scoped Topology ContDiff

def d (z : ℝ) := 2 * Real.sqrt z / (1 - z ^ 2)
def H (E M z : ℝ) := (E * (1 - z) ^ 3 + M * (1 + z) ^ 3) / 2
def J (E M z : ℝ) := (E * (1 - z) ^ 3 - M * (1 + z) ^ 3) / 2
def K (E M z T : ℝ) :=
  (T * (1 - z ^ 2) ^ 3 - 24 * z * (J E M z + z * H E M z)) / (16 * z * (1 - z ^ 2))

variable {E M z T A : ℝ}

theorem scale_pos (hz : 0 < z) (hz' : z < 1) : 0 < d z := by
  have h : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  unfold d
  positivity

theorem scale (hz : 0 < z) (hz' : z < 1) : d z ^ 2 * (1 - z ^ 2) ^ 2 = 4 * z := by
  have h : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  unfold d
  field_simp
  linarith only [Real.sq_sqrt hz.le]

theorem coord_scale (c : Coordinates z) : c.d = d z := by
  have h : 0 < 1 - z ^ 2 := by nlinarith only [c.z_pos, c.z_lt_one]
  have he : c.d ^ 2 = d z ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h.ne')
    rw [c.normalized, scale c.z_pos c.z_lt_one]
  nlinarith only [he, c.d_pos, scale_pos c.z_pos c.z_lt_one]

theorem coord_end (c : Coordinates z) :
    H c.E c.M z = c.a₀ * c.w.a ∧ J c.E c.M z = c.a₀ * c.b * c.w.r := by
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  unfold H J Coordinates.E Coordinates.M
  constructor <;> field_simp <;> ring

/-- The first variation (4.13). -/
theorem coord_first (c : Coordinates z) :
    c.T = 8 * z * c.a₀ / (1 - z ^ 2) ^ 3 *
      (3 * (c.b * c.w.r + z * c.w.a) + 2 * c.b * (1 - z ^ 2)) := by
  have hz := c.z_pos
  have hd := c.d_pos
  have ho := sub_pos.mpr c.z_lt_one
  have h : 0 < 1 - z ^ 2 := by nlinarith only [hz, ho]
  have he : c.T = 2 * c.a₀ * c.d ^ 2 / (1 - z ^ 2) *
      (3 * (c.b * c.w.r + z * c.w.a) + 2 * c.b * (1 - z ^ 2)) := by
    unfold Coordinates.T Variation.D Coordinates.coeff Coordinates.p Coordinates.n
    field_simp
    ring
  rw [he, (eq_div_iff (pow_ne_zero 2 h.ne')).mpr c.normalized]
  field_simp
  ring

theorem coord_K (c : Coordinates z) : K c.E c.M z c.T = c.a₀ * c.b := by
  have hz := c.z_pos
  have h : 0 < 1 - z ^ 2 := by nlinarith only [hz, c.z_lt_one]
  rw [K, (coord_end c).1, (coord_end c).2, coord_first]
  field_simp
  ring

theorem J_bound (hE : 0 < E) (hM : 0 < M) (hz : 0 < z) (hz' : z < 1) :
    |J E M z| < H E M z := by
  have h₁ := mul_pos hE (pow_pos (sub_pos.mpr hz') 3)
  have h₂ := mul_pos hM (pow_pos (add_pos zero_lt_one hz) 3)
  unfold J H
  rw [abs_lt]
  constructor <;> linarith only [h₁, h₂]

/-- A normalized closed polynomial with prescribed endpoint data. -/
structure Match (E M z T : ℝ) where
  c : Coordinates z
  positive : c.Positive
  closed : c.Closed
  launch : c.E = E
  terminal : c.M = M
  first : c.T = T

theorem Match.E_pos (q : Match E M z T) : 0 < E := by
  rw [← q.launch, ← q.c.end_values.1]
  exact q.positive _ ⟨(neg_nonpos.mpr q.c.n_pos.le).trans q.c.p_pos.le, le_rfl⟩

theorem Match.M_pos (q : Match E M z T) : 0 < M := by
  rw [← q.terminal, ← q.c.end_values.2]
  exact q.positive _ ⟨le_rfl, (neg_nonpos.mpr q.c.n_pos.le).trans q.c.p_pos.le⟩

theorem Match.data (q : Match E M z T) :
    H E M z = q.c.a₀ * q.c.w.a ∧ J E M z = q.c.a₀ * q.c.b * q.c.w.r ∧
      K E M z T = q.c.a₀ * q.c.b := by
  have h := coord_end q.c
  have hk := coord_K q.c
  rw [q.launch, q.terminal] at h hk
  rw [q.first] at hk
  exact ⟨h.1, h.2, hk⟩

theorem Match.J_ne (q : Match E M z T) : J E M z ≠ 0 := by
  rw [q.data.2.1]
  exact mul_ne_zero (mul_ne_zero q.c.a₀_pos.ne' q.c.b_ne) q.c.w.r_pos.ne'

theorem Match.H_pos (q : Match E M z T) : 0 < H E M z := by
  rw [q.data.1]
  exact mul_pos q.c.a₀_pos q.c.w.a_pos

theorem Match.sigma (q : Match E M z T) : |J E M z / H E M z| < 1 := by
  rw [abs_div, abs_of_pos q.H_pos, div_lt_one q.H_pos]
  exact J_bound q.E_pos q.M_pos q.c.z_pos q.c.z_lt_one

theorem Match.ratio (q : Match E M z T) :
    Root.ratio (J E M z / H E M z) q.c.w.a = K E M z T / H E M z := by
  have h := (Root.coordinates_iff q.c).mpr ⟨q.positive, q.closed⟩
  have hm : |q.c.b * q.c.w.r| < q.c.w.a := by
    have hh := J_bound q.E_pos q.M_pos q.c.z_pos q.c.z_lt_one
    rw [q.data.1, q.data.2.1, mul_assoc, abs_mul, abs_of_pos q.c.a₀_pos,
      mul_lt_mul_iff_right₀ q.c.a₀_pos] at hh
    exact hh
  have hu : J E M z / H E M z * q.c.w.a = q.c.b * q.c.w.r := by
    rw [q.data.1, q.data.2.1]
    field_simp [q.c.w.a_pos.ne', q.c.a₀_pos.ne']
  rw [Root.ratio, Root.branch, hu, (Root.solves hm).unique h, q.data.1, q.data.2.2]
  field_simp [q.c.a₀_pos.ne', q.c.w.a_pos.ne']

theorem Match.scale_unique (q r : Match E M z T) : q.c.a₀ = r.c.a₀ := by
  have he := Root.ratio_injective q.sigma (div_ne_zero q.J_ne q.H_pos.ne')
    q.c.w.a_pos r.c.w.a_pos (q.ratio.trans r.ratio.symm)
  have hh := q.data.1.symm.trans r.data.1
  rw [he] at hh
  exact mul_right_cancel₀ r.c.w.a_pos.ne' hh

def params (E M : ℝ) (q : Root.Param) : Root.Param :=
  ((H E M q.1.1 / q.2, J E M q.1.1 / q.2), K E M q.1.1 q.1.2 / q.2)
def closure (E M : ℝ) := Root.equation ∘ params E M

theorem Match.params_eq (q : Match E M z T) :
    params E M ((z, T), q.c.a₀) = ((q.c.w.a, q.c.b * q.c.w.r), q.c.b) := by
  simp only [params, q.data.1, q.data.2.1, q.data.2.2]
  ext <;> dsimp <;> field_simp [q.c.a₀_pos.ne']

theorem to_match (hE : 0 < E) (hM : 0 < M) (hz : 0 < z) (hz' : z < 1) (hA : 0 < A)
    (hj : J E M z ≠ 0)
    (h : Root.Solves (H E M z / A) (J E M z / A) (K E M z T / A)) :
    ∃ q : Match E M z T, q.c.a₀ = A := by
  have hm : |J E M z / A| < H E M z / A := by
    rw [abs_div, abs_of_pos hA, div_lt_div_iff_of_pos_right hA]
    exact J_bound hE hM hz hz'
  have hm' := div_ne_zero hj hA.ne'
  let c := Root.coordinates hm hm' hz hz' hA (scale_pos hz hz') (scale hz hz')
  obtain ⟨he, hp, hc⟩ := Root.coordinates_solves hm hm' hz hz' hA (scale_pos hz hz') (scale hz hz')
  change c.b * c.w.r = J E M z / A at he
  have ha : c.a₀ = A := rfl
  have hb : c.b = K E M z T / A := (Root.solves hm).unique h
  have ha' : c.w.a = H E M z / A := rfl
  have ho := sub_pos.mpr hz'
  have hi : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  have hl : c.E = E := by
    rw [Coordinates.E, he, ha', ha]
    unfold H J
    field_simp
    ring
  have hr : c.M = M := by
    rw [Coordinates.M, he, ha', ha]
    unfold H J
    field_simp
    ring
  have ht : c.T = T := by
    rw [coord_first, he, ha', hb, ha]
    unfold K
    field_simp
    ring
  exact ⟨⟨c, hp, hc, hl, hr, ht⟩, ha⟩

theorem params_smooth (hz : 0 < z) (hz' : z < 1) (hA : 0 < A) :
    ContDiffAt ℝ ∞ (params E M) ((z, T), A) := by
  have hi : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  unfold params K H J
  fun_prop (disch := positivity)

theorem Match.transverse (q : Match E M z T) :
    HasDerivAt (fun x => closure E M ((z, T), x)) (-(2 * q.c.N) / q.c.a₀) q.c.a₀ := by
  let c := q.c
  have hd := Root.ray_F c q.positive q.closed
  let v := fun x : ℝ => c.a₀ / x
  have hv : HasDerivAt v (-1 / c.a₀) c.a₀ := by
    apply ((hasDerivAt_const c.a₀ c.a₀).fun_div (hasDerivAt_id' c.a₀) c.a₀_pos.ne').congr_deriv
    field_simp [c.a₀_pos.ne']
    ring
  have hs : v c.a₀ = 1 := div_self c.a₀_pos.ne'
  rw [← hs] at hd
  have he : (fun x => closure E M ((z, T), x)) =
      (Root.equation ∘ Root.ray ((c.w.a, c.b * c.w.r), c.b)) ∘ v := by
    funext x
    unfold closure
    simp only [Function.comp_apply, params, Root.ray, v, c, q.data.1, q.data.2.1, q.data.2.2]
    congr 1
    ext <;> dsimp <;> ring
  rw [he]
  apply (hd.comp c.a₀ hv).congr_deriv
  change 2 * c.N * (-1 / c.a₀) = -(2 * c.N) / c.a₀
  ring

/-- Assign the common polynomial scale whenever a match exists. -/
def size (E M : ℝ) (p : ℝ × ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Match E M p.1 p.2) then (Classical.choice h).c.a₀ else 0

theorem Match.size_eq (q : Match E M z T) : size E M (z, T) = q.c.a₀ := by
  classical
  rw [size, dif_pos ⟨q⟩]
  exact Match.scale_unique _ q

/-- The local comparison surface persists smoothly in z and T at
fixed duration. This includes a boundary polynomial with b = 3z.
The local continuation need not remain in the physical range. -/
theorem Match.local_surface (q : Match E M z T) :
    ContDiffAt ℝ ∞ (size E M) (z, T) ∧ ∀ᶠ p in 𝓝 (z, T), Nonempty (Match E M p.1 p.2) := by
  let x := ((z, T), q.c.a₀)
  have hs := (Root.coordinates_iff _).mpr ⟨q.positive, q.closed⟩
  have hp : ContDiffAt ℝ ∞ (params E M) x := params_smooth q.c.z_pos q.c.z_lt_one q.c.a₀_pos
  have hc : ContDiffAt ℝ ∞ (closure E M) x := by
    have he : ContDiffAt ℝ ∞ Root.equation (params E M x) := by
      rw [show params E M x = _ from q.params_eq]
      exact Root.Banach.smooth hs.admissible
    exact he.comp x hp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : deriv (fun t => closure E M ((z, T), t)) q.c.a₀ ≠ 0 := by
    rw [q.transverse.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (q.c.N_ne q.positive q.closed)))
      q.c.a₀_pos.ne'
  have hi := Root.second_inv (hc.differentiableAt hn) hd
  let f := hc.implicitFunction hn hi
  have hf : ContDiffAt ℝ ∞ f (z, T) := hc.contDiffAt_implicitFunction hn hi
  have h₀ : f (z, T) = q.c.a₀ := hc.implicitFunction_apply_self hn hi
  have ha : ∀ᶠ p in 𝓝 (z, T), 0 < f p :=
    continuousAt_const.eventually_lt hf.continuousAt (by rw [h₀]; exact q.c.a₀_pos)
  have hj : ∀ᶠ p in 𝓝 (z, T), J E M p.1 ≠ 0 := by
    have h : Continuous (fun p : ℝ × ℝ => J E M p.1) := by unfold J; fun_prop
    exact h.continuousAt.eventually_ne q.J_ne
  have hpar : Tendsto (fun p => params E M (p, f p)) (𝓝 (z, T)) (𝓝 (params E M x)) := by
    apply hp.continuousAt.tendsto.comp
    dsimp only [x]
    rw [← h₀]
    exact (continuousAt_id.prodMk hf.continuousAt).tendsto
  have he : closure E M x = 0 := by
    rw [closure, Function.comp_apply, show params E M x = _ from q.params_eq]
    exact hs.zero
  have had := Root.admissible_params (p := ((q.c.w.a, q.c.b * q.c.w.r), q.c.b)) hs.admissible
  rw [← q.params_eq] at had
  have hnear : ∀ᶠ p in 𝓝 (z, T), ∃ Q : Match E M p.1 p.2, Q.c.a₀ = f p := by
    filter_upwards [ha, hj, hpar.eventually had, hc.eventually_apply_implicitFunction hn hi,
      continuousAt_fst.eventually (Ioo_mem_nhds q.c.z_pos q.c.z_lt_one)]
      with p hA hJ hB hEq hz
    exact to_match q.E_pos q.M_pos hz.1 hz.2 hA hJ ⟨hB, hEq.trans he⟩
  refine ⟨hf.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hnear] with p hp'
    obtain ⟨Q, hq⟩ := hp'
    exact Q.size_eq.trans hq
  · exact hnear.mono (fun _ hp' => ⟨hp'.choose⟩)

def coeff (E M z T : ℝ) : Variation :=
  let A := size E M (z, T)
  let B := K E M z T
  ⟨0, A, d z * (3 * z * A - B),
    d z ^ 2 * ((3 * z ^ 2 - 1) * A - 2 * B * z + H E M z),
    d z ^ 3 * ((z ^ 3 - z) * A + B * (1 - z ^ 2) + H E M z * z + J E M z)⟩

def L (z : ℝ) := 1 / (d z * (1 - z))
def R (z : ℝ) := -(1 / (d z * (1 + z)))

theorem Match.endpoints (q : Match E M z T) : L z = q.c.p ∧ R z = -q.c.n := by
  unfold L R Coordinates.p Coordinates.n
  rw [coord_scale]
  exact ⟨rfl, rfl⟩

theorem Match.coeff_eq (q : Match E M z T) : coeff E M z T = q.c.coeff := by
  simp only [coeff, q.size_eq, q.data.1, q.data.2.1, q.data.2.2, Coordinates.coeff, coord_scale]
  congr 1 <;> ring

/-- Second response on the open normalized polynomial chart. -/
def response (E M z T : ℝ) :=
  let c := coeff E M z T
  E * c.DD (L z) - M * c.DD (R z) - (c.D (L z) ^ 2 - c.D (R z) ^ 2) / 2

theorem Match.response_eq (q : Match E M z T) : response E M z T = q.c.G := by
  simp only [response, q.endpoints.1, q.endpoints.2, q.coeff_eq, Coordinates.G, q.launch, q.terminal]

def family (E M : ℝ) (Z Y : ℝ → ℝ) : Family where
  L := fun s => L (Z s)
  R := fun s => R (Z s)
  a₀ := fun s => (coeff E M (Z s) (Y s)).a₀
  a₁ := fun s => (coeff E M (Z s) (Y s)).a₁
  a₂ := fun s => (coeff E M (Z s) (Y s)).a₂
  a₃ := fun s => (coeff E M (Z s) (Y s)).a₃

variable {Z Y : ℝ → ℝ} {s : ℝ}

theorem Match.family_smooth (q : Match E M (Z s) (Y s))
    (hz : ContDiffAt ℝ 1 Z s) (ht : ContDiffAt ℝ 1 Y s) : (family E M Z Y).Smooth s := by
  have h₀ : ContDiffAt ℝ 1 (size E M) (Z s, Y s) := q.local_surface.1.of_le (by simp)
  have hA := h₀.comp s (hz.prodMk ht)
  change ContDiffAt ℝ 1 (fun u => size E M (Z u, Y u)) s at hA
  have hp := q.c.z_pos
  have hn := sub_pos.mpr q.c.z_lt_one
  have hd := scale_pos hp q.c.z_lt_one
  have hh : 0 < 1 - Z s ^ 2 := by nlinarith only [hp, hn]
  have hs : ContDiffAt ℝ 1 (fun y => d (Z y)) s :=
    (contDiffAt_const.mul (hz.sqrt hp.ne')).div (contDiffAt_const.sub (hz.pow 2)) hh.ne'
  have hH : ContDiffAt ℝ 1 (fun y => H E M (Z y)) s := by unfold H; fun_prop
  have hJ : ContDiffAt ℝ 1 (fun y => J E M (Z y)) s := by unfold J; fun_prop
  have hK : ContDiffAt ℝ 1 (fun y => K E M (Z y) (Y y)) s := by
    unfold K
    fun_prop (disch := positivity)
  unfold family coeff L R
  constructor <;> dsimp only <;> fun_prop (disch := positivity)

theorem Match.section (q : Match E M (Z s) (Y s)) :
    let a := family E M Z Y
    a.L s = q.c.p ∧ a.R s = -q.c.n ∧ a.coeff s = q.c.coeff ∧
    a.Positive s ∧ a.Closed s ∧ a.L s ^ 2 - a.R s ^ 2 = 1 ∧
    a.f s (a.L s) = E ∧ a.f s (a.R s) = M ∧ a.T s = Y s ∧
    a.G s = response E M (Z s) (Y s) := by
  let a := family E M Z Y
  have hl : a.L s = q.c.p := q.endpoints.1
  have hr : a.R s = -q.c.n := q.endpoints.2
  have he : a.coeff s = q.c.coeff := q.coeff_eq
  have hf : a.f s = q.c.f := by rw [← a.coeff_value, he, q.c.coeff_value]
  refine ⟨hl, hr, he, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a.Positive s
    rw [Family.Positive, hl, hr, hf]
    exact q.positive
  · change a.Closed s
    rw [Family.Closed, hl, hr, hf]
    exact q.closed
  · change a.L s ^ 2 - a.R s ^ 2 = 1
    rw [hl, hr, neg_sq, q.c.normalized_energy.1]
  · change a.f s (a.L s) = E
    rw [hf, hl, q.c.end_values.1, q.launch]
  · change a.f s (a.R s) = M
    rw [hf, hr, q.c.end_values.2, q.terminal]
  · change a.T s = Y s
    rw [Family.T, he, hl, hr]
    exact q.first
  · change a.G s = _
    rw [Family.G, he, hf, hl, hr, q.c.end_values.1, q.c.end_values.2, q.response_eq]
    rfl

theorem Match.through (q : Match E M (Z s) (Y s))
    (hz : ContDiffAt ℝ 1 Z s) (ht : ContDiffAt ℝ 1 Y s) :
    let a := family E M Z Y
    a.Through s q.c ∧ a.T =ᶠ[𝓝 s] Y ∧
      (fun y => response E M (Z y) (Y y)) =ᶠ[𝓝 s] a.G ∧
      (fun y => a.R y ^ 2 / 2) =ᶠ[𝓝 s] fun y => (1 - Z y) ^ 2 / (8 * Z y) := by
  let a := family E M Z Y
  have hn := (hz.continuousAt.prodMk ht.continuousAt).eventually q.local_surface.2
  have hs : ∀ᶠ y in 𝓝 s, a.Positive y ∧ a.Closed y ∧ a.L y ^ 2 - a.R y ^ 2 = 1 ∧
      a.f y (a.L y) = q.c.E ∧ a.f y (a.R y) = q.c.M ∧ a.T y = Y y ∧
      response E M (Z y) (Y y) = a.G y ∧ a.R y ^ 2 / 2 = (1 - Z y) ^ 2 / (8 * Z y) := by
    filter_upwards [hn] with y hy
    obtain ⟨r⟩ := hy
    obtain ⟨_, hr, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := r.section
    refine ⟨h₁, h₂, h₃, h₄.trans q.launch.symm, h₅.trans q.terminal.symm, h₆, h₇.symm, ?_⟩
    change (family E M Z Y).R y ^ 2 / 2 = _
    rw [hr, neg_sq, r.c.normalized_energy.2]
  simp only [eventually_and] at hs
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hs
  exact ⟨⟨q.family_smooth hz ht, q.endpoints.1, q.endpoints.2, q.coeff_eq, h₁, h₂, h₃, h₄, h₅⟩,
    h₆, h₇, h₈⟩

def Match.varyZ (q : Match E M z T) : AlongZ z T (fun y => response E M y T) where
  c := q.c
  a := family E M id (fun _ => T)
  through := (q.through (Z := id) (Y := fun _ => T) contDiffAt_id contDiffAt_const).1
  energy := (q.through (Z := id) (Y := fun _ => T) contDiffAt_id contDiffAt_const).2.2.2
  first := (q.through (Z := id) (Y := fun _ => T) contDiffAt_id contDiffAt_const).2.1
  second := (q.through (Z := id) (Y := fun _ => T) contDiffAt_id contDiffAt_const).2.2.1

def Match.varyT (q : Match E M z T) : AlongT z T (response E M z) where
  c := q.c
  a := family E M (fun _ => z) id
  through := (q.through (Z := fun _ => z) (Y := id) contDiffAt_const contDiffAt_id).1
  energy := Eventually.of_forall (fun _ => q.endpoints.2)
  first := (q.through (Z := fun _ => z) (Y := id) contDiffAt_const contDiffAt_id).2.1
  second := (q.through (Z := fun _ => z) (Y := id) contDiffAt_const contDiffAt_id).2.2.1

/-- At a regular match the positivity of the partial derivative
requires only one section polynomial. -/
theorem Match.regular (q : Match E M z T) (hr : 0 < q.c.coeff.a₁) :
    0 < deriv (fun y => response E M y T) z := q.varyZ.pos hr

/-- Both partial derivative claims for the pole of Proposition 4.5. -/
theorem Match.pole (q : Match E M z T) (hb : q.c.b = 3 * z) :
    HasDerivAt (fun y => response E M y T) 0 z ∧
    max 0 (2 * response E M z T / T + z * E) < deriv (response E M z) T := by
  refine ⟨q.varyZ.flat hb, ?_⟩
  have h := q.varyT.pole hb
  change max 0 (2 * response E M z T / T + z * q.c.E) < deriv (response E M z) T at h
  rwa [q.launch] at h

/-- Value of the second response at the pole. -/
theorem Match.pole_value (q : Match E M z T) (hb : q.c.b = 3 * z) :
    response E M z T = T * (T / (6 * z) - 2 * (E / (1 + z) - M / (1 - z))) := by
  let c := q.c
  have hz := c.z_pos
  have ho := sub_pos.mpr c.z_lt_one
  have hw := c.w.a_pos
  have hr := c.w.r_pos
  have ha := c.a₀_pos
  have hi : 0 < 1 - z ^ 2 := by nlinarith only [hz, ho]
  change c.b = _ at hb
  have hT : 0 < c.T := by rw [coord_first, hb]; positivity
  have he : (4 * c.a₀ * c.d ^ 2 - 2 * (c.T / (6 * z) -
      2 * (c.E / (1 + z) - c.M / (1 - z))) - z * c.E) / c.a₀ =
      z * (c.w.a * (z ^ 2 + 4 * z + 7) + 3 * c.w.r * z * (z ^ 2 + 4 * z - 1)) /
        ((1 - z) ^ 2 * (1 + z) ^ 3) := by
    rw [coord_first, (eq_div_iff (pow_ne_zero 2 hi.ne')).mpr c.normalized]
    simp only [Coordinates.E, Coordinates.M, hb]
    field_simp
    ring
  have hc := (c.pole_identity hb).trans he.symm
  have hh : c.G / c.T = c.T / (6 * z) - 2 * (c.E / (1 + z) - c.M / (1 - z)) := by
    rw [div_left_inj' ha.ne', mul_div_assoc] at hc
    linarith only [hc]
  have h := (div_eq_iff hT.ne').mp hh
  change q.c.G = (q.c.T / (6 * z) - 2 * (q.c.E / (1 + z) - q.c.M / (1 - z))) * q.c.T at h
  rw [← q.response_eq, q.first, q.launch, q.terminal, mul_comm] at h
  exact h

end FourCycles.Cubic.Closure.Chart
