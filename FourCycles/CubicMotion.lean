module

public import FourCycles.CubicTransport
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Time-dependent cubic comparison

Here the duration varies as well as z and T. The two endpoint
normalizations are exp(t/2) and exp(−t/2). The smooth extension
given by the scalar closure equation is used on either side of
a coefficient boundary.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Motion

open Set Filter
open scoped Topology ContDiff

abbrev Point := ℝ × ℝ × ℝ

def E (t : ℝ) := Real.exp (t / 2)
def M (t : ℝ) := Real.exp (-t / 2)
def size (u : Point) := Chart.size (E u.1) (M u.1) u.2
def coeff (u : Point) := Chart.coeff (E u.1) (M u.1) u.2.1 u.2.2
def response (u : Point) := Chart.response (E u.1) (M u.1) u.2.1 u.2.2
def params (v : Point × ℝ) := Chart.params (E v.1.1) (M v.1.1) (v.1.2, v.2)
def closure := Root.equation ∘ params
abbrev Match (u : Point) := Chart.Match (E u.1) (M u.1) u.2.1 u.2.2

variable {u : Point} (q : Match u)

include q in
theorem local_surface : ContDiffAt ℝ ∞ size u ∧ ∀ᶠ p in 𝓝 u, Nonempty (Match p) := by
  let x := (u, q.c.a₀)
  have hs := (Root.coordinates_iff _).mpr ⟨q.positive, q.closed⟩
  have hz := q.c.z_pos
  have hz' := q.c.z_lt_one
  have hA := q.c.a₀_pos
  have hj : 0 < 1 - u.2.1 ^ 2 := by nlinarith only [hz, hz']
  have hp : ContDiffAt ℝ ∞ params x := by
    unfold params Chart.params Chart.K Chart.H Chart.J E M x
    fun_prop (disch := positivity)
  have hx : params x = ((q.c.w.a, q.c.b * q.c.w.r), q.c.b) := q.params_eq
  have hc : ContDiffAt ℝ ∞ closure x := by
    have he : ContDiffAt ℝ ∞ Root.equation (params x) := by
      rw [hx]
      exact Root.Banach.smooth hs.admissible
    exact he.comp x hp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd : deriv (fun t => closure (u, t)) q.c.a₀ ≠ 0 := by
    have he : HasDerivAt (fun t => closure (u, t)) (-(2 * q.c.N) / q.c.a₀) q.c.a₀ := q.transverse
    rw [he.deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (q.c.N_ne q.positive q.closed)))
      q.c.a₀_pos.ne'
  have hi := Root.second_inv (hc.differentiableAt hn) hd
  let f := hc.implicitFunction hn hi
  have hf : ContDiffAt ℝ ∞ f u := hc.contDiffAt_implicitFunction hn hi
  have h₀ : f u = q.c.a₀ := hc.implicitFunction_apply_self hn hi
  have ha : ∀ᶠ v in 𝓝 u, 0 < f v := continuousAt_const.eventually_lt hf.continuousAt (by rwa [h₀])
  have hJ : ∀ᶠ v in 𝓝 u, Chart.J (E v.1) (M v.1) v.2.1 ≠ 0 := by
    have h : Continuous (fun p : Point => Chart.J (E p.1) (M p.1) p.2.1) := by
      unfold E M Chart.J
      fun_prop
    exact h.continuousAt.eventually_ne q.J_ne
  have hpar : Tendsto (fun v => params (v, f v)) (𝓝 u) (𝓝 (params x)) := by
    apply hp.continuousAt.tendsto.comp
    dsimp only [x]
    rw [← h₀]
    exact (continuousAt_id.prodMk hf.continuousAt).tendsto
  have he : closure x = 0 := by rw [closure, Function.comp_apply, hx]; exact hs.zero
  have had := Root.admissible_params (p := ((q.c.w.a, q.c.b * q.c.w.r), q.c.b)) hs.admissible
  rw [← hx] at had
  have hnear : ∀ᶠ v in 𝓝 u, ∃ Q : Match v, Q.c.a₀ = f v := by
    filter_upwards [ha, hJ, hpar.eventually had, hc.eventually_apply_implicitFunction hn hi,
      continuousAt_snd.fst.eventually (Ioo_mem_nhds hz hz')] with v hA hJ hB hEq hv
    exact Chart.to_match (Real.exp_pos _) (Real.exp_pos _) hv.1 hv.2 hA hJ ⟨hB, hEq.trans he⟩
  refine ⟨hf.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hnear] with p hp'
    obtain ⟨Q, hq⟩ := hp'
    exact Q.size_eq.trans hq
  · exact hnear.mono (fun _ hp' => ⟨hp'.choose⟩)

def L (u : Point) := Chart.L u.2.1
def R (u : Point) := Chart.R u.2.1
def velocity (u : Point) := (1 - u.2.1 ^ 2) / 2 -
  2 * u.2.1 * (size u / (coeff u).a₁) / (L u - R u)

theorem speed : velocity u = q.c.speed := by
  simp only [velocity, L, R, size, coeff, q.endpoints.1, q.endpoints.2, q.coeff_eq,
    show Chart.size (E u.1) (M u.1) u.2 = _ from q.size_eq, sub_neg_eq_add]
  rfl

structure Smooth (u : Point) : Prop where
  launch : ContDiffAt ℝ ∞ L u
  terminal : ContDiffAt ℝ ∞ R u
  a₀ : ContDiffAt ℝ ∞ (fun x => (coeff x).a₀) u
  a₁ : ContDiffAt ℝ ∞ (fun x => (coeff x).a₁) u
  a₂ : ContDiffAt ℝ ∞ (fun x => (coeff x).a₂) u
  a₃ : ContDiffAt ℝ ∞ (fun x => (coeff x).a₃) u

include q in
theorem smooth : Smooth u := by
  have hz := q.c.z_pos
  have hu := q.c.z_lt_one
  have hn := sub_pos.mpr hu
  have hi : 0 < 1 - u.2.1 ^ 2 := by nlinarith only [hz, hu]
  have hd := Chart.scale_pos hz hu
  have hA : ContDiffAt ℝ ∞ (fun p : Point => Chart.size (E p.1) (M p.1) (p.2.1, p.2.2)) u :=
    (local_surface q).1
  have hE : ContDiff ℝ ∞ E := by unfold E; fun_prop
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  have hD : ContDiffAt ℝ ∞ (fun p : Point => Chart.d p.2.1) u :=
    (contDiffAt_const.mul (contDiffAt_snd.fst.sqrt hz.ne')).div
      (contDiffAt_const.sub (contDiffAt_snd.fst.pow 2)) hi.ne'
  have hH : ContDiffAt ℝ ∞ (fun p : Point => Chart.H (E p.1) (M p.1) p.2.1) u := by
    unfold Chart.H
    fun_prop
  have hJ : ContDiffAt ℝ ∞ (fun p : Point => Chart.J (E p.1) (M p.1) p.2.1) u := by
    unfold Chart.J
    fun_prop
  have hK : ContDiffAt ℝ ∞ (fun p : Point => Chart.K (E p.1) (M p.1) p.2.1 p.2.2) u := by
    unfold Chart.K
    fun_prop (disch := positivity)
  constructor
  · unfold L Chart.L
    fun_prop (disch := positivity)
  · unfold R Chart.R
    fun_prop (disch := positivity)
  all_goals simp only [coeff, Chart.coeff]; fun_prop

include q in
theorem response_smooth : ContDiffAt ℝ ∞ response u := by
  obtain ⟨hl, hr, h₀, h₁, h₂, h₃⟩ := smooth q
  have hE : ContDiff ℝ ∞ E := by unfold E; fun_prop
  have hM : ContDiff ℝ ∞ M := by unfold M; fun_prop
  have hpl : L u ≠ 0 := by rw [L, q.endpoints.1]; exact q.c.p_pos.ne'
  have hmi : R u ≠ 0 := by rw [R, q.endpoints.2]; exact neg_ne_zero.mpr q.c.n_pos.ne'
  change ContDiffAt ℝ ∞ (fun v : Point => E v.1 * (coeff v).DD (L v) -
    M v.1 * (coeff v).DD (R v) - ((coeff v).D (L v) ^ 2 - (coeff v).D (R v) ^ 2) / 2) u
  simp only [Variation.DD, Variation.D, show ∀ v, (coeff v).res = 0 from fun _ => rfl,
    neg_zero, mul_zero, zero_div, zero_add, zero_sub]
  fun_prop (disch := positivity)

include q in
theorem velocity_smooth (ha : q.c.coeff.a₁ ≠ 0) : ContDiffAt ℝ ∞ velocity u := by
  obtain ⟨hl, hr, _, h₁, _⟩ := smooth q
  have hh := (local_surface q).1
  have he : (coeff u).a₁ ≠ 0 := by rw [coeff, q.coeff_eq]; exact ha
  have hm : L u - R u ≠ 0 := by
    rw [L, R, q.endpoints.1, q.endpoints.2, sub_neg_eq_add]
    exact (add_pos q.c.p_pos q.c.n_pos).ne'
  unfold velocity
  fun_prop (disch := assumption)

def family (p : ℝ → Point) : Family where
  L := fun y => L (p y)
  R := fun y => R (p y)
  a₀ := fun y => (coeff (p y)).a₀
  a₁ := fun y => (coeff (p y)).a₁
  a₂ := fun y => (coeff (p y)).a₂
  a₃ := fun y => (coeff (p y)).a₃

variable {p : ℝ → Point} {t : ℝ}

theorem section_data (q : Match (p t)) :
    let a := family p
    a.L t = q.c.p ∧ a.R t = -q.c.n ∧ a.coeff t = q.c.coeff ∧
    a.Positive t ∧ a.Closed t ∧ a.L t ^ 2 - a.R t ^ 2 = 1 ∧
    a.f t (a.L t) = E (p t).1 ∧ a.f t (a.R t) = M (p t).1 ∧ a.T t = (p t).2.2 ∧
    a.G t = response (p t) :=
  q.section (s := t) (Z := fun x => (p x).2.1) (Y := fun x => (p x).2.2)

theorem family_smooth (q : Match (p t)) (hp : ContDiffAt ℝ 1 p t) : (family p).Smooth t := by
  have h (v : Point → ℝ) (hv : ContDiffAt ℝ ∞ v (p t)) : ContDiffAt ℝ 1 (fun s => v (p s)) t := by
    have h₀ : ContDiffAt ℝ 1 v (p t) := hv.of_le (by simp)
    exact h₀.comp t hp
  obtain ⟨hl, hr, h₀, h₁, h₂, h₃⟩ := smooth q
  exact ⟨h _ hl, h _ hr, h _ h₀, h _ h₁, h _ h₂, h _ h₃⟩

theorem E_deriv (t : ℝ) : HasDerivAt E (E t / 2) t := by
  apply (((hasDerivAt_id' t).div_const 2).exp).congr_deriv
  unfold E
  ring

theorem M_deriv (t : ℝ) : HasDerivAt M (-M t / 2) t := by
  apply ((((hasDerivAt_id' t).neg).div_const 2).exp).congr_deriv
  unfold M
  dsimp
  ring

def path (X Y : ℝ → ℝ) (t : ℝ) : Point := (t, X t, Y t)

def rate (u : Point) (q : Match u) (x y : ℝ) :=
  q.c.G / u.2.1 + Response.C u.1 u.2.1 +
    (q.c.tangent.res + (1 - u.2.1 ^ 2) / (8 * u.2.1 ^ 2) * x * q.c.coeff.a₁) * q.c.gain +
    (y - (u.2.2 / (2 * u.2.1) - Response.B u.1 u.2.1)) * q.c.rateT

variable {X Y : ℝ → ℝ}

/-- The response equation along a smooth path of matching data. -/
theorem smooth_path_jet (q : Match (path X Y t)) (hx : ContDiffAt ℝ 1 X t)
    (hy : ContDiffAt ℝ 1 Y t) :
    HasDerivAt (response ∘ path X Y) (rate _ q (deriv X t) (deriv Y t)) t ∧
      (q.c.coeff.a₁ ≠ 0 → deriv X t = velocity (path X Y t) →
        deriv Y t = Y t / (2 * X t) - Response.B t (X t) →
        deriv (fun u => (coeff (path X Y u)).a₃) t =
          (X t / 2 + 3 * q.c.α) * q.c.coeff.a₃ ∧
        ∃ u : ℝ, u * q.c.coeff.a₁ = q.c.tangent.res ∧
          HasDerivAt (fun y => size (path X Y y)) (q.c.tangent.a₀ - 2*u*q.c.coeff.a₂) t ∧
          HasDerivAt (fun y => (coeff (path X Y y)).a₁) (q.c.tangent.a₁ - 3*u*q.c.coeff.a₃) t ∧
          HasDerivAt (fun y => L (path X Y y)-R (path X Y y)) (u/q.c.p + u/q.c.n) t) := by
  let p := path X Y
  let a := family p
  let c := q.c
  have hs : ContDiffAt ℝ 1 p t := contDiffAt_id.prodMk (hx.prodMk hy)
  have ha : a.Smooth t := family_smooth q hs
  obtain ⟨hl, hr, he, _⟩ := section_data q
  change a.L t = c.p at hl
  change a.R t = -c.n at hr
  change a.coeff t = c.coeff at he
  have hf : a.f t = c.f := by rw [← a.coeff_value, he, c.coeff_value]
  have hn := hs.continuousAt.eventually (local_surface q).2
  have ht : ∀ᶠ s in 𝓝 t, a.Positive s ∧ a.Closed s ∧ a.L s ^ 2 - a.R s ^ 2 = 1 ∧
      a.f s (a.L s) = E s ∧ a.f s (a.R s) = M s ∧ a.T s = Y s ∧
      response (p s) = a.G s ∧ a.R s ^ 2 / 2 = (1 - X s) ^ 2 / (8 * X s) := by
    filter_upwards [hn] with s hq
    obtain ⟨r⟩ := hq
    obtain ⟨_, hR, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := section_data r
    refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇.symm, ?_⟩
    change (family p).R s ^ 2 / 2 = _
    rw [hR, neg_sq, r.c.normalized_energy.2]
    rfl
  simp only [eventually_and] at ht
  obtain ⟨hp, hc, hnorm, hE, hM, hT, hG, henergy⟩ := ht
  have hL := (ha.L.differentiableAt one_ne_zero).hasDerivAt
  have hR := (ha.R.differentiableAt one_ne_zero).hasDerivAt
  have hpl : 0 < a.L t := hl.symm ▸ c.p_pos
  have hmi : a.R t < 0 := hr.symm ▸ neg_neg_of_pos c.n_pos
  let u := -(1 - X t ^ 2) / (8 * X t ^ 2) * deriv X t
  have hu : HasDerivAt (fun y => a.R y ^ 2 / 2) u t :=
    ((Family.terminal_deriv (z := X t) c.z_pos).comp t
      (hx.differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq henergy
  have hU : a.R t * deriv a.R t = u := by
    have hj := ((hR.pow 2).div_const 2).unique hu
    norm_num at hj
    linarith only [hj]
  have hV : a.L t * deriv a.L t = u := by
    have hj := ((hL.pow 2).sub (hR.pow 2)).unique ((hasDerivAt_const t 1).congr_of_eventuallyEq hnorm)
    norm_num at hj
    linarith only [hj, hU]
  obtain ⟨fl, dl, ddl⟩ := a.along ha (hL.congr_deriv ((eq_div_iff hpl.ne').mpr ((mul_comm _ _).trans hV))) hpl.ne'
  obtain ⟨fr, dr, ddr⟩ := a.along ha (hR.congr_deriv ((eq_div_iff hmi.ne).mpr ((mul_comm _ _).trans hU))) hmi.ne
  let j := a.g t u
  have ej : j.value c.p = c.E / 2 := by
    rw [← hl, show c.E = E t from q.launch]
    exact fl.unique ((E_deriv t).congr_of_eventuallyEq hE)
  have mj : j.value (-c.n) = -c.M / 2 := by
    rw [← hr, show c.M = M t from q.terminal]
    exact fr.unique ((M_deriv t).congr_of_eventuallyEq hM)
  have tj : j.D c.p - j.D (-c.n) = deriv Y t := by
    rw [← hl, ← hr]
    exact (dl.sub dr).unique ((hy.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq hT)
  have ij : c.moment j = 0 := by
    unfold Coordinates.moment
    rw [← hl, ← hr, ← hf]
    exact a.closure_deriv ha (hmi.trans hpl) hp hc hV hU
  have gj : HasDerivAt a.G (c.linearG j c.p - c.linearG j (-c.n)) t := by
    apply (((fl.mul ddl).sub (fr.mul ddr)).sub (((dl.pow 2).sub (dr.pow 2)).div_const 2)).congr_deriv
    dsimp
    rw [he, hl, hr, hf]
    unfold Coordinates.linearG j
    ring
  have res : j.res = u * c.coeff.a₁ := by rw [← he]; rfl
  constructor
  · rw [c.tangent_comparison q.positive q.closed q.launch q.terminal ej mj tj ij,
      res, show c.T = Y t from q.first] at gj
    apply (gj.congr_of_eventuallyEq hG).congr_deriv
    unfold u rate c path
    ring
  · intro hreg hspeed hfirst
    have he' : j.res = c.tangent.res := by
      rw [res, c.residue hreg]
      unfold u
      rw [hspeed, speed q]
      rfl
    have ht' : j.D c.p - j.D (-c.n) = c.T / (2 * X t) - Response.B t (X t) := by
      rw [tj, hfirst, show c.T = Y t from q.first]
    obtain ⟨h₀,h₁,h₃⟩ := c.tangent_coeffs q.positive q.closed q.launch q.terminal ej mj ht' ij he'
    have hc₂ : a.a₂ t = c.coeff.a₂ := congrArg Variation.a₂ he
    have hc₃ : a.a₃ t = c.coeff.a₃ := congrArg Variation.a₃ he
    change deriv a.a₀ t + 2*u*a.a₂ t = c.tangent.a₀ at h₀
    change deriv a.a₁ t + 3*u*a.a₃ t = c.tangent.a₁ at h₁
    rw [hc₂] at h₀
    rw [hc₃] at h₁
    refine ⟨h₃,u,res.symm.trans he',?_,?_,?_⟩
    · exact (ha.a₀.differentiableAt one_ne_zero).hasDerivAt.congr_deriv (eq_sub_iff_add_eq.mpr h₀)
    · exact (ha.a₁.differentiableAt one_ne_zero).hasDerivAt.congr_deriv (eq_sub_iff_add_eq.mpr h₁)
    apply (hL.sub hR).congr_deriv
    rw [hl] at hV
    rw [hr] at hU
    have hv' : deriv a.L t = u / c.p := (eq_div_iff c.p_pos.ne').mpr (by linarith only [hV])
    have hu' : deriv a.R t = -u / c.n := (eq_div_iff c.n_pos.ne').mpr (by linarith only [hU])
    rw [hv',hu',neg_div,sub_neg_eq_add]

theorem smooth_path_full (q : Match (path X Y t)) (hx : ContDiffAt ℝ 1 X t)
    (hy : ContDiffAt ℝ 1 Y t) :
    HasDerivAt (response ∘ path X Y) (rate _ q (deriv X t) (deriv Y t)) t ∧
      (q.c.coeff.a₁ ≠ 0 → deriv X t = velocity (path X Y t) →
        deriv Y t = Y t / (2 * X t) - Response.B t (X t) →
        deriv (fun u => (coeff (path X Y u)).a₃) t =
          (X t / 2 + 3 * q.c.α) * q.c.coeff.a₃) := by
  obtain ⟨hr,hv⟩ := smooth_path_jet q hx hy
  exact ⟨hr,fun h hs ht => (hv h hs ht).1⟩

theorem smooth_path (q : Match (path X Y t)) (hx : ContDiffAt ℝ 1 X t)
    (hy : ContDiffAt ℝ 1 Y t) :
    HasDerivAt (response ∘ path X Y) (rate _ q (deriv X t) (deriv Y t)) t :=
  (smooth_path_full q hx hy).1

/-- Evaluate the full differential at a single match. Linear paths
suffice, so differentiability of the measured path will be enough. -/
theorem differential {t z T : ℝ} (q : Match (t, z, T)) (x y : ℝ) :
    fderiv ℝ response (t, z, T) (1, x, y) = rate _ q x y := by
  let X := fun u => z + x * (u - t)
  let Y := fun u => T + y * (u - t)
  have hx : ContDiffAt ℝ 1 X t := by unfold X; fun_prop
  have hy : ContDiffAt ℝ 1 Y t := by unfold Y; fun_prop
  have h₁ : HasDerivAt X x t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const t).const_mul x).const_add z)
  have h₂ : HasDerivAt Y y t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const t).const_mul y).const_add T)
  have h₀ : path X Y t = (t, z, T) := by simp [path, X, Y]
  have hd : HasDerivAt (path X Y) (1, x, y) t := (hasDerivAt_id' t).prodMk (h₁.prodMk h₂)
  have hm : ∀ p : Match (path X Y t),
      fderiv ℝ response (path X Y t) (1, x, y) = rate _ p x y := by
    intro p
    have hs := ((response_smooth p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    exact hs.unique (by simpa only [h₁.deriv, h₂.deriv] using smooth_path p hx hy)
  rw [h₀] at hm
  exact hm q

theorem moving (q : Match (path X Y t)) (hx : DifferentiableAt ℝ X t) (hy : DifferentiableAt ℝ Y t) :
    HasDerivAt (response ∘ path X Y) (rate _ q (deriv X t) (deriv Y t)) t := by
  have hd : HasDerivAt (path X Y) (1, deriv X t, deriv Y t) t :=
    (hasDerivAt_id' t).prodMk (hx.hasDerivAt.prodMk hy.hasDerivAt)
  exact (((response_smooth q).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
    (differential q _ _)

theorem rateT_eq {t z T : ℝ} (q : Match (t, z, T)) :
    q.c.rateT = deriv (fun y => response (t, z, y)) T := q.varyT.derivative.deriv.symm

/-- In the open chart the ordinary model speed is computed from
its normalized force. -/
theorem regular_rate {t z T : ℝ} (q : Match (t, z, T)) (x : ℝ) (hr : q.c.coeff.a₁ ≠ 0) :
    rate _ q x (T / (2 * z) - Response.B t z) =
      response (t, z, T) / z + Response.C t z +
        deriv (fun w => response (t, w, T)) z * (x - velocity (t, z, T)) := by
  have hd := q.varyZ.derivative.deriv
  change deriv (fun w => response (t, w, T)) z = (1 - z ^ 2) / (8 * z ^ 2) *
    (2 * (q.c.p + q.c.n) * q.c.a₀ * q.c.d ^ 4 * q.c.coeff.a₁ / (q.c.p * q.c.n)) *
      q.c.w.secondRatio at hd
  rw [hd, speed q, show response (t, z, T) = _ from q.response_eq]
  simp only [rate, q.c.residue hr, Coordinates.gain]
  ring

/-- At the pole the flat z-partial removes all dependence on x.
The transport inequality there is strict. -/
theorem pole_rate {t z T : ℝ} (q : Match (t, z, T)) (x y : ℝ) (h₁ : q.c.coeff.a₁ = 0) :
    response (t, z, T) / z + Response.C t z +
      (y - (T / (2 * z) - Response.B t z)) * deriv (fun v => response (t, z, v)) T <
      rate _ q x y := by
  have hp := mul_pos (mul_pos q.c.mu_pos q.c.a₀_pos) (q.c.gain_pos q.positive q.closed)
  have he : q.c.tangent.res = q.c.μ * q.c.a₀ := by
    simp only [Coordinates.tangent, h₁, mul_zero, sub_zero, show q.c.coeff.a₀ = q.c.a₀ from rfl]
  rw [← rateT_eq q, show response (t, z, T) = _ from q.response_eq]
  simp only [rate, he, h₁, mul_zero, add_zero]
  linarith only [hp]

/-- Tangency of the model vector field to the affine boundary. -/
theorem affine_tangent {t z T : ℝ} (q : Match (t, z, T)) (hr : q.c.coeff.a₁ ≠ 0)
    (ha : q.c.coeff.a₃ = 0) :
    fderiv ℝ (fun p => (coeff p).a₃) (t, z, T)
      (1, velocity (t, z, T), T / (2 * z) - Response.B t z) = 0 := by
  let x := velocity (t, z, T)
  let y := T / (2 * z) - Response.B t z
  let X := fun u => z + x * (u - t)
  let Y := fun u => T + y * (u - t)
  have hx : ContDiffAt ℝ 1 X t := by unfold X; fun_prop
  have hy : ContDiffAt ℝ 1 Y t := by unfold Y; fun_prop
  have h₁ : HasDerivAt X x t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const t).const_mul x).const_add z)
  have h₂ : HasDerivAt Y y t := by
    simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const t).const_mul y).const_add T)
  have h₀ : path X Y t = (t, z, T) := by simp [path, X, Y]
  have hd : HasDerivAt (path X Y) (1, x, y) t := (hasDerivAt_id' t).prodMk (h₁.prodMk h₂)
  have hX : deriv X t = velocity (path X Y t) := by rw [h₁.deriv, h₀]
  have hY : deriv Y t = Y t / (2 * X t) - Response.B t (X t) := by
    rw [h₂.deriv]
    simp [y, X, Y]
  have hm : ∀ p : Match (path X Y t), p.c.coeff.a₁ ≠ 0 → p.c.coeff.a₃ = 0 →
      fderiv ℝ (fun r => (coeff r).a₃) (path X Y t) (1, x, y) = 0 := by
    intro p hreg he
    have hg := (smooth_path_full p hx hy).2 hreg hX hY
    rw [he, mul_zero] at hg
    have hs := ((smooth p).a₃.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    exact hs.deriv.symm.trans hg
  rw [h₀] at hm
  exact hm q hr ha

end FourCycles.Cubic.Closure.Motion
