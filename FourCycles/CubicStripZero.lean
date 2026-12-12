module

public import FourCycles.CubicStripEnds

@[expose] public section

/-!
# The zero-force endpoint of the reflected strip

Limits are joint in all three coordinates. The proof uses the regular
closure branch at fixed finite parameter values as barriers and evaluates
the limiting double-root polynomial only at the nonzero velocities.
-/

noncomputable section

namespace FourCycles.Cubic.Strip

open Set Filter Closure
open Motion (E M Point)
open scoped Topology

variable {t z T : ℝ}

def sectionParam (x : Point) := H x.1 x.2.1 / Motion.size x
def sectionB (x : Point) := Root.branch (σ x.1 x.2.1) (sectionParam x)

theorem section_params {x : Point} (q : Motion.Match x) :
    sectionParam x = q.c.w.a ∧ sectionB x = q.c.b := by
  have he : sectionParam x = q.c.w.a := by
    unfold sectionParam H Motion.size
    rw [show Chart.size (E x.1) (M x.1) x.2 = _ from q.size_eq, q.data.1,
      mul_div_cancel_left₀ _ q.c.a₀_pos.ne']
  exact ⟨he, by rw [sectionB, he]; exact q.parameter.1⟩

theorem first_cont {c : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (hu : z < 1) :
    ContinuousAt (fun p : ℝ × ℝ => first p.1 p.2 c) (t, z) := by
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have hb := branch_cont (t := t) hc hz hu
  have hs := σ_cont (t := t) hz hu
  have hH := H_cont.continuousAt (x := (t, z))
  change ContinuousAt (fun p : ℝ × ℝ => 8 * p.2 * H p.1 p.2 / (1 - p.2 ^ 2) ^ 3 *
    (3 * (σ p.1 p.2 + p.2) + 2 * (Root.branch (σ p.1 p.2) c / c) * (1 - p.2 ^ 2))) (t, z)
  fun_prop (disch := positivity)

def lowerStrip := {x : Point | (x.1, x.2.1) ∈ reflectedSet ∧
  x.2.2 ∈ Ico (Ta x.1 x.2.1) (zeroT x.1 x.2.1)}

theorem lower_match {x : Point} (hx : x ∈ lowerStrip) : Nonempty (Motion.Match x) :=
  ((allowed hx.1.1).mpr (Or.inr ⟨hx.1.2, hx.2⟩)).1.exists_match

theorem parameter_large (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto sectionParam (𝓝[lowerStrip] (t, z, zeroT t z)) atTop := by
  obtain ⟨q⟩ := reflected ht hz
  let x : Point := (t, z, zeroT t z)
  refine tendsto_atTop.mpr ?_
  intro b
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hl : first t z c < zeroT t z := (q.first_lt hc).trans_eq q.endpoint_T
  have he : ContinuousAt (fun u : Point => first u.1 u.2.1 c) x :=
    (first_cont hc ((endpoints ht).1.trans hz.1).le (hz.2.trans (endpoints ht).2.2)).comp_of_eq
      (continuousAt_fst.prodMk continuousAt_snd.fst) rfl
  have hf : ∀ᶠ u : Point in 𝓝 x, first u.1 u.2.1 c < u.2.2 :=
    he.eventually_lt continuousAt_snd.snd hl
  filter_upwards [self_mem_nhdsWithin, hf.filter_mono nhdsWithin_le_nhds] with u hu hu'
  obtain ⟨m⟩ := lower_match hu
  obtain ⟨r⟩ := reflected hu.1.1 hu.1.2
  rw [(section_params m).1]
  refine (le_max_left b 1).trans ?_
  apply ((r.toSection.reflected_mono r.negative).le_iff_le hc m.c.w.a_pos).mp
  rw [m.parameter.2.1]
  exact hu'.le

theorem branch_large (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto (fun x => -sectionB x) (𝓝[lowerStrip] (t, z, zeroT t z)) atTop := by
  obtain ⟨q⟩ := reflected ht hz
  have hs : |σ t z| < 1 := q.toSection.sigma
  have hneg : σ t z < 0 := q.negative
  have hl := Root.Limits.root_large (neg_pos.mpr hneg) (by rwa [abs_neg])
  let x : Point := (t, z, zeroT t z)
  refine tendsto_atTop.mpr ?_
  intro b
  obtain ⟨c, hc, he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hl.eventually (eventually_gt_atTop b))).exists
  rw [Root.branch_mirror hs hc] at he
  have hb : ContinuousAt (fun u : Point => -Root.branch (σ u.1 u.2.1) c) x :=
    ((branch_cont hc ((endpoints ht).1.trans hz.1).le (hz.2.trans (endpoints ht).2.2)).comp_of_eq
      (continuousAt_fst.prodMk continuousAt_snd.fst) rfl).neg
  filter_upwards [self_mem_nhdsWithin, (hb.eventually_const_lt he).filter_mono nhdsWithin_le_nhds,
    (parameter_large ht hz).eventually (eventually_gt_atTop c)] with u hu hu' hu''
  obtain ⟨r⟩ := reflected hu.1.1 hu.1.2
  exact hu'.le.trans (neg_le_neg (Root.branch_anti r.toSection.sigma r.negative hc
    (hc.trans hu'') hu'').le)

theorem size_zero (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto Motion.size (𝓝[lowerStrip] (t, z, zeroT t z)) (𝓝 0) := by
  have hH : Continuous (fun u : Point => H u.1 u.2.1) :=
    H_cont.comp (continuous_fst.prodMk continuous_snd.fst)
  have h := (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_atTop (parameter_large ht hz)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨q⟩ := lower_match hx
  rw [(section_params q).1, H, q.data.1, mul_div_cancel_right₀ _ q.c.w.a_pos.ne']
  exact q.size_eq.symm

/-- The response in scaled velocity, with the constant coefficient
left as a variable. This expression is regular at a double zero. -/
def responseAt (x : Point) (A : ℝ) :=
  let z := x.2.1
  let h := 1 - z ^ 2
  let f := E x.1
  let g := M x.1
  let B := Chart.K f g z x.2.2
  let p := 3 * z * A - B
  let q := (3 * z ^ 2 - 1) * A - 2 * B * z + Chart.H f g z
  let r := (z ^ 3 - z) * A + B * h + Chart.H f g z * z + Chart.J f g z
  let c := 1 - z
  let n := -(1 + z)
  let D := fun u : ℝ => p * u + 2 * q + 3 * r / u
  let DD := fun u : ℝ => -p * u ^ 3 + 3 * r * u
  (4 * z / h ^ 2) ^ 2 * (f * DD c - g * DD n - (D c ^ 2 - D n ^ 2) / 2)

theorem response_at {x : Point} (hz : 0 < x.2.1) (hu : x.2.1 < 1) :
    Motion.response x = responseAt x (Motion.size x) := by
  let z := x.2.1
  have hd : 0 < Chart.d z := Chart.scale_pos hz hu
  have hm : 0 < 1 - z := sub_pos.mpr hu
  have hp : 0 < 1 + z := by linarith only [hz]
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have he : 4 * z / (1 - z ^ 2) ^ 2 = Chart.d z ^ 2 :=
    ((eq_div_iff (pow_ne_zero _ hh.ne')).mpr (Chart.scale hz hu)).symm
  let p := 3 * z * Motion.size x - Chart.K (E x.1) (M x.1) z x.2.2
  let q := (3 * z ^ 2 - 1) * Motion.size x - 2 * Chart.K (E x.1) (M x.1) z x.2.2 * z + H x.1 z
  let r := (z ^ 3 - z) * Motion.size x + Chart.K (E x.1) (M x.1) z x.2.2 * (1 - z ^ 2) +
    H x.1 z * z + K x.1 z
  let D := fun u : ℝ => p * u + 2 * q + 3 * r / u
  let DD := fun u : ℝ => -p * u ^ 3 + 3 * r * u
  let c : Variation := ⟨0, Motion.size x, Chart.d z * p, Chart.d z ^ 2 * q, Chart.d z ^ 3 * r⟩
  have hd₁ (u : ℝ) (hn : u ≠ 0) : c.D (1 / (Chart.d z * u)) = Chart.d z ^ 2 * D u := by
    simp only [c, Variation.D, D, neg_zero, zero_div, zero_add]
    field_simp
  have hd₂ (u : ℝ) (hn : u ≠ 0) : c.DD (1 / (Chart.d z * u)) = Chart.d z ^ 4 * DD u := by
    simp only [c, Variation.DD, DD, mul_zero, zero_div, zero_sub]
    field_simp
  change E x.1 * c.DD (Chart.L z) - M x.1 * c.DD (Chart.R z) -
    (c.D (Chart.L z) ^ 2 - c.D (Chart.R z) ^ 2) / 2 =
    (4 * z / (1 - z ^ 2) ^ 2) ^ 2 * (E x.1 * DD (1 - z) - M x.1 * DD (-(1 + z)) -
      (D (1 - z) ^ 2 - D (-(1 + z)) ^ 2) / 2)
  have hr : Chart.R z = 1 / (Chart.d z * -(1 + z)) := by rw [Chart.R, mul_neg, div_neg]
  rw [he, Chart.L, hr, hd₁ _ hm.ne', hd₁ _ (neg_ne_zero.mpr hp.ne'),
    hd₂ _ hm.ne', hd₂ _ (neg_ne_zero.mpr hp.ne')]
  ring

theorem K_zero (hz : 0 < z) (hu : z < 1) :
    Chart.K (E t) (M t) z (zeroT t z) = 0 := by
  have hm : 0 < 1 - z := sub_pos.mpr hu
  have hp : 0 < 1 + z := by linarith
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  unfold Chart.K zeroT Chart.H Chart.J E M
  field_simp
  ring

theorem responseAt_zero (hz : 0 < z) (hu : z < 1) :
    responseAt (t, z, zeroT t z) 0 = zeroG t z := by
  have hm : 0 < 1 - z := sub_pos.mpr hu
  have hp : 0 < 1 + z := by linarith
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have hn : M t ^ 2 = Real.exp (-t) := square (-t)
  simp only [responseAt, K_zero hz hu, mul_zero, zero_mul, zero_add, add_zero, sub_zero, neg_zero,
    Chart.H, Chart.J, zeroG, ← square t, ← hn]
  field_simp
  ring

theorem responseAt_cont {x : Point} {A : ℝ} (hz : 0 < x.2.1) (hu : x.2.1 < 1) :
    ContinuousAt (fun u : Point × ℝ => responseAt u.1 u.2) (x, A) := by
  have hm : 0 < 1 - x.2.1 := sub_pos.mpr hu
  have hp : 0 < 1 + x.2.1 := by linarith
  have hh : 0 < 1 - x.2.1 ^ 2 := by nlinarith only [hz, hu]
  have hn : -(1 + x.2.1) ≠ 0 := neg_ne_zero.mpr hp.ne'
  simp only [responseAt, Chart.K, Chart.H, Chart.J, E, M]
  fun_prop (disch := positivity)

theorem G_zero (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto Motion.response (𝓝[lowerStrip] (t, z, zeroT t z)) (𝓝 (zeroG t z)) := by
  have hl := (endpoints ht).1.trans hz.1
  have hr := hz.2.trans (endpoints ht).2.2
  have h := (responseAt_cont (x := (t, z, zeroT t z)) (A := 0) hl hr).tendsto.comp
    (continuousWithinAt_id.prodMk_nhds (size_zero ht hz))
  change Tendsto (fun u : Point => responseAt u (Motion.size u)) _
    (𝓝 (responseAt (t, z, zeroT t z) 0)) at h
  rw [responseAt_zero hl hr] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨q⟩ := lower_match hx
  exact (response_at q.c.z_pos q.c.z_lt_one).symm

def ratioForce (x : Point) := Motion.size x / (Motion.coeff x).a₁ / (Motion.L x - Motion.R x)

theorem ratioForce_eq {x : Point} (q : Motion.Match x) :
    ratioForce x = (1 - x.2.1 ^ 2) / (2 * (3 * x.2.1 - sectionB x)) := by
  let z := x.2.1
  have hm : 0 < 1 - z := sub_pos.mpr q.c.z_lt_one
  have hp : 0 < 1 + z := by linarith only [q.c.z_pos]
  have hD : 0 < Chart.d z := Chart.scale_pos q.c.z_pos q.c.z_lt_one
  have hA := q.c.a₀_pos
  rw [ratioForce, (section_params q).2]
  change Motion.size x / (Chart.d z * (3 * z * Motion.size x - Chart.K (E x.1) (M x.1) z x.2.2)) /
    (Chart.L z - Chart.R z) = (1 - z ^ 2) / (2 * (3 * z - q.c.b))
  have hb : Chart.K (E x.1) (M x.1) z x.2.2 = q.c.a₀ * q.c.b := q.data.2.2
  have hs : Motion.size x = q.c.a₀ := q.size_eq
  rw [hb, hs, show 3 * z * q.c.a₀ - q.c.a₀ * q.c.b = q.c.a₀ * (3 * z - q.c.b) by ring]
  by_cases he : 3 * z - q.c.b = 0
  · simp [he]
  unfold Chart.L Chart.R
  field_simp
  ring

theorem velocity_eq (x : Point) :
    Motion.velocity x = (1 - x.2.1 ^ 2) / 2 - 2 * x.2.1 * ratioForce x := by
  unfold Motion.velocity ratioForce
  ring

theorem ratioForce_pos {x : Point} (hx : x ∈ lowerStrip) : 0 < ratioForce x := by
  obtain ⟨q⟩ := lower_match hx
  obtain ⟨r⟩ := reflected hx.1.1 hx.1.2
  have hb : sectionB x < 0 :=
    Chart.branch_negative r.toSection.sigma r.negative ((section_params q).1.symm ▸ q.c.w.a_pos)
  rw [ratioForce_eq q]
  have hz := q.c.z_pos
  exact div_pos q.section_data.h_pos (by linarith)

theorem ratioForce_zero (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto ratioForce (𝓝[lowerStrip] (t, z, zeroT t z)) (𝓝 0) := by
  let l := 𝓝[lowerStrip] (t, z, zeroT t z)
  have hu : Tendsto (fun u : Point => (1 - u.2.1 ^ 2) / 2) l (𝓝 ((1 - z ^ 2) / 2)) :=
    ((continuous_const.sub (continuous_snd.fst.pow 2)).div_const 2).continuousAt.continuousWithinAt
  have hv : Tendsto (fun u : Point => 3 * u.2.1 - sectionB u) l atTop := by
    apply tendsto_atTop_mono' l _ (branch_large ht hz)
    filter_upwards [self_mem_nhdsWithin] with u hp
    have hh : 0 < u.2.1 := (endpoints hp.1.1).1.trans hp.1.2.1
    linarith
  apply (hu.div_atTop hv).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨q⟩ := lower_match hx
  rw [ratioForce_eq q, div_div]

theorem velocity_zero (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Tendsto Motion.velocity (𝓝[lowerStrip] (t, z, zeroT t z)) (𝓝 ((1 - z ^ 2) / 2)) := by
  have he : Tendsto (fun u : Point => u.2.1) (𝓝[lowerStrip] (t, z, zeroT t z)) (𝓝 z) :=
    continuous_snd.fst.continuousAt.continuousWithinAt
  simpa only [← velocity_eq, mul_zero, sub_zero] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)).div_const 2).sub
      ((he.const_mul 2).mul (ratioForce_zero ht hz))

end FourCycles.Cubic.Strip
