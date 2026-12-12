module

public import FourCycles.CubicStripZero

@[expose] public section

/-!
# Continuity of the response at neutral data

In the scaled formula the second response is affine in the constant
polynomial coefficient. Its linear part vanishes at neutral data and
nonnegativity of the cubic coefficient bounds the constant coefficient.
Thus no choice of a limiting polynomial is necessary at these data.
-/

noncomputable section

namespace FourCycles.Cubic.Strip

open Set Filter Closure
open Motion (E M Point)
open scoped Topology

variable {t z T : ℝ}

theorem zeroT_star (ht : 0 < t) : zeroT t (zStar t) = TStar t := by
  let z := zStar t
  have hm : 0 < 1 - z := sub_pos.mpr (zStar_lt_one t)
  have hp : 0 < 1 + z := by linarith only [(endpoints ht).1]
  have he : M t = E t * (1 - z) ^ 3 / (1 + z) ^ 3 := by
    apply (eq_div_iff (pow_ne_zero 3 hp.ne')).mpr
    exact (sub_eq_zero.mp (star_gap t)).symm
  change 12 * z * (E t / (1 + z) ^ 2 - M t / (1 - z) ^ 2) =
    24 * z ^ 2 * E t / (1 + z) ^ 3
  rw [he]
  field_simp
  ring

theorem zeroT_end (ht : 0 < t) : zeroT t (zZero t) = 0 := by
  let z := zZero t
  have hm : 0 < 1 - z := sub_pos.mpr (endpoints ht).2.2
  have hp : 0 < 1 + z := by linarith only [(endpoints ht).1, (endpoints ht).2.1]
  have he : E t / (1 + z) ^ 2 = M t / (1 - z) ^ 2 :=
    (div_eq_div_iff (pow_ne_zero _ hp.ne') (pow_ne_zero _ hm.ne')).mpr (sub_eq_zero.mp (zero_gap t))
  change 12 * z * (E t / (1 + z) ^ 2 - M t / (1 - z) ^ 2) = 0
  rw [he, sub_self, mul_zero]

theorem zeroT_cont (hz : 0 < z) (hu : z < 1) :
    ContinuousAt (fun p : ℝ × ℝ => zeroT p.1 p.2) (t, z) := by
  have hm : 0 < 1 - z := sub_pos.mpr hu
  unfold zeroT
  fun_prop (disch := positivity)

theorem zeroG_cont (hz : 0 < z) (hu : z < 1) :
    ContinuousAt (fun p : ℝ × ℝ => zeroG p.1 p.2) (t, z) := by
  have hm : 0 < 1 - z := sub_pos.mpr hu
  unfold zeroG
  fun_prop (disch := positivity)

theorem responseAt_affine {x : Point} (hz : 0 < x.2.1) (hu : x.2.1 < 1) (A : ℝ) :
    responseAt x A = responseAt x 0 + A * (responseAt x 1 - responseAt x 0) := by
  have hm : 0 < 1 - x.2.1 := sub_pos.mpr hu
  have hp : 0 < 1 + x.2.1 := by linarith
  have hh : 0 < 1 - x.2.1 ^ 2 := by nlinarith only [hz, hu]
  simp only [responseAt, mul_zero, mul_one, zero_add]
  field_simp
  ring

theorem responseAt_neutral (ht : 0 < t) (A : ℝ) :
    responseAt (t, zStar t, TStar t) A = zeroG t (zStar t) := by
  let z := zStar t
  have hz : 0 < z := (endpoints ht).1
  have hu : z < 1 := zStar_lt_one t
  have hm : 0 < 1 - z := sub_pos.mpr hu
  have hp : 0 < 1 + z := by linarith
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have he : M t = E t * (1 - z) ^ 3 / (1 + z) ^ 3 := by
    apply (eq_div_iff (pow_ne_zero 3 hp.ne')).mpr
    exact (sub_eq_zero.mp (star_gap t)).symm
  rw [← zeroT_star ht, ← responseAt_zero hz hu]
  change responseAt (t, z, zeroT t z) A = responseAt (t, z, zeroT t z) 0
  simp only [responseAt, K_zero hz hu, mul_zero, zero_mul, zero_add, add_zero, sub_zero, neg_zero]
  simp only [Chart.H, Chart.J, he]
  field_simp
  ring

def maxSize (x : Point) :=
  let t := x.1
  let z := x.2.1
  (Chart.K (E t) (M t) z x.2.2 * (1 - z ^ 2) + H t z * z + K t z) / (z * (1 - z ^ 2))

theorem maxSize_cont {x : Point} (hz : 0 < x.2.1) (hu : x.2.1 < 1) :
    ContinuousAt maxSize x := by
  have hh : 0 < 1 - x.2.1 ^ 2 := by nlinarith only [hz, hu]
  unfold maxSize Chart.K H K Chart.H Chart.J E M
  fun_prop (disch := positivity)

def strip := {x : Point | Chart.Allowed (E x.1) (M x.1) x.2.1 x.2.2}

theorem size_bounds {x : Point} (hx : x ∈ strip) :
    0 < Motion.size x ∧ Motion.size x ≤ maxSize x := by
  obtain ⟨q⟩ := hx.1.exists_match
  have h : 0 ≤ (Motion.coeff x).a₃ := hx.2.2
  let z := x.2.1
  have hd : 0 < Chart.d z := Chart.scale_pos q.c.z_pos q.c.z_lt_one
  have hs : Motion.size x = q.c.a₀ := q.size_eq
  refine ⟨hs.symm ▸ q.c.a₀_pos, (le_div_iff₀ (mul_pos q.c.z_pos q.section_data.h_pos)).mpr ?_⟩
  change 0 ≤ Chart.d z ^ 3 * ((z ^ 3 - z) * Motion.size x +
    Chart.K (E x.1) (M x.1) z x.2.2 * (1 - z ^ 2) + H x.1 z * z + K x.1 z) at h
  have he := (mul_nonneg_iff_of_pos_left (pow_pos hd 3)).mp h
  dsimp only [z] at he
  linarith only [he]

theorem G_star (ht : 0 < t) :
    Tendsto Motion.response (𝓝[strip] (t, zStar t, TStar t)) (𝓝 (zeroG t (zStar t))) := by
  let x : Point := (t, zStar t, TStar t)
  let l := 𝓝[strip] x
  have hz : 0 < x.2.1 := (endpoints ht).1
  have hu : x.2.1 < 1 := zStar_lt_one t
  have hr (A : ℝ) : Tendsto (fun y => responseAt y A) l (𝓝 (zeroG t (zStar t))) := by
    rw [← responseAt_neutral ht A]
    have h₁ : Tendsto (fun y : Point => (y, A)) l (𝓝 (x, A)) :=
      continuousWithinAt_id.prodMk_nhds tendsto_const_nhds
    have h₂ := (responseAt_cont (x := x) (A := A) hz hu).tendsto.comp h₁
    exact h₂
  let w := fun y : Point => responseAt y 1 - responseAt y 0
  have hd : Tendsto w l (𝓝 0) := by simpa only [sub_self] using (hr 1).sub (hr 0)
  have hc : Tendsto maxSize l (𝓝 (maxSize x)) := (maxSize_cont hz hu).continuousWithinAt
  have hb : Tendsto (fun y => maxSize y * |w y|) l (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hc.mul hd.abs
  have hA : Tendsto (fun y => Motion.size y * w y) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hb
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (size_bounds hy).1]
    exact mul_le_mul_of_nonneg_right (size_bounds hy).2 (abs_nonneg _)
  have he := (hr 0).add hA
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨m⟩ := hy.1.exists_match
  exact ((response_at m.c.z_pos m.c.z_lt_one).trans
    (responseAt_affine m.c.z_pos m.c.z_lt_one _)).symm

theorem zZero_cont : Continuous zZero := by
  have he : zZero = fun t => (E t - 1) / (E t + 1) := funext zZero_exp
  rw [he]
  unfold E
  fun_prop (disch := intro; positivity)

theorem Ta_pos (h : Affine.Hit t z T) : 0 < T := by
  obtain ⟨q⟩ := h.1
  have ha : q.c.coeff.a₃ = 0 := q.coeff_eq ▸ h.2
  have he := (q.affine_signs ha).1
  have hp : 0 < q.c.μ := one_div_pos.mpr (mul_pos (by norm_num) q.c.d_pos)
  rw [Affine.coeff_one q ha] at he
  exact (mul_pos_iff_of_pos_left hp).mp he

theorem Ta_end (ht : 0 < t) :
    Tendsto (fun p => Ta p.1 p.2) (𝓝[reflectedSet] (t, zZero t)) (𝓝 0) := by
  have h := endpoints ht
  have he := (zeroT_cont (t := t) (h.1.trans h.2.1) h.2.2).continuousWithinAt (s := reflectedSet)
  have hh : Tendsto (fun p => zeroT p.1 p.2) (𝓝[reflectedSet] (t, zZero t)) (𝓝 0) := by
    simpa only [zeroT_end ht] using he.tendsto
  apply squeeze_zero' _ _ hh
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (Ta_pos (reflected_hits hx.1 hx.2).1).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (reflected_hits hx.1 hx.2).2.le

theorem low_inverse (ht : 0 < t) (hT : T ∈ Ioo 0 (TStar t)) :
    ∃! z, z ∈ Ioo (zStar t) (zZero t) ∧ Ta t z = T := by
  have h := (endpoints ht).2.1
  have hs : Tendsto (fun x => (t, x)) (𝓝[>] (zStar t)) (𝓝[both] (t, zStar t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h] with x hx
    exact Or.inr ⟨ht, hx⟩
  have he : Tendsto (fun x => (t, x)) (𝓝[<] (zZero t)) (𝓝[reflectedSet] (t, zZero t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_const.prodMk continuousAt_id).continuousWithinAt, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h] with x hx
    exact ⟨ht, hx⟩
  obtain ⟨l, hl, h₁⟩ := ((show ∀ᶠ y in 𝓝[>] (zStar t), y ∈ Ioo (zStar t) (zZero t) from
    Ioo_mem_nhdsGT h).and (((Ta_star ht).comp hs).eventually (eventually_gt_nhds hT.2))).exists
  obtain ⟨r, hr, h₂⟩ := ((show ∀ᶠ y in 𝓝[<] (zZero t), y ∈ Ioo l (zZero t) from
    Ioo_mem_nhdsLT hl.2).and (((Ta_end ht).comp he).eventually (eventually_lt_nhds hT.1))).exists
  have hsub : Icc l r ⊆ Ioo (zStar t) (zZero t) := fun _ hx => ⟨hl.1.trans_le hx.1, hx.2.trans_lt hr.2⟩
  have hc : ContinuousOn (Ta t) (Icc l r) := by
    intro x hx
    exact ((reflected_hits ht (hsub hx)).1.local_graph.1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hr.1.le hc ⟨h₂.le, h₁.le⟩
  exact ⟨z, ⟨hsub hz, he⟩, fun u hu => (reflected_graph ht).injOn hu.1 (hsub hz) (hu.2.trans he.symm)⟩

/-- The ordinary comparison uses this continuation of the affine
inverse graph for all positive first variations. -/
def affineInverse (p : ℝ × ℝ) :=
  if h : 0 < p.1 ∧ p.2 ∈ Ioo 0 (TStar p.1) then (low_inverse h.1 h.2).choose else za p.1 p.2

theorem low_spec (ht : 0 < t) (hT : T ∈ Ioo 0 (TStar t)) :
    affineInverse (t, T) ∈ Ioo (zStar t) (zZero t) ∧ Ta t (affineInverse (t, T)) = T := by
  rw [affineInverse, dif_pos (show 0 < t ∧ T ∈ Ioo 0 (TStar t) from ⟨ht, hT⟩)]
  exact (low_inverse ht hT).choose_spec.1

theorem high_spec (hT : TStar t ≤ T) : affineInverse (t, T) = za t T := by
  rw [affineInverse, dif_neg (show ¬(0 < t ∧ T ∈ Ioo 0 (TStar t)) from fun h => h.2.2.not_ge hT)]

open scoped ContDiff

theorem low_smooth (ht : 0 < t) (hT : T ∈ Ioo 0 (TStar t)) :
    ContDiffAt ℝ ∞ affineInverse (t, T) := by
  let z := affineInverse (t, T)
  obtain ⟨hz, he⟩ := low_spec ht hT
  have hhit := (reflected_hits ht hz).1
  let p := ((t, T), z)
  let F := fun u : (ℝ × ℝ) × ℝ => Ta u.1.1 u.2 - u.1.2
  have hf : ContDiffAt ℝ ∞ F p := by
    have hh : ContDiffAt ℝ ∞ Chart.Edge.affine.graph (t, z) := hhit.local_graph.1
    have hp : ContDiffAt ℝ ∞ (fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.2)) p := by fun_prop
    exact (hh.comp p hp).sub contDiffAt_fst.snd
  have hd : deriv (fun x => F ((t, T), x)) z ≠ 0 := by
    change deriv (fun x => Ta t x - T) z ≠ 0
    rw [deriv_sub_const]
    exact hhit.deriv_neg.ne
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := Root.second_inv (hf.differentiableAt hn) hd
  let g := hf.implicitFunction hn hi
  have hg : ContDiffAt ℝ ∞ g (t, T) := hf.contDiffAt_implicitFunction hn hi
  have h₀ : g (t, T) = z := hf.implicitFunction_apply_self hn hi
  have hpos : zStar t < g (t, T) := h₀.symm ▸ hz.1
  have hlt : g (t, T) < zZero t := h₀.symm ▸ hz.2
  have hh₀ : F p = 0 := sub_eq_zero.mpr he
  have hiT : ContinuousAt (fun x : ℝ × ℝ => TStar x.1) (t, T) :=
    (TStar_cont ht).comp_of_eq continuousAt_fst rfl
  apply hg.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_const_lt ht, continuousAt_snd.eventually_const_lt hT.1,
    continuousAt_snd.eventually_lt hiT hT.2,
    (star_cont.continuousAt.comp continuousAt_fst).eventually_lt hg.continuousAt hpos,
    hg.continuousAt.eventually_lt (zZero_cont.continuousAt.comp continuousAt_fst) hlt,
    hf.eventually_apply_implicitFunction hn hi] with x hx hW hV hl hr hEq
  have h₁ := low_spec hx ⟨hW, hV⟩
  have h₂ : Ta x.1 (g x) = x.2 := sub_eq_zero.mp (hEq.trans hh₀)
  exact (reflected_graph hx).injOn h₁.1 ⟨hl, hr⟩ (h₁.2.trans h₂.symm)

theorem inv_star (e : Chart.Edge) (t : ℝ) : invGraph e (t, TStar t) = zStar t := by
  simp [invGraph]

theorem high_star (e : Chart.Edge) (ht : 0 < t) :
    ContinuousAt (invGraph e) (t, TStar t) := by
  unfold ContinuousAt
  rw [inv_star]
  let x := (t, TStar t)
  have hs : ContinuousAt (fun u : ℝ × ℝ => zStar u.1) x :=
    star_cont.continuousAt.comp continuousAt_fst
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨v, hv, hv'⟩ := exists_between (max_lt hc (endpoints ht).1)
    have hp := (le_max_right c 0).trans_lt hv
    have hhit := edge_hit e ht ⟨hp, hv'⟩
    have hg : ContinuousAt (fun u : ℝ × ℝ => e.graph (u.1, v)) x :=
      hhit.local_graph.1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
    filter_upwards [hs.eventually_const_lt hv',
      continuousAt_snd.eventually_lt hg (above e ht ⟨hp, hv'⟩)] with y hy hy'
    refine ((le_max_left c 0).trans_lt hv).trans ?_
    by_cases he : 0 < y.1 ∧ TStar y.1 < y.2
    · obtain ⟨hi, he'⟩ := inv_spec e he.1 he.2
      exact ((anti e he.1).lt_iff_gt hi ⟨hp, hy⟩).mp (he'.trans_lt hy')
    · simpa only [invGraph, dif_neg he] using hy
  · intro c hc
    filter_upwards [hs.eventually_lt_const hc] with y hy
    by_cases he : 0 < y.1 ∧ TStar y.1 < y.2
    · exact (inv_spec e he.1 he.2).1.2.trans hy
    · simpa only [invGraph, dif_neg he] using hy

theorem affineInverse_star (t : ℝ) : affineInverse (t, TStar t) = zStar t :=
  (high_spec le_rfl).trans (inv_star .affine t)

theorem affineInverse_cont_star (ht : 0 < t) : ContinuousAt affineInverse (t, TStar t) := by
  unfold ContinuousAt
  rw [affineInverse_star]
  let x := (t, TStar t)
  have hs : ContinuousAt (fun u : ℝ × ℝ => zStar u.1) x :=
    star_cont.continuousAt.comp continuousAt_fst
  have he : ContinuousAt (fun u : ℝ × ℝ => zZero u.1) x :=
    zZero_cont.continuousAt.comp continuousAt_fst
  have hh := (high_star .affine ht).tendsto
  rw [inv_star] at hh
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    filter_upwards [hs.eventually_const_lt hc, hh.eventually (eventually_gt_nhds hc)] with y h₁ h₂
    by_cases hi : 0 < y.1 ∧ y.2 ∈ Ioo 0 (TStar y.1)
    · exact h₁.trans (low_spec hi.1 hi.2).1.1
    · simpa only [affineInverse, dif_neg hi, za] using h₂
  · intro c hc
    obtain ⟨v, hv, hv'⟩ := exists_between (lt_min hc (endpoints ht).2.1)
    have hp := hv'.trans_le (min_le_right c _)
    have hhit := (reflected_hits ht ⟨hv, hp⟩).1
    have hg : ContinuousAt (fun u : ℝ × ℝ => Ta u.1 v) x :=
      hhit.local_graph.1.continuousAt.comp_of_eq (continuousAt_fst.prodMk continuousAt_const) rfl
    filter_upwards [hs.eventually_lt_const hv, he.eventually_const_lt hp,
      hg.eventually_lt continuousAt_snd (reflected_below ht ⟨hv, hp⟩),
      hh.eventually (eventually_lt_nhds hc)] with y h₁ h₂ h₃ h₄
    by_cases hi : 0 < y.1 ∧ y.2 ∈ Ioo 0 (TStar y.1)
    · obtain ⟨hr, he⟩ := low_spec hi.1 hi.2
      exact (((reflected_graph hi.1).lt_iff_gt ⟨h₁, h₂⟩ hr).mp
        (h₃.trans_eq he.symm)).trans (hv'.trans_le (min_le_left _ _))
    · simpa only [affineInverse, dif_neg hi, za] using h₄

theorem affineInverse_cont (ht : 0 < t) (hT : 0 < T) : ContinuousAt affineInverse (t, T) := by
  rcases lt_trichotomy T (TStar t) with hl | he | hr
  · exact (low_smooth ht ⟨hT, hl⟩).continuousAt
  · rw [he]
    exact affineInverse_cont_star ht
  · have h : ContinuousAt (fun x : ℝ × ℝ => TStar x.1) (t, T) :=
      (TStar_cont ht).comp_of_eq continuousAt_fst rfl
    apply (inv_smooth .affine ht hr).continuousAt.congr_of_eventuallyEq
    filter_upwards [h.eventually_lt continuousAt_snd hr] with u hu
    exact high_spec hu.le

end FourCycles.Cubic.Strip
