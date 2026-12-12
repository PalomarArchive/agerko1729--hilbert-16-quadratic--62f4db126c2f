module

public import FourCycles.CubicAffineChart

@[expose] public section

/-!
# The two asymmetry intervals of §4.2

The endpoints are the distinguished slope 2/9 and the
zero-variation slope. This module locates the normalized
polynomial ranges without assuming either graph is monotone.
-/

noncomputable section

namespace FourCycles.Cubic.Strip

open Set Filter Closure
open Chart (Edge)
open Motion (E M)
open scoped Topology ContDiff

def zZero (t : ℝ) := Real.tanh (t / 4)
def σ (t z : ℝ) := Chart.sigma (E t) (M t) z
def H (t z : ℝ) := Chart.H (E t) (M t) z
def K (t z : ℝ) := Chart.J (E t) (M t) z

def Ta (t z : ℝ) := Edge.affine.graph (t, z)
def Tb (t z : ℝ) := Edge.pole.graph (t, z)
def G (t z T : ℝ) := Motion.response (t, z, T)

variable {t z T : ℝ}

theorem zZero_exp (t : ℝ) : zZero t = (E t - 1) / (E t + 1) := by
  rw [zZero, E, Real.tanh_eq, Real.exp_neg, show t / 2 = t / 4 + t / 4 by ring, Real.exp_add]
  have h := Real.exp_pos (t / 4)
  field_simp

theorem endpoints (ht : 0 < t) : 0 < zStar t ∧ zStar t < zZero t ∧ zZero t < 1 := by
  rw [zStar_exp, zZero_exp]
  have h₀ : 1 < Real.exp (t / 3) := Real.one_lt_exp_iff.mpr (by positivity)
  have h₁ : Real.exp (t / 3) < E t := Real.exp_lt_exp.mpr (by linarith only [ht])
  have hE : 0 < E t := Real.exp_pos _
  refine ⟨div_pos (sub_pos.mpr h₀) (by positivity), (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  linarith only [h₁]

theorem inverse (t : ℝ) : E t * M t = 1 := by
  unfold E M
  rw [neg_div, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)]

theorem square (t : ℝ) : E t ^ 2 = Real.exp t := by
  unfold E
  rw [← Real.exp_nat_mul]
  congr 1
  ring

def gap (t : ℝ) (n : ℕ) (z : ℝ) := E t * (1 - z) ^ n - M t * (1 + z) ^ n

theorem gap_anti {n : ℕ} (hn : n ≠ 0) : StrictAntiOn (gap t n) (Icc 0 1) := by
  intro x hx y hy hxy
  have hu := pow_lt_pow_left₀ (sub_lt_sub_left hxy 1) (sub_nonneg.mpr hy.2) hn
  have hv := pow_lt_pow_left₀ (show 1 + x < 1 + y by linarith only [hxy])
    (show 0 ≤ 1 + x by linarith only [hx.1]) hn
  exact sub_lt_sub (mul_lt_mul_of_pos_left hu (Real.exp_pos _)) (mul_lt_mul_of_pos_left hv (Real.exp_pos _))

theorem star_gap (t : ℝ) : gap t 3 (zStar t) = 0 := by
  rw [gap, zStar_cube, ← square]
  linear_combination -(1 - zStar t) ^ 3 * E t * inverse t

theorem zero_gap (t : ℝ) : gap t 2 (zZero t) = 0 := by
  have hp : 0 < E t := Real.exp_pos _
  rw [gap, zZero_exp]
  field_simp
  linear_combination -4 * E t * inverse t

theorem H_bound (hz : 0 ≤ z) (hz' : z < 1) : |K t z| < H t z := by
  have h₁ := mul_pos (show 0 < E t from Real.exp_pos _) (pow_pos (sub_pos.mpr hz') 3)
  have h₂ := mul_pos (show 0 < M t from Real.exp_pos _) (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one hz) 3)
  unfold K H Chart.J Chart.H
  rw [abs_lt]
  constructor <;> linarith only [h₁, h₂]

theorem H_pos (hz : 0 ≤ z) (hz' : z < 1) : 0 < H t z := (abs_nonneg _).trans_lt (H_bound hz hz')
theorem σ_bound (hz : 0 ≤ z) (hz' : z < 1) : |σ t z| < 1 := by
  change |K t z / H t z| < 1
  rw [abs_div, abs_of_pos (H_pos hz hz'), div_lt_one (H_pos hz hz')]
  exact H_bound hz hz'

theorem gap₃ (hz : 0 ≤ z) (hz' : z < 1) : 2 * H t z * σ t z = gap t 3 z := by
  change 2 * H t z * (K t z / H t z) = _
  field_simp [(H_pos (t := t) hz hz').ne']
  unfold K Chart.J gap
  ring

theorem gap₂ (hz : 0 ≤ z) (hz' : z < 1) :
    2 * H t z * (σ t z + z) = (1 - z ^ 2) * gap t 2 z := by
  have hh := gap₃ (t := t) hz hz'
  unfold H Chart.H gap at hh ⊢
  linear_combination hh

theorem signs (ht : 0 < t) (hz : 0 ≤ z) (hu : z < 1) :
    (0 < σ t z ↔ z < zStar t) ∧ (σ t z < 0 ↔ zStar t < z) ∧
      (0 < σ t z + z ↔ z < zZero t) := by
  obtain ⟨h₀, h₁, h₂⟩ := endpoints ht
  have hs : zStar t ∈ Icc 0 1 := ⟨h₀.le, (h₁.trans h₂).le⟩
  have he : zZero t ∈ Icc 0 1 := ⟨(h₀.trans h₁).le, h₂.le⟩
  have hv : z ∈ Icc 0 1 := ⟨hz, hu.le⟩
  have hb := gap_anti (t := t) (n := 3) (by decide)
  have ha := gap_anti (t := t) (n := 2) (by decide)
  have hh : 0 < 2 * H t z := mul_pos (by norm_num) (H_pos hz hu)
  have hZ : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have hL := hb.lt_iff_gt hs hv
  have hR := hb.lt_iff_gt hv hs
  have hT := ha.lt_iff_gt he hv
  rw [star_gap t, ← gap₃ hz hu, mul_pos_iff_of_pos_left hh] at hL
  have hk : 2 * H t z * σ t z < 0 ↔ σ t z < 0 :=
    ⟨fun hx => neg_of_mul_neg_right hx hh.le, fun hx => mul_neg_of_pos_of_neg hh hx⟩
  rw [star_gap t, ← gap₃ hz hu, hk] at hR
  rw [zero_gap t, ← mul_pos_iff_of_pos_left hZ, ← gap₂ hz hu, mul_pos_iff_of_pos_left hh] at hT
  exact ⟨hL, hR, hT⟩

theorem star_neutral (ht : 0 < t) : σ t (zStar t) = 0 := by
  obtain ⟨hl, hr, _⟩ := signs ht (endpoints ht).1.le (zStar_lt_one t)
  exact le_antisymm (le_of_not_gt (fun hp => lt_irrefl _ (hl.mp hp)))
    (le_of_not_gt (fun hp => lt_irrefl _ (hr.mp hp)))

theorem ordinary (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    Nonempty (Chart.Ordinary (E t) (M t) z) := by
  have h₁ := (signs ht hz.1.le (hz.2.trans (zStar_lt_one t))).1.mpr hz.2
  have h₂ : Chart.J (E t) (M t) z ≠ 0 := by
    intro he
    simp [σ, Chart.sigma, he] at h₁
  have h : Chart.Section (E t) (M t) z :=
    ⟨Real.exp_pos _, Real.exp_pos _, hz.1, hz.2.trans (zStar_lt_one t), h₂⟩
  exact h.ordinary h₁

theorem reflected (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Nonempty (Chart.Reflected (E t) (M t) z) := by
  have hl := (endpoints ht).1.trans hz.1
  have hu := hz.2.trans (endpoints ht).2.2
  obtain ⟨_, hn, hp⟩ := signs ht hl.le hu
  have h₁ := hn.mpr hz.1
  have h₂ : Chart.J (E t) (M t) z ≠ 0 := by
    intro he
    simp [σ, Chart.sigma, he] at h₁
  have h : Chart.Section (E t) (M t) z := ⟨Real.exp_pos _, Real.exp_pos _, hl, hu, h₂⟩
  exact h.reflected h₁ (hp.mpr hz.2)

theorem ordinary_hits (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    Edge.affine.Hit (E t) (M t) z (Ta t z) ∧ Edge.pole.Hit (E t) (M t) z (Tb t z) ∧
      Tb t z < Ta t z := by
  obtain ⟨q⟩ := ordinary ht hz
  have ha := Edge.ordinary_affine q
  have hb := Edge.ordinary_pole q
  rw [Ta, Tb, ha.graph_eq, hb.graph_eq]
  exact ⟨ha, hb, q.order⟩

theorem reflected_hits (ht : 0 < t) (hz : z ∈ Ioo (zStar t) (zZero t)) :
    Edge.affine.Hit (E t) (M t) z (Ta t z) ∧ Ta t z < zeroT t z := by
  obtain ⟨q⟩ := reflected ht hz
  have ha := Edge.reflected_affine q
  rw [Ta, ha.graph_eq]
  exact ⟨ha, q.order.trans_eq q.endpoint_T⟩

/-- Propositions 4.5–4.6 for normalized polynomial data. -/
theorem allowed (ht : 0 < t) : Chart.Allowed (E t) (M t) z T ↔
    (z ∈ Ioo 0 (zStar t) ∧ T ∈ Icc (Tb t z) (Ta t z)) ∨
    (z ∈ Ioo (zStar t) (zZero t) ∧ T ∈ Ico (Ta t z) (zeroT t z)) := by
  have h₁ (hz : z ∈ Ioo 0 (zStar t)) :
      Chart.Allowed (E t) (M t) z T ↔ T ∈ Icc (Tb t z) (Ta t z) := by
    obtain ⟨q⟩ := ordinary ht hz
    rw [Ta, Tb, (Edge.ordinary_affine q).graph_eq, (Edge.ordinary_pole q).graph_eq]
    exact q.range
  have h₂ (hz : z ∈ Ioo (zStar t) (zZero t)) :
      Chart.Allowed (E t) (M t) z T ↔ T ∈ Ico (Ta t z) (zeroT t z) := by
    obtain ⟨q⟩ := reflected ht hz
    have he : Chart.Reflected.Tb (E t) (M t) z = zeroT t z := q.endpoint_T
    rw [Ta, (Edge.reflected_affine q).graph_eq, ← he]
    exact q.range
  constructor
  · intro h
    obtain ⟨p⟩ := h.1.exists_match
    obtain ⟨hl, hr, ha⟩ := signs ht p.c.z_pos.le p.c.z_lt_one
    have hn : σ t z ≠ 0 := div_ne_zero p.J_ne p.H_pos.ne'
    rcases lt_or_gt_of_ne hn with hs | hs
    · have hi : z ∈ Ioo (zStar t) (zZero t) := ⟨hr.mp hs, ha.mp (by
        by_contra! hcontr
        exact p.section_data.unattainable hs hcontr h)⟩
      exact Or.inr ⟨hi, (h₂ hi).mp h⟩
    · have hi : z ∈ Ioo 0 (zStar t) := ⟨p.c.z_pos, hl.mp hs⟩
      exact Or.inl ⟨hi, (h₁ hi).mp h⟩
  · rintro (⟨hz, hT⟩ | ⟨hz, hT⟩)
    · exact (h₁ hz).mpr hT
    · exact (h₂ hz).mpr hT

theorem graph_anti {l r : ℝ} {e : Edge}
    (h : ∀ z ∈ Ioo l r, e.Hit (E t) (M t) z (e.graph (t, z))) :
    StrictAntiOn (fun z => e.graph (t, z)) (Ioo l r) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro x hx
    exact ((h x hx).local_graph.1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  · exact fun _ hx => (h _ (interior_subset hx)).deriv_neg

theorem ordinary_graphs (ht : 0 < t) :
    StrictAntiOn (Ta t) (Ioo 0 (zStar t)) ∧ StrictAntiOn (Tb t) (Ioo 0 (zStar t)) :=
  ⟨graph_anti (fun _ hx => (ordinary_hits ht hx).1), graph_anti (fun _ hx => (ordinary_hits ht hx).2.1)⟩

theorem reflected_graph (ht : 0 < t) : StrictAntiOn (Ta t) (Ioo (zStar t) (zZero t)) :=
  graph_anti (fun _ hx => (reflected_hits ht hx).1)

def parameter (e : Edge) (t z : ℝ) := H t z / Chart.size (E t) (M t) (z, e.graph (t, z))
def a (t z : ℝ) := parameter .affine t z
def b (t z : ℝ) := parameter .pole t z
def first (t z u : ℝ) := Chart.first (E t) (M t) z u

theorem param_match {e : Edge} (q : Chart.Match (E t) (M t) z (e.graph (t, z))) :
    parameter e t z = q.c.w.a := by
  rw [parameter, q.size_eq, H, q.data.1, mul_div_cancel_left₀ _ q.c.a₀_pos.ne']

theorem pole_param (ht : 0 < t) (hz : z ∈ Ioo 0 (zStar t)) :
    0 < b t z ∧ Root.branch (σ t z) (b t z) = 3 * z ∧
      Tb t z = first t z (b t z) := by
  obtain ⟨⟨q⟩, he⟩ := (ordinary_hits ht hz).2.1
  rw [b, param_match (e := .pole) q]
  exact ⟨q.c.w.a_pos, q.coefficient_signs.2.1.mp he, q.parameter.2.1.symm⟩

theorem affine_param (h : Affine.Hit t z (Ta t z)) :
    0 < a t z ∧ Chart.P (σ t z) z (a t z) = 0 ∧ Ta t z = first t z (a t z) := by
  obtain ⟨⟨q⟩, he⟩ := h
  rw [a, param_match (e := .affine) q]
  exact ⟨q.c.w.a_pos, q.coefficient_signs.2.2.2.mp he, q.parameter.2.1.symm⟩

theorem H_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2) := by
  unfold H Chart.H E M
  fun_prop

theorem σ_cont (hz : 0 ≤ z) (hu : z < 1) : ContinuousAt (fun p : ℝ × ℝ => σ p.1 p.2) (t, z) := by
  have hc : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by unfold K Chart.J E M; fun_prop
  exact hc.continuousAt.div H_cont.continuousAt (H_pos hz hu).ne'

theorem branch_cont {c : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (hu : z < 1) :
    ContinuousAt (fun p : ℝ × ℝ => Root.branch (σ p.1 p.2) c) (t, z) := by
  have hs := Root.smooth (p := (c, σ t z * c)) (Root.branch_domain (σ_bound hz hu) hc)
  have hd : ContinuousAt (fun p : ℝ × ℝ => (c, σ p.1 p.2 * c)) (t, z) :=
    continuousAt_const.prodMk ((σ_cont hz hu).mul continuousAt_const)
  exact hs.continuousAt.comp_of_eq hd rfl

theorem neutral_branch {c : ℝ} (hc : 0 < c) : Root.branch 0 c = 0 := by
  rw [Root.branch, zero_mul]
  exact (Root.solves (by simpa using hc)).unique (Root.neutral hc)

def ordinarySet := {u : ℝ × ℝ | 0 < u.1 ∧ u.2 ∈ Ioo 0 (zStar u.1)}
def reflectedSet := {u : ℝ × ℝ | 0 < u.1 ∧ u.2 ∈ Ioo (zStar u.1) (zZero u.1)}

/-- The pole parameter goes to infinity at the neutral edge,
even while the duration varies. -/
theorem pole_star (ht : 0 < t) :
    Tendsto (fun u => b u.1 u.2) (𝓝[ordinarySet] (t, zStar t)) atTop := by
  have hz := (endpoints ht).1
  apply tendsto_atTop.mpr
  intro B
  let c := |B| + 1
  have hc : 0 < c := by unfold c; positivity
  have hB : B < c := by unfold c; linarith only [le_abs_self B]
  have hh : Root.branch (σ t (zStar t)) c < 3 * zStar t := by
    rw [star_neutral ht, neutral_branch hc]
    positivity
  have hd : ∀ᶠ p in 𝓝 (t, zStar t), Root.branch (σ p.1 p.2) c < 3 * p.2 :=
    (branch_cont hc hz.le (zStar_lt_one t)).eventually_lt (continuousAt_const.mul continuousAt_snd) hh
  filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds] with p hp he
  have hu := hp.2.2.trans (zStar_lt_one p.1)
  have hs := (signs hp.1 hp.2.1.le hu).1.mpr hp.2.2
  obtain ⟨hb, hb', _⟩ := pole_param hp.1 hp.2
  rw [← hb'] at he
  exact (hB.trans ((Root.branch_mono (σ_bound hp.2.1.le hu) hs).lt_iff_lt hc hb |>.mp he)).le

theorem pole_zero (ht : 0 < t) :
    Tendsto (fun u => b u.1 u.2) (𝓝[ordinarySet] (t, 0)) (𝓝[>] 0) := by
  have h₀ : ∀ᶠ p in 𝓝[ordinarySet] (t, (0 : ℝ)), 0 < b p.1 p.2 :=
    eventually_mem_nhdsWithin.mono (fun _ hp => (pole_param hp.1 hp.2).1)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_, ?_⟩, h₀⟩
  · intro B hB
    exact h₀.mono (fun _ hy => hB.trans hy)
  · intro c hc
    have hs := (signs ht (z := 0) le_rfl zero_lt_one).1.mpr (endpoints ht).1
    have hm := Root.branch_domain (σ_bound (t := t) (z := 0) le_rfl zero_lt_one) hc
    have hh : 3 * (0 : ℝ) < Root.branch (σ t 0) c := by
      rw [mul_zero]
      exact (Root.solves hm).pos hm (mul_pos hs hc)
    have hd : ∀ᶠ p in 𝓝 (t, (0 : ℝ)), 3 * p.2 < Root.branch (σ p.1 p.2) c :=
      (continuousAt_const.mul continuousAt_snd).eventually_lt (branch_cont hc le_rfl zero_lt_one) hh
    filter_upwards [self_mem_nhdsWithin, hd.filter_mono nhdsWithin_le_nhds] with p hp he
    have hu := hp.2.2.trans (zStar_lt_one p.1)
    have hs := (signs hp.1 hp.2.1.le hu).1.mpr hp.2.2
    obtain ⟨hb, hb', _⟩ := pole_param hp.1 hp.2
    rw [← hb'] at he
    exact ((Root.branch_mono (σ_bound hp.2.1.le hu) hs).lt_iff_lt hb hc).mp he

def both := ordinarySet ∪ reflectedSet

theorem affine_hit {p : ℝ × ℝ} (hp : p ∈ both) : Affine.Hit p.1 p.2 (Ta p.1 p.2) := by
  rcases hp with hp | hp
  · exact (ordinary_hits hp.1 hp.2).1
  · exact (reflected_hits hp.1 hp.2).1

theorem affine_order {p : ℝ × ℝ} (hp : p ∈ both) {x : ℝ} (hx : 0 < x) :
    (Chart.P (σ p.1 p.2) p.2 x < 0 → x < a p.1 p.2) ∧
    (0 < Chart.P (σ p.1 p.2) p.2 x → a p.1 p.2 < x) := by
  obtain ⟨ha, he, _⟩ := affine_param (affine_hit hp)
  rcases hp with hp | hp
  · have hu := hp.2.2.trans (zStar_lt_one p.1)
    have hs := (signs hp.1 hp.2.1.le hu).1.mpr hp.2.2
    have h := Chart.P_mono (σ_bound hp.2.1.le hu) hs hp.2.1 hu
    rw [← he, h.lt_iff_lt hx ha, h.lt_iff_lt ha hx]
    exact ⟨id, id⟩
  · have hl := (endpoints hp.1).1.trans hp.2.1
    have hu := hp.2.2.trans (endpoints hp.1).2.2
    have hs := (signs hp.1 hl.le hu).2.1.mpr hp.2.1
    have h := Chart.scaledP_mono (σ_bound hl.le hu) hs hl hu
    rw [Chart.P_eq_scaled ha, mul_eq_zero, or_iff_right ha.ne'] at he
    rw [Chart.P_eq_scaled hx]
    constructor
    · intro hn
      apply (h.lt_iff_lt hx ha).mp
      rw [he]
      exact neg_of_mul_neg_right hn hx.le
    · intro hn
      apply (h.lt_iff_lt ha hx).mp
      rw [he]
      exact pos_of_mul_pos_right hn hx.le

theorem P_cont {c : ℝ} (hc : 0 < c) (hz : 0 ≤ z) (hu : z < 1) :
    ContinuousAt (fun p : ℝ × ℝ => Chart.P (σ p.1 p.2) p.2 c) (t, z) :=
  (continuousAt_const.mul ((σ_cont hz hu).add continuousAt_snd)).add
    (((branch_cont hc hz hu).sub continuousAt_snd).mul (continuousAt_const.sub (continuousAt_snd.pow 2)))

theorem affine_star (ht : 0 < t) :
    Tendsto (fun u => a u.1 u.2) (𝓝[both] (t, zStar t)) (𝓝 (1 - zStar t ^ 2)) := by
  have hz := (endpoints ht).1
  have hu := zStar_lt_one t
  have hv : 0 < 1 - zStar t ^ 2 := by nlinarith only [hz, hu]
  have he (x : ℝ) (hx : 0 < x) : Chart.P (σ t (zStar t)) (zStar t) x =
      zStar t * (x - (1 - zStar t ^ 2)) := by
    rw [Chart.P, star_neutral ht, neutral_branch hx]
    ring
  apply tendsto_order.mpr
  constructor
  · intro u h
    obtain ⟨x, hx, hx'⟩ := exists_between (max_lt h hv)
    have hp := (le_max_right u 0).trans_lt hx
    have hh : Chart.P (σ t (zStar t)) (zStar t) x < 0 := by
      rw [he x hp]
      exact mul_neg_of_pos_of_neg hz (sub_neg.mpr hx')
    have hl := (P_cont (t := t) hp hz.le hu).eventually_lt continuousAt_const hh
    filter_upwards [self_mem_nhdsWithin, hl.filter_mono nhdsWithin_le_nhds] with p hmem hlt
    exact ((le_max_left u 0).trans_lt hx).trans ((affine_order hmem hp).1 hlt)
  · intro u h
    have hp := hv.trans h
    have hh : 0 < Chart.P (σ t (zStar t)) (zStar t) u := by
      rw [he u hp]
      exact mul_pos hz (sub_pos.mpr h)
    have hl := continuousAt_const.eventually_lt (P_cont (t := t) hp hz.le hu) hh
    filter_upwards [self_mem_nhdsWithin, hl.filter_mono nhdsWithin_le_nhds] with p hmem hlt
    exact (affine_order hmem hp).2 hlt

def datum (t z r : ℝ) := 8 * z * H t z / (1 - z ^ 2) ^ 3 *
  (3 * (σ t z + z) + 2 * r * (1 - z ^ 2))

theorem datum_star (ht : 0 < t) : datum t (zStar t) 0 = TStar t := by
  have hz := (endpoints ht).1
  have ho := sub_pos.mpr (zStar_lt_one t)
  have hh : 0 < 1 - zStar t ^ 2 := by nlinarith only [hz, ho]
  have hH : H t (zStar t) = E t * (1 - zStar t) ^ 3 := by
    have he := star_gap t
    unfold gap at he
    unfold H Chart.H
    linarith only [he]
  rw [datum, star_neutral ht, hH]
  unfold TStar E
  field_simp
  ring

theorem datum_lim {ι : Type*} {l : Filter ι} {p : ι → ℝ × ℝ} {r : ι → ℝ}
    (hz : 0 ≤ z) (hu : z < 1) (hp : Tendsto p l (𝓝 (t, z))) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => datum (p i).1 (p i).2 (r i)) l (𝓝 (datum t z 0)) := by
  have hd : 0 < 1 - z ^ 2 := by nlinarith only [hz, hu]
  have hv := (continuousAt_snd.tendsto.comp hp)
  have hh := H_cont.continuousAt.tendsto.comp hp
  have hs := (σ_cont hz hu).tendsto.comp hp
  have he := (hv.pow 2).const_sub 1
  exact ((((hv.const_mul 8).mul hh).div (he.pow 3) (pow_ne_zero _ hd.ne')).mul
    (((hs.add hv).const_mul 3).add ((hr.const_mul 2).mul he)))

theorem Tb_star (ht : 0 < t) :
    Tendsto (fun p => Tb p.1 p.2) (𝓝[ordinarySet] (t, zStar t)) (𝓝 (TStar t)) := by
  have h₀ := tendsto_inv_atTop_zero.comp (pole_star ht)
  have hz : Tendsto (fun p : ℝ × ℝ => p.2) (𝓝[ordinarySet] (t, zStar t)) (𝓝 (zStar t)) :=
    continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun p : ℝ × ℝ => 3 * p.2 / b p.1 p.2) (𝓝[ordinarySet] (t, zStar t)) (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using (hz.const_mul 3).mul h₀
  rw [← datum_star ht]
  apply (datum_lim (t := t) (p := id) (endpoints ht).1.le (zStar_lt_one t) continuousWithinAt_id.tendsto hr).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨_, he, hf⟩ := pole_param hp.1 hp.2
  rw [hf, ← he]
  rfl

theorem Ta_star (ht : 0 < t) :
    Tendsto (fun p => Ta p.1 p.2) (𝓝[both] (t, zStar t)) (𝓝 (TStar t)) := by
  have hz := (endpoints ht).1
  have hu := zStar_lt_one t
  have hv : 0 < 1 - zStar t ^ 2 := by nlinarith only [hz, hu]
  have ha := affine_star ht
  have hs : Tendsto (fun p : ℝ × ℝ => σ p.1 p.2) (𝓝[both] (t, zStar t)) (𝓝 0) := by
    have he := (σ_cont (t := t) hz.le hu).continuousWithinAt (s := both)
    simpa only [star_neutral ht] using he.tendsto
  have hr : Tendsto (fun p : ℝ × ℝ => Root.ratio (σ p.1 p.2) (a p.1 p.2))
      (𝓝[both] (t, zStar t)) (𝓝 0) := by
    have hq := Root.smooth (p := (1 - zStar t ^ 2, 0 * (1 - zStar t ^ 2))) (by simpa using hv)
    have he := (hq.continuousAt.tendsto.comp (ha.prodMk_nhds (hs.mul ha))).div ha hv.ne'
    change Tendsto _ _ (𝓝 (Root.branch 0 _ / _)) at he
    rw [neutral_branch hv, zero_div] at he
    exact he
  rw [← datum_star ht]
  apply (datum_lim (t := t) (p := id) hz.le hu continuousWithinAt_id.tendsto hr).congr'
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (affine_param (affine_hit hp)).2.2.symm

end FourCycles.Cubic.Strip
