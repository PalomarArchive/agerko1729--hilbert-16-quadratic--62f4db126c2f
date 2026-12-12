module

public import FourCycles.CubicDomain

@[expose] public section

/-!
# Coefficient ranges of the ordinary and reflected polynomial families

The result is about the closed polynomial data of §4.2. The conditions
on the coefficients are exactly those selecting the affine and pole
endpoints in Propositions 4.5 and 4.6. Reconstruction of physical
excursions and monotonicity of these endpoints in z are separate.
-/

noncomputable section

namespace FourCycles.Cubic.Closure.Chart

open Set Filter
open scoped Topology ContDiff

variable {E M z T σ a : ℝ}

def Allowed (E M z T : ℝ) : Prop :=
  Domain E M z T ∧ 0 ≤ (coeff E M z T).a₁ ∧ 0 ≤ (coeff E M z T).a₃

theorem Match.coefficient_signs (p : Match E M z T) :
    (0 ≤ (coeff E M z T).a₁ ↔ Root.branch (Chart.sigma E M z) p.c.w.a ≤ 3 * z) ∧
    ((coeff E M z T).a₁ = 0 ↔ Root.branch (Chart.sigma E M z) p.c.w.a = 3 * z) ∧
    (0 ≤ (coeff E M z T).a₃ ↔ 0 ≤ P (Chart.sigma E M z) z p.c.w.a) ∧
    ((coeff E M z T).a₃ = 0 ↔ P (Chart.sigma E M z) z p.c.w.a = 0) := by
  obtain ⟨hb, _, h₃⟩ := p.parameter
  have h₁ : p.c.coeff.a₁ = p.c.a₀ * p.c.d * (3 * z - Root.branch (Chart.sigma E M z) p.c.w.a) := by
    rw [hb]
    rfl
  rw [p.coeff_eq, h₁, h₃]
  have ha := mul_pos p.c.a₀_pos p.c.d_pos
  have hc := mul_pos p.c.a₀_pos (pow_pos p.c.d_pos 3)
  simp only [mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left hc,
    mul_eq_zero, ha.ne', hc.ne', false_or, sub_nonneg, sub_eq_zero]
  exact ⟨True.intro, eq_comm, True.intro, True.intro⟩

theorem Section.allowed (q : Section E M z) : Allowed E M z T ↔
    ∃ a, 0 < a ∧ Root.branch (Chart.sigma E M z) a ≤ 3 * z ∧
      0 ≤ P (Chart.sigma E M z) z a ∧ first E M z a = T := by
  constructor
  · rintro ⟨hd, h₁, h₃⟩
    obtain ⟨p⟩ := hd.exists_match
    exact ⟨p.c.w.a, p.c.w.a_pos, p.coefficient_signs.1.mp h₁,
      p.coefficient_signs.2.2.1.mp h₃, p.parameter.2.1⟩
  · rintro ⟨a, ha, hb, hP, rfl⟩
    obtain ⟨p, he⟩ := q.at_parameter ha
    rw [← he] at hb hP
    exact ⟨p.domain, p.coefficient_signs.1.mpr hb, p.coefficient_signs.2.2.1.mpr hP⟩

theorem P_smooth (hσ : |σ| < 1) (ha : 0 < a) : ContDiffAt ℝ ∞ (P σ z) a := by
  have h := Root.branch_smooth hσ ha
  unfold P
  fun_prop

theorem P_mono (hσ : |σ| < 1) (hs : 0 < σ) (hz : 0 < z) (hz' : z < 1) :
    StrictMonoOn (P σ z) (Ioi 0) := by
  intro u hu v hv hlt
  have h := Root.branch_mono hσ hs hu hv hlt
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  unfold P
  linarith only [mul_lt_mul_of_pos_right hlt (add_pos hs hz), mul_lt_mul_of_pos_right h hh]

theorem P_small (hσ : |σ| < 1) (hs : 0 < σ) :
    Tendsto (P σ z) (𝓝[>] 0) (𝓝 (-z * (1 - z ^ 2))) := by
  have h₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (h₀.mul_const (σ + z)).add (((Root.Limits.root_small hs hσ).sub_const z).mul_const (1 - z ^ 2))
  simpa only [zero_mul, zero_sub, zero_add] using! ht

theorem Section.first_neg (q : Section E M z) (hs : 0 < Chart.sigma E M z) (ha : 0 < a) :
    deriv (first E M z) a < 0 := by
  rw [q.first_deriv ha]
  have hz := q.lower
  have hh := q.H_pos
  have hu := q.h_pos
  exact mul_neg_of_pos_of_neg (by positivity) (Root.ratio_neg q.sigma hs ha)

theorem Section.ordinary_anti (q : Section E M z) (hs : 0 < Chart.sigma E M z) :
    StrictAntiOn (first E M z) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun _ hx => (q.first_smooth hx).continuousAt.continuousWithinAt)
  exact fun _ hx => q.first_neg hs (interior_subset hx)

structure Ordinary (E M z : ℝ) extends Section E M z where
  positive : 0 < sigma E M z
  l : ℝ
  r : ℝ
  l_pos : 0 < l
  ordered : l < r
  affine : P (sigma E M z) z l = 0
  pole : Root.branch (sigma E M z) r = 3 * z

theorem Section.ordinary (q : Section E M z) (hs : 0 < Chart.sigma E M z) :
    Nonempty (Ordinary E M z) := by
  let σ := Chart.sigma E M z
  have hz := q.lower
  have hh := q.h_pos
  obtain ⟨r, ⟨hr, he⟩, _⟩ := Root.branch_surjective hs q.sigma (show 0 < 3 * z by positivity)
  have hp : 0 < P σ z r := by
    unfold P
    rw [he]
    exact add_pos (mul_pos hr (add_pos hs hz)) (mul_pos (by linarith only [hz]) hh)
  have hlim := P_small (z := z) q.sigma hs
  have h₀ : -z * (1 - z ^ 2) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hh
  obtain ⟨u, hu, hu'⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 r from Ioo_mem_nhdsGT hr).and
    (hlim.eventually (eventually_lt_nhds h₀))).exists
  have hc : ContinuousOn (P σ z) (Icc u r) := fun _ hx =>
    (P_smooth q.sigma (hu.1.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc hu.2.le hc ⟨hu'.le, hp.le⟩
  have hlt : l < r := hl.2.lt_of_ne (by rintro rfl; linarith only [hp, hl'])
  exact ⟨⟨q, hs, l, r, hu.1.trans_le hl.1, hlt, hl', he⟩⟩

namespace Ordinary

variable (q : Ordinary E M z)

def Ta := first E M z q.l
def Tb := first E M z q.r

theorem order : q.Tb < q.Ta :=
  q.toSection.ordinary_anti q.positive q.l_pos (q.l_pos.trans q.ordered) q.ordered

theorem affine_eq : (coeff E M z q.Ta).a₃ = 0 := by
  obtain ⟨p, he⟩ := q.toSection.at_parameter q.l_pos
  apply p.coefficient_signs.2.2.2.mpr
  rw [he, q.affine]

theorem pole_eq : (coeff E M z q.Tb).a₁ = 0 := by
  obtain ⟨p, he⟩ := q.toSection.at_parameter (q.l_pos.trans q.ordered)
  apply p.coefficient_signs.2.1.mpr
  rw [he, q.pole]

/-- The exact closed first-response interval of the ordinary
polynomial family. -/
theorem range : Allowed E M z T ↔ T ∈ Icc q.Tb q.Ta := by
  have hr := q.l_pos.trans q.ordered
  have hB := Root.branch_mono q.toSection.sigma q.positive
  have hP := P_mono q.toSection.sigma q.positive q.lower q.upper
  have hT := (q.toSection.ordinary_anti q.positive).antitoneOn
  rw [q.toSection.allowed]
  constructor
  · rintro ⟨a, ha, hb, hp, rfl⟩
    have hal := (hP.le_iff_le q.l_pos ha).mp (q.affine.symm ▸ hp)
    have har := (hB.le_iff_le ha hr).mp (q.pole.symm ▸ hb)
    exact ⟨hT ha hr har, hT q.l_pos ha hal⟩
  · intro ht
    have hc : ContinuousOn (first E M z) (Icc q.l q.r) := fun _ hx =>
      (q.toSection.first_smooth (q.l_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc' q.ordered.le hc ht
    have ha' := q.l_pos.trans_le ha.1
    refine ⟨a, ha', ?_, ?_, he⟩
    · rw [← q.pole]
      exact hB.monotoneOn ha' hr ha.2
    · rw [← q.affine]
      exact hP.monotoneOn q.l_pos ha' ha.1

theorem regular (hT : T ∈ Ioc q.Tb q.Ta) : 0 < (coeff E M z T).a₁ := by
  obtain ⟨hd, h₁, _⟩ := q.range.mpr (Ioc_subset_Icc_self hT)
  obtain ⟨p⟩ := hd.exists_match
  apply h₁.lt_of_ne'
  intro he
  have ha := (Root.branch_mono q.toSection.sigma q.positive).injOn
    p.c.w.a_pos (q.l_pos.trans q.ordered) ((p.coefficient_signs.2.1.mp he).trans q.pole.symm)
  have ht := p.parameter.2.1
  rw [ha] at ht
  exact hT.1.ne ht

end Ordinary

theorem ratio_reflected {σ a : ℝ} (hσ : |σ| < 1) (hs : σ < 0) (ha : 0 < a) :
    0 < deriv (Root.ratio σ) a := by
  have he : Root.ratio (-σ) =ᶠ[𝓝 a] -Root.ratio σ := by
    filter_upwards [eventually_gt_nhds ha] with x hx
    exact Root.ratio_mirror hσ hx
  have h := Root.ratio_neg (by rwa [abs_neg]) (neg_pos.mpr hs) ha
  rwa [he.deriv_eq, deriv.neg, neg_neg_iff_pos] at h

theorem ratio_limit {σ : ℝ} (hσ : |σ| < 1) (hs : σ < 0) :
    Tendsto (Root.ratio σ) atTop (𝓝 0) := by
  have h := (Root.Limits.ratio_large (neg_pos.mpr hs) (by rwa [abs_neg])).neg
  rw [neg_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [Root.ratio_mirror hσ ha, neg_neg]

theorem Section.first_pos (q : Section E M z) (hs : Chart.sigma E M z < 0) (ha : 0 < a) :
    0 < deriv (first E M z) a := by
  rw [q.first_deriv ha]
  have hz := q.lower
  have hh := q.H_pos
  have hu := q.h_pos
  exact mul_pos (by positivity) (ratio_reflected q.sigma hs ha)

theorem Section.reflected_mono (q : Section E M z) (hs : Chart.sigma E M z < 0) :
    StrictMonoOn (first E M z) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hx => (q.first_smooth hx).continuousAt.continuousWithinAt)
  exact fun _ hx => q.first_pos hs (interior_subset hx)

def scaledP (σ z a : ℝ) := σ + z + (Root.ratio σ a - z / a) * (1 - z ^ 2)

theorem P_eq_scaled (ha : 0 < a) : P σ z a = a * scaledP σ z a := by
  unfold P scaledP Root.ratio
  field_simp

theorem scaledP_mono (hσ : |σ| < 1) (hs : σ < 0) (hz : 0 < z) (hz' : z < 1) :
    StrictMonoOn (scaledP σ z) (Ioi 0) := by
  intro u hu v hv hlt
  have h := Root.ratio_anti (by rwa [abs_neg]) (neg_pos.mpr hs) hu hv hlt
  rw [Root.ratio_mirror hσ hu, Root.ratio_mirror hσ hv, neg_lt_neg_iff] at h
  have hd := div_lt_div_of_pos_left hz hu hlt
  have hh : 0 < 1 - z ^ 2 := by nlinarith only [hz, hz']
  unfold scaledP
  linarith only [mul_lt_mul_of_pos_right (sub_lt_sub h hd) hh]

theorem scaledP_large (hσ : |σ| < 1) (hs : σ < 0) :
    Tendsto (scaledP σ z) atTop (𝓝 (σ + z)) := by
  have ht := ((ratio_limit hσ hs).sub (tendsto_inv_atTop_zero.const_mul z)).mul_const (1 - z ^ 2)
  simpa only [scaledP, div_eq_mul_inv, mul_zero, sub_zero, zero_mul, add_zero] using! ht.const_add (σ + z)

theorem branch_negative (hσ : |σ| < 1) (hs : σ < 0) (ha : 0 < a) : Root.branch σ a < 0 := by
  have h := Root.branch_domain hσ ha
  exact (Root.solves h).neg h (mul_neg_of_neg_of_pos hs ha)

structure Reflected (E M z : ℝ) extends Section E M z where
  negative : sigma E M z < 0
  below : 0 < sigma E M z + z
  l : ℝ
  l_pos : 0 < l
  affine : scaledP (sigma E M z) z l = 0

theorem Section.unattainable (q : Section E M z) (hs : Chart.sigma E M z < 0)
    (h : Chart.sigma E M z + z ≤ 0) : ¬Allowed E M z T := by
  rw [q.allowed]
  rintro ⟨a, ha, _, hp, _⟩
  have hb := branch_negative q.sigma hs ha
  unfold P at hp
  have hr : Root.branch (Chart.sigma E M z) a - z < 0 := sub_neg.mpr (hb.trans q.lower)
  linarith only [hp, mul_nonpos_of_nonneg_of_nonpos ha.le h, mul_neg_of_neg_of_pos hr q.h_pos]

theorem Section.reflected (q : Section E M z) (hs : Chart.sigma E M z < 0)
    (h : 0 < Chart.sigma E M z + z) : Nonempty (Reflected E M z) := by
  let σ := Chart.sigma E M z
  let a := z * (1 - z ^ 2) / (σ + z)
  have ha : 0 < a := div_pos (mul_pos q.lower q.h_pos) h
  have hr := branch_negative q.sigma hs ha
  have h₀ : scaledP σ z a < 0 := by
    apply neg_of_mul_neg_right _ ha.le
    rw [← P_eq_scaled ha, P]
    have he : a * (σ + z) = z * (1 - z ^ 2) := div_mul_cancel₀ _ h.ne'
    change Root.branch σ a < 0 at hr
    linarith only [he, mul_neg_of_neg_of_pos hr q.h_pos]
  obtain ⟨b, hb, hp⟩ := ((eventually_gt_atTop a).and
    ((scaledP_large q.sigma hs).eventually (eventually_gt_nhds h))).exists
  have hc : ContinuousOn (scaledP σ z) (Icc a b) := by
    intro x hx
    have hx' := ha.trans_le hx.1
    exact (continuousAt_const.add (((Root.ratio_smooth q.sigma hx').continuousAt.sub
      (continuousAt_const.div continuousAt_id hx'.ne')).mul continuousAt_const)).continuousWithinAt
  obtain ⟨l, hl, hl'⟩ := intermediate_value_Icc hb.le hc ⟨h₀.le, hp.le⟩
  exact ⟨⟨q, hs, h, l, ha.trans_le hl.1, hl'⟩⟩

namespace Reflected

variable (q : Reflected E M z)

def Ta := first E M z q.l
def Tb (E M z : ℝ) := 24 * z * H E M z * (Chart.sigma E M z + z) / (1 - z ^ 2) ^ 3

include q in
theorem first_lt (ha : 0 < a) : first E M z a < Tb E M z := by
  have h := div_neg_of_neg_of_pos (branch_negative q.toSection.sigma q.negative ha) ha
  change Root.ratio (Chart.sigma E M z) a < 0 at h
  have hz := q.lower
  have hH := q.toSection.H_pos
  have hu := q.toSection.h_pos
  have he : first E M z a = Tb E M z +
      (16 * z * H E M z / (1 - z ^ 2) ^ 2) * Root.ratio (Chart.sigma E M z) a := by
    unfold first Tb
    field_simp
    ring
  have hh : 0 < 16 * z * H E M z / (1 - z ^ 2) ^ 2 := by positivity
  rw [he]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hh h)

theorem order : q.Ta < Tb E M z := q.first_lt q.l_pos

include q in
theorem limit : Tendsto (first E M z) atTop (𝓝 (Tb E M z)) := by
  have h := ratio_limit q.toSection.sigma q.negative
  have he := ((((h.const_mul 2).mul_const (1 - z ^ 2)).const_add
    (3 * (Chart.sigma E M z + z))).const_mul (8 * z * H E M z / (1 - z ^ 2) ^ 3))
  have ht : Tb E M z = 8 * z * H E M z / (1 - z ^ 2) ^ 3 * (3 * (Chart.sigma E M z + z)) := by
    unfold Tb
    ring
  rw [ht]
  simpa only [mul_zero, zero_mul, add_zero] using! he

theorem affine_eq : (coeff E M z q.Ta).a₃ = 0 := by
  obtain ⟨p, he⟩ := q.toSection.at_parameter q.l_pos
  apply p.coefficient_signs.2.2.2.mpr
  rw [he, P_eq_scaled q.l_pos, q.affine, mul_zero]

theorem range : Allowed E M z T ↔ T ∈ Ico q.Ta (Tb E M z) := by
  have hP := scaledP_mono q.toSection.sigma q.negative q.lower q.upper
  have hT := (q.toSection.reflected_mono q.negative).monotoneOn
  rw [q.toSection.allowed]
  constructor
  · rintro ⟨a, ha, _, hp, rfl⟩
    rw [P_eq_scaled ha, mul_nonneg_iff_of_pos_left ha] at hp
    have hal := (hP.le_iff_le q.l_pos ha).mp (q.affine.symm ▸ hp)
    exact ⟨hT q.l_pos ha hal, q.first_lt ha⟩
  · intro ht
    obtain ⟨r, hr, hu⟩ := ((eventually_gt_atTop q.l).and
      (q.limit.eventually (eventually_gt_nhds ht.2))).exists
    have hc : ContinuousOn (first E M z) (Icc q.l r) := fun _ hx =>
      (q.toSection.first_smooth (q.l_pos.trans_le hx.1)).continuousAt.continuousWithinAt
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc hr.le hc ⟨ht.1, hu.le⟩
    have ha' := q.l_pos.trans_le ha.1
    refine ⟨a, ha', ?_, ?_, he⟩
    · linarith only [branch_negative q.toSection.sigma q.negative ha', q.lower]
    · rw [P_eq_scaled ha', mul_nonneg_iff_of_pos_left ha', ← q.affine]
      exact hP.monotoneOn q.l_pos ha' ha.1

theorem regular (hT : T ∈ Ico q.Ta (Tb E M z)) : 0 < (coeff E M z T).a₁ := by
  obtain ⟨hd, h₁, _⟩ := q.range.mpr hT
  obtain ⟨p⟩ := hd.exists_match
  apply h₁.lt_of_ne'
  intro he
  linarith only [branch_negative q.toSection.sigma q.negative p.c.w.a_pos,
    p.coefficient_signs.2.1.mp he, q.lower]

include q in
theorem endpoint_T : Tb E M z = 12 * z * (E / (1 + z) ^ 2 - M / (1 - z) ^ 2) := by
  have hH := q.toSection.H_pos
  have hu := q.toSection.h_pos
  have hz := q.lower
  have hh := sub_pos.mpr q.upper
  unfold Tb Chart.sigma
  field_simp
  unfold H J
  ring

end Reflected

end FourCycles.Cubic.Closure.Chart
