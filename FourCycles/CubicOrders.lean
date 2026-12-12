module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import FourCycles.Dilation
public import FourCycles.CubicBranches

@[expose] public section

/-!
# The derivative order in the reflected comparison

At a simultaneous match the two sections can be translated and scaled
so that the speeds and the forces there agree. Duration is unchanged.
The slope-order test here works on these normalized profiles. It uses
the ordinary-flight energy and clock equations in elapsed height.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Cubic
namespace Reflected

open Excursion

variable {W V : ℝ → ℝ} {v : Flight W} {w : Flight V}

/-- Matched nonidentical ordinary flights must exhibit both force orders. -/
theorem both_orders (hm : v.Match w)
    (hne : ∃ x ∈ Ioo 0 (min v.h w.h), W x ≠ V x) :
    (∃ x ∈ Ioo 0 (min v.h w.h), V x < W x) ∧
    (∃ x ∈ Ioo 0 (min v.h w.h), W x < V x) := by
  obtain ⟨x, hx, hne⟩ := hne
  constructor
  · by_contra! h
    rw [min_comm] at h hx
    exact hne (hm.symm.eq_on_of_le h hx)
  · by_contra! h
    exact hne (hm.eq_on_of_le h hx).symm

/-- A negative derivative may be followed by zeros but not by a
positive derivative. -/
def Downward (A B : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ x y, 0 < x → x < y → y < h → A x < B x → A y ≤ B y

private theorem neg_slope {F : ℝ → ℝ} {a b h : ℝ}
    (hf : ContinuousOn F (Icc 0 h)) (hd : DifferentiableOn ℝ F (Ioo 0 h))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ h) (hneg : F b < F a) :
    ∃ t ∈ Ioo a b, deriv F t < 0 := by
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope F hab (hf.mono (Icc_subset_Icc ha hb))
    (hd.mono (Ioo_subset_Ioo ha hb))
  exact ⟨t, ht, he.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr hneg) (sub_pos.mpr hab))⟩

/-- If the slope gap can only switch downwards, any drop in the
force gap is irreversible. -/
theorem irreversible {F : ℝ → ℝ} {h a b c : ℝ}
    (hf : ContinuousOn F (Icc 0 h)) (hd : DifferentiableOn ℝ F (Ioo 0 h))
    (hs : Downward (deriv F) (fun _ => 0) h)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ h)
    (hneg : F b < F a) : F c ≤ F b := by
  obtain ⟨x, hx, hx'⟩ := neg_slope hf hd ha hab (hbc.le.trans hc) hneg
  by_contra! hn
  obtain ⟨y, hy, hy'⟩ := neg_slope hf.neg hd.neg (ha.trans hab.le) hbc hc (neg_lt_neg hn)
  change deriv (-F) y < 0 at hy'
  rw [deriv.neg, neg_lt_zero] at hy'
  exact (hs x y (ha.trans_lt hx.1) (hx.2.trans hy.1) (hy.2.trans_le hc) hx').not_gt hy'

/-- In Theorem 4.11 the slope difference switches only downwards
under the assumed order at the test section.
Matched speeds exclude an everywhere ordered pair of forces. At the
resulting crossing strict duration order follows from Lemma 4.10. -/
theorem duration_of_downward (hm : v.Match w)
    (h0 : W 0 = V 0) (hne : ∃ x ∈ Ioo 0 (min v.h w.h), W x ≠ V x)
    (hcont : ContinuousOn (W - V) (Icc 0 (min v.h w.h)))
    (hdW : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ W x)
    (hdV : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ V x)
    (hs : Downward (deriv W) (deriv V) (min v.h w.h))
    (hp : ∀ x ∈ Ioo 0 (min v.h w.h), 0 < W x)
    (hc : ∀ x ∈ Ioo 0 (min v.h w.h), deriv W x < deriv V x → ConcaveOn ℝ (Icc x v.h) W) :
    w.duration < v.duration := by
  let F := W - V
  let H := min v.h w.h
  have hf : ContinuousOn F (Icc 0 H) := hcont
  have hd : DifferentiableOn ℝ F (Ioo 0 H) :=
    fun x hx => ((hdW x hx).sub (hdV x hx)).differentiableWithinAt
  have hd' (x : ℝ) (hx : x ∈ Ioo 0 H) : deriv F x = deriv W x - deriv V x :=
    ((hdW x hx).hasDerivAt.sub (hdV x hx).hasDerivAt).deriv
  have hs' : Downward (deriv F) (fun _ => 0) H := by
    intro x y hx hxy hy hn
    rw [hd' x ⟨hx, hxy.trans hy⟩, sub_neg] at hn
    rw [hd' y ⟨hx.trans hxy, hy⟩]
    exact sub_nonpos.mpr (hs x y hx hxy hy hn)
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := both_orders hm hne
  have he : F 0 = 0 := sub_eq_zero.mpr h0
  have hxpos : 0 < F x := sub_pos.mpr hx'
  have hyneg : F y < 0 := sub_neg.mpr hy'
  have hxy : x < y := by
    rcases lt_trichotomy x y with h | rfl | h
    · exact h
    · exact (hxpos.not_ge hyneg.le).elim
    · have hle := irreversible hf hd hs' le_rfl hy.1 h hx.2.le (by rw [he]; exact hyneg)
      linarith only [hxpos, hyneg, hle]
  obtain ⟨c, ⟨hxc, hcy⟩, hc0⟩ := intermediate_value_Icc' hxy.le
    (hf.mono (Icc_subset_Icc hx.1.le hy.2.le)) (show 0 ∈ Icc (F y) (F x) from ⟨hyneg.le, hxpos.le⟩)
  have hxc' : x < c := lt_of_le_of_ne hxc (fun h => hxpos.ne' (h ▸ hc0))
  have hcm : c ∈ Ioo 0 H := ⟨hx.1.trans hxc', hcy.trans_lt hy.2⟩
  have hdrop : F c < F x := hc0 ▸ hxpos
  have hbefore (u : ℝ) (hu : u ∈ Ioo 0 c) : V u ≤ W u := by
    by_contra! hn
    have hneg : F u < F 0 := by rw [he]; exact sub_neg.mpr hn
    have hle := irreversible hf hd hs' le_rfl hu.1 hu.2 hcm.2.le hneg
    linarith only [hc0, hneg, he, hle]
  have hafter (u : ℝ) (hu : u ∈ Ioo c H) : W u ≤ V u := by
    have hle := irreversible hf hd hs' hx.1.le hxc' hu.1 hu.2.le hdrop
    exact sub_nonpos.mp (hle.trans_eq hc0)
  obtain ⟨r, hr, hr'⟩ := neg_slope hf hd hx.1.le hxc' hcm.2.le hdrop
  have hr0 : r ∈ Ioo 0 H := ⟨hx.1.trans hr.1, hr.2.trans hcm.2⟩
  rw [hd' r hr0, sub_neg] at hr'
  let q : v.WeakSwitch w :=
    ⟨c, hcm.1, hcm.2.trans_le (min_le_left _ _), hcm.2.trans_le (min_le_right _ _),
      hbefore, ⟨x, ⟨hx.1, hxc'⟩, hx'⟩, hafter⟩
  exact q.concave_dilation hm ((hc r hr0 hr').subset (Icc_subset_Icc_left hr.2.le)
    (convex_Icc _ _)) (hp _ hcm)

/-- The transformed slope in the reflected comparison. -/
def power (s : ℝ) := (s - 2 / 9) ^ (-(2 / 3 : ℝ))

theorem power_le {x y : ℝ} (hx : 2 / 9 < x) (hy : 2 / 9 < y) :
    power x ≤ power y ↔ y ≤ x := by
  unfold power
  rw [Real.rpow_le_rpow_iff_of_neg (sub_pos.mpr hx) (sub_pos.mpr hy) (by norm_num)]
  exact sub_le_sub_iff_right _

/-- The first part of the profile is above the comparison slope up to
a maximum or the initial height. Beyond it the power tests only need to
apply up to each point of positive slope gap. -/
structure Shape (A B : ℝ → ℝ) (h : ℝ) where
  peak : ℝ
  peak_nonneg : 0 ≤ peak
  initial : ∀ x ∈ Icc 0 peak, B x ≤ A x
  tests : ∀ y, peak < y → y < h → B y < A y →
    (∀ x ∈ Icc peak y, 2 / 9 < A x ∧ 2 / 9 < B x) ∧
    ConvexOn ℝ (Icc peak y) (power ∘ A) ∧ ConcaveOn ℝ (Icc peak y) (power ∘ B)

/-- A concave power minus a convex one has convex superlevel sets.
The power reverses slope order, so a negative slope gap cannot recover. -/
theorem Shape.downward {A B : ℝ → ℝ} {h : ℝ} (p : Shape A B h) : Downward A B h := by
  intro x y hx hxy hy hx'
  by_contra! hn
  have hpx : p.peak < x := by
    by_contra! hl
    exact hx'.not_ge (p.initial x ⟨hx.le, hl⟩)
  have hpy := hpx.trans hxy
  obtain ⟨hpos, hc, hd⟩ := p.tests y hpy hy hn
  have hp0 : p.peak ∈ Icc p.peak y := ⟨le_rfl, hpy.le⟩
  have hy0 : y ∈ Icc p.peak y := ⟨hpy.le, le_rfl⟩
  have hx0 : x ∈ Icc p.peak y := ⟨hpx.le, hxy.le⟩
  have h₁ := (power_le (hpos _ hp0).1 (hpos _ hp0).2).mpr (p.initial _ ⟨p.peak_nonneg, le_rfl⟩)
  have h₂ := (power_le (hpos _ hy0).1 (hpos _ hy0).2).mpr hn.le
  have h := ((hd.sub hc).convex_ge 0).ordConnected.out
    ⟨hp0, sub_nonneg.mpr h₁⟩ ⟨hy0, sub_nonneg.mpr h₂⟩ hx0
  exact hx'.not_ge ((power_le (hpos _ hx0).1 (hpos _ hx0).2).mp (sub_nonneg.mp h.2))

/-- The test at a stationary match in Theorem 4.11. The shape premises
are only required under the hypothetical contrary slope order. With
the speeds and duration matched that order is impossible. -/
theorem slope_order (hm : v.Match w) (ht : v.duration = w.duration)
    (h0 : W 0 = V 0) (hne : ∃ x ∈ Ioo 0 (min v.h w.h), W x ≠ V x)
    (hcont : ContinuousOn (W - V) (Icc 0 (min v.h w.h)))
    (hdW : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ W x)
    (hdV : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ V x)
    (hp : ∀ x ∈ Ioo 0 (min v.h w.h), 0 < W x)
    (hshape : deriv V 0 ≤ deriv W 0 →
      ∃ p : Shape (deriv W) (deriv V) (min v.h w.h), ConcaveOn ℝ (Icc p.peak v.h) W) :
    deriv W 0 < deriv V 0 := by
  by_contra! h
  obtain ⟨p, hc⟩ := hshape h
  apply (not_lt.mpr ht.le)
  apply duration_of_downward hm h0 hne hcont hdW hdV p.downward hp
  intro x hx hl
  have hpx : p.peak < x := by
    by_contra! hn
    exact hl.not_ge (p.initial x ⟨hx.1.le, hn⟩)
  exact hc.subset (Icc_subset_Icc_left hpx.le) (convex_Icc _ _)

/-- Rate of speed asymmetry; R is the force divided by total speed. -/
def rate (z R : ℝ → ℝ) (t : ℝ) := (1 - z t ^ 2) / 2 - 2 * z t * R t

/-- The two frozen-profile response equations needed at a stationary
match. `S` is the force slope at the current section. -/
structure ResponseAt (z R : ℝ → ℝ) (t S : ℝ) : Prop where
  z_eq : deriv z =ᶠ[𝓝 t] rate z R
  z_diff : DifferentiableAt ℝ z t
  R_eq : HasDerivAt R (-(1 - z t ^ 2) * S / 4 - R t ^ 2) t

theorem ResponseAt.second {z R : ℝ → ℝ} {t S : ℝ} (h : ResponseAt z R t S) :
    HasDerivAt (deriv z) (-(z t + 2 * R t) * deriv z t +
      z t * (1 - z t ^ 2) * S / 2 + 2 * z t * R t ^ 2) t := by
  have hv := h.z_diff.hasDerivAt
  have hd := (((hv.pow 2).const_sub 1).div_const 2).sub ((hv.const_mul 2).mul h.R_eq)
  change HasDerivAt (rate z R) _ t at hd
  apply (hd.congr_of_eventuallyEq h.z_eq).congr_deriv
  ring

/-- Agreement of z and its rate implies agreement of the normalized
force, and the difference of the second derivatives depends only on
the force slopes. -/
theorem rate_contact {z zm R Rm : ℝ → ℝ} {t S Sm : ℝ}
    (h : ResponseAt z R t S) (hm : ResponseAt zm Rm t Sm)
    (hz : z t = zm t) (hd : deriv z t = deriv zm t) (hp : 0 < z t) :
    R t = Rm t ∧ HasDerivAt (deriv z - deriv zm) (z t * (1 - z t ^ 2) * (S - Sm) / 2) t := by
  have hh : rate z R t = rate zm Rm t := by
    rw [← h.z_eq.eq_of_nhds, ← hm.z_eq.eq_of_nhds, hd]
  unfold rate at hh
  rw [← hz] at hh
  have he : R t = Rm t := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [hh]
  refine ⟨he, (h.second.sub hm.second).congr_deriv ?_⟩
  rw [← hz, ← hd, ← he]
  ring

/-- Data after shifting and rescaling two flights at a stationary match.
`W` denotes the second profile (the cubic model or the right wing),
`V` the first profile. The sign σ puts the tested and model profiles
in the correct order. -/
structure Test (σ S Sm : ℝ) where
  W : ℝ → ℝ
  V : ℝ → ℝ
  v : Flight W
  w : Flight V
  speeds : v.Match w
  time : v.duration = w.duration
  section_eq : W 0 = V 0
  slopes : σ * (S - Sm) = deriv V 0 - deriv W 0
  different : ∃ x ∈ Ioo 0 (min v.h w.h), W x ≠ V x
  cont : ContinuousOn (W - V) (Icc 0 (min v.h w.h))
  diffW : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ W x
  diffV : ∀ x ∈ Ioo 0 (min v.h w.h), DifferentiableAt ℝ V x
  positive : ∀ x ∈ Ioo 0 (min v.h w.h), 0 < W x
  shape : deriv V 0 ≤ deriv W 0 →
    ∃ p : Shape (deriv W) (deriv V) (min v.h w.h), ConcaveOn ℝ (Icc p.peak v.h) W

theorem Test.pos {σ S Sm : ℝ} (p : Test σ S Sm) : 0 < σ * (S - Sm) := by
  rw [p.slopes, sub_pos]
  exact slope_order p.speeds p.time p.section_eq p.different p.cont p.diffW p.diffV p.positive p.shape

variable {M : ℝ → ℝ} {E : ℝ} {a : Arc M E} {K : ℝ → ℝ → ℝ → ℝ}

/-- `g` is the model velocity in asymmetry as a smooth function of
the three data coordinates. It changes model with the tested path. -/
def H (a : Arc M E) (g : ℝ × ℝ × ℝ → ℝ) (σ t : ℝ) : ℝ :=
  σ * (deriv a.z t - g (t, a.z t, a.T t))

/-- The smooth rate g agrees with the speed of the frozen model in a
neighborhood along its own trajectory. -/
structure MatchAt (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ)
    (g : ℝ × ℝ × ℝ → ℝ) (σ t : ℝ) extends Fixed a K t where
  actual_rate : ℝ → ℝ
  model_rate : ℝ → ℝ
  S : ℝ
  Sm : ℝ
  actual_eq : ResponseAt a.z actual_rate t S
  model_eq : ResponseAt zm model_rate t Sm
  smooth_rate : DifferentiableAt ℝ g (t, a.z t, a.T t)
  frozen : (fun u => g (u, zm u, Tm u)) =ᶠ[𝓝 t] deriv zm
  bounds : 0 < a.z t ∧ a.z t < 1
  test : actual_rate t = model_rate t → Nonempty (Test σ S Sm)

variable {g : ℝ × ℝ × ℝ → ℝ} {σ t : ℝ}

theorem MatchAt.value (p : MatchAt a K g σ t) :
    H a g σ t = σ * (deriv a.z t - deriv p.zm t) := by
  have h := p.frozen.eq_of_nhds
  change g (t, p.zm t, p.Tm t) = deriv p.zm t at h
  rw [p.zm_eq, p.Tm_eq] at h
  rw [H, h]

theorem MatchAt.moving (p : MatchAt a K g σ t) :
    HasDerivAt (H a g σ)
      (σ * (deriv (deriv a.z - deriv p.zm) t -
        Quarter.slope g t (a.z t) (a.T t) * (deriv a.z t - deriv p.zm t))) t := by
  have hm := p.first_model
  rw [p.zm_eq, p.Tm_eq, ← p.first.deriv] at hm
  have h := Quarter.moving_derivative p.smooth_rate p.smooth_z p.first.differentiableAt
    p.smooth_zm hm p.zm_eq p.Tm_eq
  rw [p.frozen.deriv_eq] at h
  have hz := p.actual_eq.second.differentiableAt.hasDerivAt
  have hzm := p.model_eq.second.differentiableAt.hasDerivAt
  rw [(hz.sub hzm).deriv]
  apply ((hz.sub h).const_mul σ).congr_deriv
  ring

/-- Theorem 4.11 at a zero of H. The moving and frozen
model-rate derivatives coincide because the two data paths are tangent. -/
theorem MatchAt.crossing (p : MatchAt a K g σ t) (hσ : σ ≠ 0) (h0 : H a g σ t = 0) :
    deriv (H a g σ) t = a.z t * (1 - a.z t ^ 2) * (σ * (p.S - p.Sm)) / 2 ∧
      0 < deriv (H a g σ) t := by
  rw [p.value] at h0
  have he : deriv a.z t = deriv p.zm t := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hσ)
  obtain ⟨hr, hd⟩ := rate_contact p.actual_eq p.model_eq p.zm_eq.symm he p.bounds.1
  obtain ⟨q⟩ := p.test hr
  have hp := q.pos
  have hz := p.bounds.1
  have hsq : 0 < 1 - a.z t ^ 2 := by nlinarith only [hz, p.bounds.2]
  have h : deriv (H a g σ) t = a.z t * (1 - a.z t ^ 2) * (σ * (p.S - p.Sm)) / 2 := by
    rw [p.moving.deriv, hd.deriv, he]
    ring
  exact ⟨h, h.symm ▸ (by positivity)⟩

/-- At the matched turn the first two response matches determine
the leading coefficient of the asymmetry rate difference. -/
theorem initial_coefficient {α β e : ℝ} (hz : α + β + e = 0)
    (hT : α + β / 3 + e / 5 = 0) :
    3 * α + 5 * β + 7 * e = 8 * e / 5 := by linarith only [hz, hT]

/-- Possible starts in a reflected model interval. At an initial match
the normalized asymmetry rate has positive leading coefficient.
Reentry on the right has a positive limit. A weak inequality at an
earlier interior point also suffices, as used at the borderline slope. -/
inductive Entry (h : ℝ → ℝ) (t : ℝ) : ℝ → Prop where
  | turn (α β e : ℝ) (positive : 0 < e) (asymmetry : α + β + e = 0)
      (variation : α + β / 3 + e / 5 = 0)
      (leading : Tendsto (fun x => h x / x ^ 6) (𝓝[>] 0) (𝓝 (3 * α + 5 * β + 7 * e))) :
      Entry h t 0
  | reentry {s : ℝ} (u : ℝ) (positive : 0 < u) (limit : Tendsto h (𝓝[>] s) (𝓝 u)) :
      Entry h t s
  | interior {s : ℝ} (u : ℝ) (inside : u ∈ Ioo s t) (nonneg : 0 ≤ h u) : Entry h t s

lemma Entry.earlier {h : ℝ → ℝ} {s t : ℝ} (he : Entry h t s) (hst : s < t) :
    ∃ u ∈ Ioo s t, 0 ≤ h u := by
  cases he with
  | turn α β e hp ha hv hl =>
    rw [initial_coefficient ha hv] at hl
    obtain ⟨u, hu, hu'⟩ := Quarter.positive_near_turn hst (by positivity) hl
    exact ⟨u, hu, hu'.le⟩
  | reentry u hp hl =>
    have hs : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s t := Ioo_mem_nhdsGT hst
    obtain ⟨x, hx, hx'⟩ := (hs.and (hl.eventually (eventually_gt_nhds hp))).exists
    exact ⟨x, hx, hx'.le⟩
  | interior u hu hn => exact ⟨u, hu, hn⟩

/-- A smooth interval in the middle branch, up to the test time. The
individual model may change at each point of this interval. -/
structure Region (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (σ t : ℝ) where
  g : ℝ × ℝ × ℝ → ℝ
  s : ℝ
  earlier : s < t
  data : ∀ x ∈ Ioc s t, Nonempty (MatchAt a K g σ x)
  entry : Entry (H a g σ) t s

theorem Region.positive (p : Region a K σ t) (hσ : σ ≠ 0) : 0 < H a p.g σ t := by
  obtain ⟨u, hu, hn⟩ := p.entry.earlier p.earlier
  have hsub : Icc u t ⊆ Ioc p.s t := fun _ hx => ⟨hu.1.trans_le hx.1, hx.2⟩
  let h := H a p.g σ
  have hd (x : ℝ) (hx : x ∈ Icc u t) : DifferentiableAt ℝ h x := by
    obtain ⟨q⟩ := p.data x (hsub hx)
    exact q.moving.differentiableAt
  have hc (x : ℝ) (hx : x ∈ Icc u t) (h0 : h x = 0) : 0 < deriv h x := by
    obtain ⟨q⟩ := p.data x (hsub hx)
    exact (q.crossing hσ h0).2
  have hcont : ContinuousOn h (Icc u t) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hh := Quarter.lower_barrier hcont (fun x hx => hd x ⟨hx.1, hx.2.le⟩) hn
    (fun x hx => hc x ⟨hx.1, hx.2.le⟩)
  have ht : t ∈ Icc u t := ⟨hu.2.le, le_rfl⟩
  rcases (hh t ht).eq_or_lt with h0 | hp
  · have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (hc t ht h0.symm) h0.symm
    have hs : ∀ᶠ x in 𝓝[<] t, x ∈ Ioo u t := Ioo_mem_nhdsLT hu.2
    obtain ⟨x, hx, he⟩ := (hs.and (hsign.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_neg (sub_neg.mpr hx.2), sign_eq_neg_one_iff] at he
    exact ((hh x ⟨hx.1.le, hx.2.le⟩).not_gt he).elim
  · exact hp

theorem Region.match_strict (p : Region a K σ t) (hσ : σ ≠ 0) :
    ∃ m : Model a K t σ, deriv a.z t ≠ deriv m.zm t := by
  obtain ⟨q⟩ := p.data t ⟨p.earlier, le_rfl⟩
  have hp := p.positive hσ
  rw [q.value] at hp
  refine ⟨⟨q.toFixed, hp.le⟩, ?_⟩
  exact sub_ne_zero.mp (right_ne_zero_of_mul hp.ne')

/-- A local cover by middle intervals and the two reflected boundaries.
No order of asymmetry rates is required on the middle intervals. -/
structure Cover (a : Arc M E) (K : ℝ → ℝ → ℝ → ℝ) (σ : ℝ) : Prop where
  cont : ContinuousOn (a.gap K σ) (Ioc 0 (a.τ E))
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -A * t ^ 7 ≤ a.gap K σ t
  pieces : ∀ l r : ℝ, 0 < l → l < r → r < a.τ E → ∃ J : Finset ℝ,
    ∀ t ∈ Ioo l r, t ∉ J → Nonempty (Region a K σ t) ∨ Nonempty (ZeroForce a K t σ) ∨
      (σ = -1 ∧ Nonempty (ReflectedAffine a K t))

theorem Cover.path (h : Cover a K σ) (hσ : σ ≠ 0) : Path a K .reflected σ := by
  refine ⟨h.cont, h.initial, ?_⟩
  intro l r hl hlr hr
  obtain ⟨J, hJ⟩ := h.pieces l r hl hlr hr
  refine ⟨J, ?_⟩
  intro t ht hj
  rcases hJ t ht hj with q | p | ⟨rfl, ⟨b⟩⟩
  · obtain ⟨q⟩ := q
    obtain ⟨m, _⟩ := q.match_strict hσ
    exact .model m
  · obtain ⟨p⟩ := p
    exact .zeroForce p
  · exact .reflectedAffine b

theorem comparison {ML MR : ℝ → ℝ} {l : Arc ML E} {r : Arc MR E}
    (hl : Cover l K 1) (hr : Cover r K (-1))
    (hmid : ∃ t ∈ Ioo 0 (l.τ E), Nonempty (Region l K 1 t)) :
    BranchComparison ML MR E := by
  obtain ⟨t, ht, ⟨q⟩⟩ := hmid
  exact ⟨l, r, K, Or.inr ⟨hl.path one_ne_zero, hr.path (by norm_num),
    ⟨t, ht, q.match_strict one_ne_zero⟩⟩⟩

/-- The exact test for the sign of the second derivative of the transformed
slope at a regular point, used in Theorem 4.11. -/
theorem power_second {F : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ 2 F x) (hv : 2 / 9 < F x) :
    iteratedDeriv 2 (power ∘ F) x = (2 / 9 : ℝ) * (F x - 2 / 9) ^ (-(8 / 3 : ℝ)) *
      (5 * deriv F x ^ 2 - 3 * (F x - 2 / 9) * iteratedDeriv 2 F x) := by
  have hn := (sub_pos.mpr hv).ne'
  have hc : ContDiffAt ℝ 2 power (F x) :=
    (contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne hn
  let g := fun y : ℝ => -(2 / 3 : ℝ) * (y - 2 / 9) ^ (-(5 / 3 : ℝ))
  have he : deriv power =ᶠ[𝓝 (F x)] g := by
    filter_upwards [eventually_gt_nhds hv] with y hy
    have hd := ((hasDerivAt_id' y).sub_const (2 / 9)).rpow_const
      (p := -(2 / 3 : ℝ)) (Or.inl (sub_pos.mpr hy).ne')
    change HasDerivAt power _ y at hd
    rw [hd.deriv, show -(2 / 3 : ℝ) - 1 = -(5 / 3 : ℝ) by norm_num, one_mul]
  have hd := (((hasDerivAt_id' (F x)).sub_const (2 / 9)).rpow_const
    (p := -(5 / 3 : ℝ)) (Or.inl hn)).const_mul (-(2 / 3 : ℝ))
  change HasDerivAt g _ (F x) at hd
  have h2 : iteratedDeriv 2 power (F x) =
      (10 / 9 : ℝ) * (F x - 2 / 9) ^ (-(8 / 3 : ℝ)) := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, he.deriv_eq, hd.deriv,
      show -(5 / 3 : ℝ) - 1 = -(8 / 3 : ℝ) by norm_num]
    ring
  rw [iteratedDeriv_comp_two hc h, h2, he.eq_of_nhds]
  unfold g
  rw [show -(5 / 3 : ℝ) = -(8 / 3 : ℝ) + 1 by norm_num, Real.rpow_add_one hn]
  ring

/-- Equal turn slopes and curvatures isolate the third force derivative
in the power comparison. Here F and G denote slopes in the normalized
height coordinates, so their second derivatives are the third derivatives
of the forces. -/
theorem curvature_order {F G : ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ 2 F x) (hg : ContDiffAt ℝ 2 G y)
    (hpos : 2 / 9 < F x) (hval : F x = G y) (hderiv : deriv F x = deriv G y)
    (h : iteratedDeriv 2 (power ∘ F) x < iteratedDeriv 2 (power ∘ G) y) :
    iteratedDeriv 2 G y < iteratedDeriv 2 F x := by
  have hp := sub_pos.mpr hpos
  have ht : 0 < (2 / 9 : ℝ) * (F x - 2 / 9) ^ (-(8 / 3 : ℝ)) := by positivity
  rw [power_second hf hpos, power_second hg (hval ▸ hpos), ← hval, ← hderiv,
    mul_lt_mul_iff_right₀ ht] at h
  exact (mul_lt_mul_iff_right₀ hp).mp (by linarith only [h])

private theorem curvature_tests {a b : ℝ} {F : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 F x) :
    ((∀ x ∈ Ioo a b, 0 ≤ iteratedDeriv 2 F x) → ConvexOn ℝ (Icc a b) F) ∧
    ((∀ x ∈ Ioo a b, iteratedDeriv 2 F x ≤ 0) → ConcaveOn ℝ (Icc a b) F) := by
  have hc : ContinuousOn F (Icc a b) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ F (interior (Icc a b)) := fun x hx =>
    ((h x (interior_subset hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have he : DifferentiableOn ℝ (deriv F) (interior (Icc a b)) := by
    intro x hx
    have hx' : ContDiffAt ℝ 1 (deriv F) x := (h x (interior_subset hx)).derivWithin (by norm_num)
    exact (hx'.differentiableAt one_ne_zero).differentiableWithinAt
  constructor
  · intro ha
    apply convexOn_of_deriv2_nonneg (convex_Icc a b) hc hd he
    simpa only [interior_Icc, iteratedDeriv_eq_iterate] using ha
  · intro ha
    apply concaveOn_of_deriv2_nonpos (convex_Icc a b) hc hd he
    simpa only [interior_Icc, iteratedDeriv_eq_iterate] using ha

/-- The differential power tests of Theorem 4.11 imply the abstract
shape test. The model is permitted to have zero power curvature.
Taking the peak at zero is the case of a decreasing slope throughout. -/
def Shape.of_derivatives {A B : ℝ → ℝ} {h m : ℝ} (hm : 0 ≤ m)
    (hinit : ∀ x ∈ Icc 0 m, B x ≤ A x)
    (hdec : AntitoneOn A (Ico m h))
    (hB : ∀ x ∈ Ico m h, 2 / 9 < B x)
    (hsm : ∀ x ∈ Ico m h, 2 / 9 < A x → ContDiffAt ℝ 2 A x ∧ ContDiffAt ℝ 2 B x)
    (hcur : ∀ x ∈ Ioo m h, 2 / 9 < A x →
      0 ≤ iteratedDeriv 2 (power ∘ A) x ∧ iteratedDeriv 2 (power ∘ B) x ≤ 0) :
    Shape A B h where
  peak := m
  peak_nonneg := hm
  initial := hinit
  tests y hy hy' hg := by
    have hy0 : y ∈ Ico m h := ⟨hy.le, hy'⟩
    have hsub : Icc m y ⊆ Ico m h := fun _ hx => ⟨hx.1, hx.2.trans_lt hy'⟩
    have hp : ∀ x ∈ Icc m y, 2 / 9 < A x ∧ 2 / 9 < B x := fun x hx =>
      ⟨((hB y hy0).trans hg).trans_le (hdec (hsub hx) hy0 hx.2), hB x (hsub hx)⟩
    have hc : ∀ x ∈ Icc m y, ContDiffAt ℝ 2 (power ∘ A) x ∧ ContDiffAt ℝ 2 (power ∘ B) x := by
      intro x hx
      obtain ⟨ha, hb⟩ := hp x hx
      obtain ⟨hA, hB'⟩ := hsm x (hsub hx) ha
      exact ⟨(hA.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr ha).ne',
        (hB'.sub contDiffAt_const).rpow_const_of_ne (sub_pos.mpr hb).ne'⟩
    have hcur' (x : ℝ) (hx : x ∈ Ioo m y) :=
      hcur x ⟨hx.1, hx.2.trans hy'⟩ (hp x ⟨hx.1.le, hx.2.le⟩).1
    exact ⟨hp, (curvature_tests (fun x hx => (hc x hx).1)).1 (fun x hx => (hcur' x hx).1),
      (curvature_tests (fun x hx => (hc x hx).2)).2 (fun x hx => (hcur' x hx).2)⟩

/-- A strict contrast of transformed curvatures is enough to exclude
identical forces. -/
theorem different_of_curvatures {W V : ℝ → ℝ} {x r : ℝ} (hx : x ∈ Ioo 0 r)
    (h : iteratedDeriv 2 (power ∘ deriv W) x ≠ iteratedDeriv 2 (power ∘ deriv V) x) :
    ∃ x ∈ Ioo 0 r, W x ≠ V x := by
  by_contra! hn
  have he : W =ᶠ[𝓝 x] V := Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) (fun y hy => hn y hy)
  have he' : power ∘ deriv W =ᶠ[𝓝 x] power ∘ deriv V :=
    he.deriv.mono (fun _ hy => congrArg power hy)
  exact h (he'.iteratedDeriv_eq 2)

/-- The actual curvature coefficient is positive by the
strict power comparison against the affine model power. -/
theorem Entry.of_curvature {F G H : ℝ → ℝ} {x y t α β e : ℝ}
    (hf : ContDiffAt ℝ 2 F x) (hg : ContDiffAt ℝ 2 G y)
    (hpos : 2 / 9 < F x) (hval : F x = G y) (hderiv : deriv F x = deriv G y)
    (h : iteratedDeriv 2 (power ∘ F) x < iteratedDeriv 2 (power ∘ G) y)
    (he : e = (iteratedDeriv 2 F x - iteratedDeriv 2 G y) / (128 * 12 * 7 * 9))
    (hz : α + β + e = 0) (hT : α + β / 3 + e / 5 = 0)
    (hlim : Tendsto (fun u => H u / u ^ 6) (𝓝[>] 0) (𝓝 (3 * α + 5 * β + 7 * e))) :
    Entry H t 0 := by
  have hc := curvature_order hf hg hpos hval hderiv h
  exact .turn α β e (by rw [he]; positivity) hz hT hlim

end Reflected
end FourCycles.Cubic
