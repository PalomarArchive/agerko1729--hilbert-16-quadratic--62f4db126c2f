module

public import FourCycles.CubicModelWave
public import FourCycles.ComparisonProfiles
public import FourCycles.FirstBarrier
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Ordinary transformed slopes and the test on lines

A decreasing part can stop at the turn. Above the minimum,
curvature is used only where the slope is below two ninths.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r γ K d : ℝ} {p q : Wave r}

/-- The exterior inequalities in Theorems 4.8 and 4.16. -/
structure Exterior (p : Wave r) (γ : ℝ) : Prop where
  cap : γ ≤ 2/9
  below : ∀ x ∈ Ioc 0 (p.U 0), p.S x < γ
  rising : ∀ x ∈ Ioc 0 (p.U 0), 0 < deriv p.S x
  concave : ∀ x ∈ Ioo 0 (p.U 0), iteratedDeriv 2 (power p.W) x < 0

/-- Below K compare with γ. Above K the slope has one minimum d,
which may be an endpoint. -/
structure Interior (q : Wave r) (γ K d : ℝ) : Prop where
  low : 0 < K
  start : K ≤ d
  floor : ∀ x ∈ Ioc 0 (q.U 0), x ≤ K → γ ≤ q.S x
  level : K < q.U 0 → q.S K = γ
  cont : ContinuousOn q.S (Ioc 0 (q.U 0))
  falling : StrictAntiOn q.S (Icc K (min d (q.U 0)))
  rising : StrictMonoOn q.S (Icc d (q.U 0))
  convex : ∀ x ∈ Ioo d (q.U 0), q.S x < 2/9 → 0 < iteratedDeriv 2 (power q.W) x

def lift (v : ℝ) := (2/9 - v)^(-(2/3 : ℝ))

theorem lift_mono : StrictMonoOn lift (Iio (2/9)) := by
  intro x _ y hy hxy
  exact Real.rpow_lt_rpow_of_neg (sub_pos.mpr hy) (sub_lt_sub_left hxy _) (by norm_num)

theorem lift_cont {x : ℝ} (hx : x < 2/9) : ContinuousAt lift x := by
  unfold lift
  fun_prop (disch := exact Or.inl (sub_pos.mpr hx).ne')

theorem lift_eq {x : ℝ} (hx : x ∈ Ioc 0 (p.U 0)) : power p.W x = lift (p.S x) := by
  unfold power lift
  rw [(p.slope x hx).deriv]

private theorem lift_contOn {s : Set ℝ} (hs : s ⊆ Ioc 0 (p.U 0)) (hc : ContinuousOn p.S s)
    (hl : ∀ x ∈ s, p.S x < 2/9) : ContinuousOn (power p.W) s := by
  have h : ContinuousOn (lift ∘ p.S) s :=
    fun x hx => (lift_cont (hl x hx)).comp_continuousWithinAt (hc x hx)
  exact h.congr fun _ hx => lift_eq (hs hx)

theorem Exterior.mono (h : Exterior p γ) : StrictMonoOn p.S (Ioc 0 (p.U 0)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun x hx => (differentiableAt_of_deriv_ne_zero (h.rising x hx).ne').continuousAt.continuousWithinAt
  rw [interior_Ioc]
  exact fun x hx => h.rising x (Ioo_subset_Ioc_self hx)

theorem Exterior.bound (h : Exterior p γ) {x : ℝ} (hx : x ∈ Ioc 0 (p.U 0)) : p.S x < 2/9 :=
  (h.below _ hx).trans_le h.cap

theorem Exterior.bend (h : Exterior p γ) : StrictConcaveOn ℝ (Ioc 0 (p.U 0)) (power p.W) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioc _ _)
  · exact lift_contOn Subset.rfl
      (fun x hx => (differentiableAt_of_deriv_ne_zero (h.rising x hx).ne').continuousAt.continuousWithinAt)
      (fun _ hx => h.bound hx)
  rw [interior_Ioc]
  intro x hx
  have hd := h.concave x hx
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at hd
  exact hd

variable {a b c i j k ν : ℝ}

theorem Exterior.chords (h : Exterior p γ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ p.U 0) :
    (lift (p.S c) - lift (p.S b))/(c-b) < (lift (p.S b) - lift (p.S a))/(b-a) := by
  have ha' : a ∈ Ioc 0 (p.U 0) := ⟨ha, (hab.trans hbc).le.trans hc⟩
  have hb' : b ∈ Ioc 0 (p.U 0) := ⟨ha.trans hab, hbc.le.trans hc⟩
  have hc' : c ∈ Ioc 0 (p.U 0) := ⟨hb'.1.trans hbc, hc⟩
  have hh := h.bend.slope_anti_adjacent ha' hc' hab hbc
  rwa [lift_eq ha', lift_eq hb', lift_eq hc'] at hh

theorem Interior.bend (h : Interior q γ K d) (hd : d ≤ k) (hk : k ≤ q.U 0)
    (hs : q.S k < 2/9) : StrictConvexOn ℝ (Icc d k) (power q.W) := by
  have hsub : Icc d k ⊆ Ioc 0 (q.U 0) :=
    fun _ hx => ⟨(h.low.trans_le h.start).trans_le hx.1, hx.2.trans hk⟩
  have hl (x : ℝ) (hx : x ∈ Icc d k) : q.S x < 2/9 :=
    (h.rising.monotoneOn ⟨hx.1, hx.2.trans hk⟩ ⟨hd, hk⟩ hx.2).trans_lt hs
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (lift_contOn hsub (h.cont.mono hsub) hl)
  rw [interior_Icc]
  intro x hx
  have he := h.convex x ⟨hx.1,hx.2.trans_le hk⟩ (hl x (Ioo_subset_Icc_self hx))
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one] at he
  exact he

theorem Interior.past (h : Interior q γ K d) (hi : K ≤ i) (hij : i < j)
    (hj : j ≤ q.U 0) (hle : q.S i ≤ q.S j) : d < j := by
  by_contra! hn
  have hv := le_min hn hj
  exact hle.not_gt (h.falling ⟨hi, hij.le.trans hv⟩ ⟨hi.trans hij.le, hv⟩ hij)

theorem Interior.chords (h : Interior q γ K d) (hi : K ≤ i) (hij : i < j)
    (hjk : j < k) (hk : k ≤ q.U 0) (hle : q.S i ≤ q.S j) (hs : q.S k < 2/9) :
    (lift (q.S j) - lift (q.S i))/(j-i) < (lift (q.S k) - lift (q.S j))/(k-j) := by
  have hd := h.past hi hij (hjk.le.trans hk) hle
  have hh := (h.bend (hd.trans hjk).le hk hs)
  let u := max i d
  have hu : u < j := max_lt hij hd
  have hdu : d ≤ u := le_max_right _ _
  have hui : q.S u ≤ q.S i := by
    rcases le_total d i with he | he
    · simp [u, max_eq_left he]
    rw [show u = d from max_eq_right he]
    have hm : d ≤ min d (q.U 0) := le_min le_rfl (hd.le.trans (hjk.le.trans hk))
    exact h.falling.antitoneOn ⟨hi, he.trans hm⟩ ⟨h.start, hm⟩ he
  have hj := (h.rising ⟨hd.le, hjk.le.trans hk⟩ ⟨(hd.trans hjk).le, hk⟩ hjk).trans hs
  have hi' := hle.trans_lt hj
  have hu₀ : 0 < u := (h.low.trans_le h.start).trans_le hdu
  have hu' : u ∈ Ioc 0 (q.U 0) := ⟨hu₀, (hu.trans hjk).le.trans hk⟩
  have hj' : j ∈ Ioc 0 (q.U 0) := ⟨hu₀.trans hu, hjk.le.trans hk⟩
  have hk' : k ∈ Ioc 0 (q.U 0) := ⟨hj'.1.trans hjk, hk⟩
  have hb := hh.slope_strict_mono_adjacent ⟨hdu, (hu.trans hjk).le⟩
    ⟨(hd.trans hjk).le, le_rfl⟩ hu hjk
  rw [lift_eq hu', lift_eq hj', lift_eq hk'] at hb
  apply lt_of_le_of_lt _ hb
  have h₁ := lift_mono.monotoneOn hi' hj hle
  have h₂ := lift_mono.monotoneOn (hui.trans_lt hi') hi' hui
  have hm : i ≤ u := le_max_left _ _
  exact div_le_div₀ (sub_nonneg.mpr (h₂.trans h₁)) (sub_le_sub_left h₂ _) (sub_pos.mpr hu)
    (sub_le_sub_left hm _)

private theorem chord_order {A B C I J L : ℝ}
    (hν : 0 < ν) (_hij : i < j) (_hjk : j < k) (hab : a < b) (hbc : b < c)
    (h₁ : j-i = ν*(b-a)) (h₂ : k-j = ν*(c-b))
    (hle : I ≤ A) (hge : B ≤ J)
    (h : (C-B)/(c-b) < (B-A)/(b-a) ∧ (J-I)/(j-i) ≤ (L-J)/(k-j) ∨
         (C-B)/(c-b) ≤ (B-A)/(b-a) ∧ (J-I)/(j-i) < (L-J)/(k-j)) : C < L := by
  by_contra! hn
  have ha := div_le_div_of_nonneg_right (sub_le_sub hge hle) (sub_nonneg.mpr hab.le)
  have hb := div_le_div_of_nonneg_right (sub_le_sub hn hge) (sub_nonneg.mpr hbc.le)
  have hr {u v : ℝ} : u/(ν*v) = (u/v)/ν := by rw [div_div,mul_comm]
  rw [h₁,h₂,hr,hr,div_le_div_iff_of_pos_right hν,div_lt_div_iff_of_pos_right hν] at h
  rcases h with ⟨ha',hb'⟩ | ⟨ha',hb'⟩
  · exact ha'.not_ge ((ha.trans hb').trans hb)
  · exact hb'.not_ge ((hb.trans ha').trans ha)

theorem Exterior.lines (e : Exterior p γ) (u : Interior q γ K d) : p.Lines q := by
  refine ⟨fun _ hx => (e.bound hx).le.trans (by norm_num), e.mono.monotoneOn, ?_⟩
  intro ν i j k a b c hn hi hij hjk hk ha hab hbc hc h₁ h₂ h₃ h₄
  have ha' : a ∈ Ioc 0 (p.U 0) := ⟨ha, (hab.trans hbc).le.trans hc⟩
  have hb' : b ∈ Ioc 0 (p.U 0) := ⟨ha.trans hab,hbc.le.trans hc⟩
  have hc' : c ∈ Ioc 0 (p.U 0) := ⟨hb'.1.trans hbc,hc⟩
  have hK : K ≤ i := by
    by_contra! hv
    exact (h₃.trans (e.below _ ha')).not_ge (u.floor i ⟨hi,(hij.trans hjk).le.trans hk⟩ hv.le)
  have hu := h₃.le.trans ((e.mono ha' hb' hab).le.trans h₄)
  have hd := u.past hK hij (hjk.le.trans hk) hu
  rcases le_or_gt (2/9) (q.S k) with ht | ht
  · exact (e.bound hc').trans_le ht
  have hj := (u.rising ⟨hd.le,hjk.le.trans hk⟩ ⟨(hd.trans hjk).le,hk⟩ hjk).trans ht
  have hs := chord_order hn hij hjk hab hbc h₁ h₂
    (lift_mono.monotoneOn (hu.trans_lt hj) (e.bound ha') h₃.le)
    (lift_mono.monotoneOn (e.bound hb') hj h₄)
    (Or.inl ⟨e.chords ha hab hbc hc,(u.chords hK hij hjk hk hu ht).le⟩)
  exact (lift_mono.lt_iff_lt (e.bound hc') ht).mp hs

namespace Model

variable {t z T : ℝ} {m : Datum t z T} (h : 0 < m.poly.defect)

include h in
theorem slope {x : ℝ} (hx : 0 < m.poly.shape x) :
    m.wave.S x < 2/9 ∧ lift (m.wave.S x) = m.poly.l*x + m.poly.j := by
  have hh : m.wave.S x = Velocity.modelSlope (-1) m.poly.l m.poly.j x :=
    (m.poly.ordinary_slope h hx).deriv
  rw [hh]
  have hv := m.poly.scale_pos h.ne' hx
  refine ⟨?_, (Velocity.modelSlope_power hv).1⟩
  unfold Velocity.modelSlope
  linarith only [Real.rpow_pos_of_pos hv (-(3/2 : ℝ))]

include h in
theorem mono : MonotoneOn m.wave.S (Ioi 0) := by
  intro x hx y hy hxy
  have hf := slope h (m.poly.shape_pos hx)
  have hg := slope h (m.poly.shape_pos hy)
  apply (lift_mono.le_iff_le hf.1 hg.1).mp
  rw [hf.2,hg.2]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hxy m.poly.l_nonneg) _

include h in
theorem chord (ha : 0 < m.poly.shape a) (hb : 0 < m.poly.shape b) (hab : a < b) :
    (lift (m.wave.S b) - lift (m.wave.S a))/(b-a) = m.poly.l := by
  rw [(slope h ha).2, (slope h hb).2, div_eq_iff (sub_pos.mpr hab).ne']
  ring

end Model

variable {t z T : ℝ} {m : Datum t z T}

theorem Exterior.model_line (e : Exterior p γ) (h : 0 < m.poly.defect)
    (hn : 0 < ν) (hi : 0 ≤ i) (hs : 0 < m.poly.shape i) (hij : i < j) (hjk : j < k)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c ≤ p.U 0)
    (h₁ : j-i = ν*(b-a)) (h₂ : k-j = ν*(c-b))
    (h₃ : m.wave.S i ≤ p.S a) (h₄ : p.S b ≤ m.wave.S j) : p.S c < m.wave.S k := by
  have ha' : a ∈ Ioc 0 (p.U 0) := ⟨ha, (hab.trans hbc).le.trans hc⟩
  have hb' : b ∈ Ioc 0 (p.U 0) := ⟨ha.trans hab,hbc.le.trans hc⟩
  have hc' : c ∈ Ioc 0 (p.U 0) := ⟨hb'.1.trans hbc,hc⟩
  have hj := m.poly.shape_pos (hi.trans_lt hij)
  have hk := m.poly.shape_pos ((hi.trans_lt hij).trans hjk)
  apply (lift_mono.lt_iff_lt (e.bound hc') (Model.slope h hk).1).mp
  exact chord_order hn hij hjk hab hbc h₁ h₂
    (lift_mono.monotoneOn (Model.slope h hs).1 (e.bound ha') h₃)
    (lift_mono.monotoneOn (e.bound hb') (Model.slope h hj).1 h₄)
    (Or.inl ⟨e.chords ha hab hbc hc, by rw [Model.chord h hs hj hij, Model.chord h hj hk hjk]⟩)

theorem Interior.model_line (u : Interior q γ K d) (h : 0 < m.poly.defect)
    (hn : 0 < ν) (hi : K ≤ i) (hij : i < j) (hjk : j < k) (hk : k ≤ q.U 0)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h₁ : j-i = ν*(b-a)) (h₂ : k-j = ν*(c-b))
    (h₃ : q.S i ≤ m.wave.S a) (h₄ : m.wave.S b ≤ q.S j) : m.wave.S c < q.S k := by
  have ha' := m.poly.shape_pos ha
  have hb' := m.poly.shape_pos (ha.trans hab)
  have hc' := m.poly.shape_pos ((ha.trans hab).trans hbc)
  have hu := h₃.trans ((Model.mono h ha (ha.trans hab) hab.le).trans h₄)
  have hd := u.past hi hij (hjk.le.trans hk) hu
  rcases le_or_gt (2/9) (q.S k) with ht | ht
  · exact (Model.slope h hc').1.trans_le ht
  have hj := (u.rising ⟨hd.le,hjk.le.trans hk⟩ ⟨(hd.trans hjk).le,hk⟩ hjk).trans ht
  apply (lift_mono.lt_iff_lt (Model.slope h hc').1 ht).mp
  exact chord_order hn hij hjk hab hbc h₁ h₂
    (lift_mono.monotoneOn (hu.trans_lt hj) (Model.slope h ha').1 h₃)
    (lift_mono.monotoneOn (Model.slope h hb').1 hj h₄)
    (Or.inr ⟨by rw [Model.chord h ha' hb' hab, Model.chord h hb' hc' hbc], u.chords hi hij hjk hk hu ht⟩)

def measuredModel (m : Datum t z T) : Profile t where
  toWave := m.wave
  T := m.varying.T
  Tcont := m.varying.Tcont
  Td := m.varying.Td
  Tlim := m.varying.Tlim
  zexp := m.varying.zexp

variable {v : Profile r}

theorem Exterior.low (e : Exterior v.toWave γ) : v.low :=
  fun _ hx => (e.bound hx).le.trans (by norm_num)

theorem Model.low (h : 0 < m.poly.defect) : (measuredModel m).low :=
  fun _ hx => (Model.slope h (m.poly.shape_pos hx.1)).1.le.trans (by norm_num)

theorem Exterior.region (e : Exterior v.toWave γ) (ht : t ∈ Ioc 0 r) (h : 0 < m.poly.defect) :
    (v.take ht).toWave.Region m.wave 0 := by
  refine ⟨Profile.low_take ht e.low, Profile.mono_take ht e.mono.monotoneOn, ?_⟩
  intro ν i j k a b c hn hi _ hij hjk _ ha hab hbc hc h₁ h₂ h₃ h₄
  have ha' := add_pos_of_pos_of_nonneg ha (v.toWave.base ht)
  have hc' := le_sub_iff_add_le.mp hc
  exact e.model_line h hn hi.le (m.poly.shape_pos hi) hij hjk ha'
    (add_lt_add_left hab (v.U t)) (add_lt_add_left hbc (v.U t)) hc'
    (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub]) h₃ h₄

theorem Interior.region (u : Interior v.toWave γ K d) (ht : t ∈ Ioc 0 r)
    (h : 0 < m.poly.defect) : m.wave.Region (v.take ht).toWave (K-v.U t) := by
  refine ⟨Model.low h, fun _ hx _ hy hxy => Model.mono h hx.1 hy.1 hxy, ?_⟩
  intro ν i j k a b c hn _ hi hij hjk hk ha hab hbc _ h₁ h₂ h₃ h₄
  exact u.model_line h hn (sub_le_iff_le_add.mp hi) (add_lt_add_left hij (v.U t))
    (add_lt_add_left hjk (v.U t)) (le_sub_iff_add_le.mp hk) ha hab hbc
    (by rwa [add_sub_add_right_eq_sub]) (by rwa [add_sub_add_right_eq_sub]) h₃ h₄

end FourCycles.Cubic.Ordinary
