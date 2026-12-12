module

public import FourCycles.DoubleRotation
public import FourCycles.FlightSlope

@[expose] public section

/-!
# Separation of cycles of different rotation parameters

On each rising or falling branch the difference of scaled velocities
crosses zero only upwards. The restoring signs at the two ends
exclude a common turn as well as an ordinary transverse crossing.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

open Perko.Chart (frame height y v u scaled)

private def weight (c : Perko.Chart) (r : ℝ) := Real.exp (-c.q*Real.log r)
private def speed (c : Perko.Chart) (z : Plane) := weight c z.2 * (z.1+c.g/z.2)
private def rate (c : Perko.Chart) (r S : ℝ) :=
  weight c r/r * (c.damping r + weight c r*c.R r/S)

private structure Profile (c : Perko.Chart) (L : Loop c.field) (m : ℝ) where
  l : ℝ
  h : ℝ
  pos : 0 < l
  mark : m ∈ Ioo l h
  low : ∀ r ∈ Ico l m, 0 < c.R r
  high : ∀ r ∈ Ioc m h, c.R r < 0
  V : Bool → ℝ → ℝ
  bot : ∀ b, V b l = 0
  top : ∀ b, V b h = 0
  up : ∀ r ∈ Ioo l h, 0 < V true r
  down : ∀ r ∈ Ioo l h, V false r < 0
  cont : ∀ b, ContinuousOn (V b) (Icc l h)
  ode : ∀ b, ∀ r ∈ Ioo l h, HasDerivAt (V b) (rate c r (V b r)) r
  rows : ∀ z ∈ range L.z, z.2 ∈ Icc l h ∧ ∃ b, V b z.2 = speed c z

private theorem inverse_rate {c : Perko.Chart} {L : Loop c.field} {a b l h r : ℝ}
    (i : Pullback (y L) a b l h) (hr : r ∈ Ioo l h) (hn : scaled L (i.x r) ≠ 0) :
    HasDerivAt (scaled L ∘ i.x) (rate c r (scaled L (i.x r))) r := by
  have hy := Perko.Chart.y_ne_zero L (i.x r)
  have hv : Perko.Chart.v L (i.x r) ≠ 0 := right_ne_zero_of_mul hn
  have hx := i.deriv hr (Perko.Chart.y_velocity L (i.x r)) (mul_ne_zero hy hv)
  refine ((Perko.Chart.scaled_velocity L _).comp r hx).congr_deriv ?_
  have he := i.right r (Ioo_subset_Icc_self hr)
  unfold rate weight scaled Perko.Chart.u
  rw [he] at hy ⊢
  field_simp

private theorem profile_of_loop {c : Perko.Chart} (L : Loop c.field) {a : Plane}
    (ha : 0 < a.2) (he : c.field.eval a = 0) (hm : Surrounds (range L.z) a) :
    Nonempty (Profile c L a.2) := by
  obtain ⟨s⟩ := frame.nonempty_span L c.hor_T
  let l := y L s.a
  let h := y L s.b
  have hcl : y L s.c = l := congrArg Prod.snd s.closed
  have hmc : a.2 ∈ Ioo l h := by simpa only [height] using s.mark_bounds hm
  have hy : ∀ t, 0 < y L t := by
    rcases Perko.Chart.half_plane L with h | h
    · exact h
    exact ((h s.b).not_gt (ha.trans hmc.2)).elim
  obtain ⟨h₁,h₂⟩ := Perko.Chart.restoring_signs L hy s a hm he
  have hu : StrictMonoOn (y L) (Icc s.a s.b) := by simpa only [height] using s.mono
  have hd : StrictAntiOn (y L) (Icc s.b s.c) := by simpa only [height] using s.anti
  obtain ⟨i⟩ : Nonempty (Pullback (y L) s.a s.b l h) :=
    Pullback.of_mono s.ab.le L.continuous.snd.continuousOn hu rfl rfl
  obtain ⟨j⟩ : Nonempty (Pullback (y L) s.b s.c l h) :=
    Pullback.of_anti s.bc.le L.continuous.snd.continuousOn hd rfl hcl
  have hi₁ : i.x l = s.a := i.left _ ⟨le_rfl,s.ab.le⟩
  have hi₂ : i.x h = s.b := i.left _ ⟨s.ab.le,le_rfl⟩
  have hj₁ : j.x l = s.c := (congrArg j.x hcl.symm).trans (j.left _ ⟨s.bc.le,le_rfl⟩)
  have hj₂ : j.x h = s.b := j.left _ ⟨le_rfl,s.bc.le⟩
  have hv (t : ℝ) : scaled L t = weight c (y L t)/y L t * frame.y (c.field.eval (L.z t)) := by
    have hn := (hy t).ne'
    have hh : HasDerivAt (y L) (c.field.eval (L.z t)).2 t := (L.ode t).snd
    rw [height, hh.unique (Perko.Chart.y_velocity L t)]
    unfold scaled weight Perko.Chart.u
    field_simp
  have hp (t : ℝ) : 0 < weight c (y L t)/y L t := div_pos (Real.exp_pos _) (hy t)
  have hi (r : ℝ) (hr : r ∈ Ioo l h) : 0 < scaled L (i.x r) := by
    rw [hv]; exact mul_pos (hp _) (s.up _ (i.interior hr))
  have hj (r : ℝ) (hr : r ∈ Ioo l h) : scaled L (j.x r) < 0 := by
    rw [hv]; exact mul_neg_of_pos_of_neg (hp _) (s.down _ (j.interior hr))
  have hc : Continuous (scaled L) :=
    continuous_iff_continuousAt.mpr fun t => (Perko.Chart.scaled_velocity L t).continuousAt
  let V := fun b : Bool => if b then scaled L ∘ i.x else scaled L ∘ j.x
  refine ⟨⟨l,h,hy _,hmc,h₁,h₂,V,?_,?_,hi,hj,?_,?_,?_⟩⟩
  · rintro (_|_) <;> simp [V,hi₁,hj₁,hv,s.closed,s.bottom]
  · rintro (_|_) <;> simp [V,hi₂,hj₂,hv,s.top]
  · rintro (_|_)
    · exact hc.comp_continuousOn j.cont
    · exact hc.comp_continuousOn i.cont
  · rintro (_|_) r hr
    · exact inverse_rate j hr (hj r hr).ne
    · exact inverse_rate i hr (hi r hr).ne'
  rintro z ⟨t,rfl⟩
  obtain ⟨w,hw,hw'⟩ := s.represent t
  rw [←hw']
  refine ⟨by simpa only [height] using! And.intro (s.lo w) (s.hi w),?_⟩
  rcases le_total w s.b with h | h
  · exact ⟨true,congrArg (scaled L) (i.left w ⟨hw.1.le,h⟩)⟩
  · exact ⟨false,congrArg (scaled L) (j.left w ⟨h,hw.2⟩)⟩

private theorem end_order {f : ℝ → ℝ} {l h m : ℝ} (hm : m ∈ Ioo l h)
    (hc : ContinuousOn f (Icc l h)) (hd : ∀ y ∈ Ioo l h, DifferentiableAt ℝ f y)
    (hz : ∀ y ∈ Ioo l h, f y = 0 → 0 < deriv f y)
    (hl : ∀ y ∈ Ioo l m, f y ≤ 0 → 0 < deriv f y)
    (hh : ∀ y ∈ Ioo m h, 0 ≤ f y → 0 < deriv f y) :
    (0 ≤ f l → ∀ y ∈ Ioc l h, 0 < f y) ∧ (f h ≤ 0 → ∀ y ∈ Ico l h, f y < 0) := by
  have cross {u v : ℝ} (hu : l < u) (hv : v < h) (h : u < v) (hf : 0 ≤ f u) : 0 < f v :=
    Excursion.upcross h (fun x hx => hd _ ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩)
      (fun x hx => hz _ ⟨hu.trans_le hx.1,hx.2.trans_lt hv⟩) hf
  have lo (h₀ : 0 ≤ f l) (y : ℝ) (hy : y ∈ Ioo l h) : 0 < f y := by
    obtain ⟨u,hu,hv⟩ := exists_between (lt_min hm.1 hy.1)
    have hs := Excursion.positive_after (hc.mono (Icc_subset_Icc_right hm.2.le)) h₀ hl
      u ⟨hu,hv.trans_le (min_le_left _ _)⟩
    exact cross hu hy.2 (hv.trans_le (min_le_right _ _)) hs.le
  have hi (h₀ : f h ≤ 0) (y : ℝ) (hy : y ∈ Ioo l h) : f y < 0 := by
    obtain ⟨u,hu,hv⟩ := exists_between (max_lt hm.2 hy.2)
    have hs := Excursion.positive_before (hc.neg.mono (Icc_subset_Icc_left hm.1.le))
      (neg_nonneg.mpr h₀) (fun t ht hn => by
        change deriv (-f) t < 0
        rw [deriv.neg]
        exact neg_neg_of_pos (hh _ ht (neg_nonpos.mp hn))) u ⟨(le_max_left _ _).trans_lt hu,hv⟩
    by_contra! hn
    exact (neg_pos.mp hs).not_gt (cross hy.1 hv ((le_max_right _ _).trans_lt hu) hn)
  constructor
  · intro h₀ y hy
    rcases hy.2.lt_or_eq with ht | rfl
    · exact lo h₀ y ⟨hy.1,ht⟩
    exact lt_of_not_ge fun h₁ => (hi h₁ m hm).not_gt (lo h₀ m hm)
  intro h₀ y hy
  rcases hy.1.lt_or_eq with ht | rfl
  · exact hi h₀ y ⟨ht,hy.2⟩
  exact lt_of_not_ge fun h₁ => (hi h₀ m hm).not_gt (lo h₁ m hm)

variable {p : DoubleParams} {t : ℝ}

private structure Larger (c d : Perko.Chart) : Prop where
  q : c.q = d.q
  g : c.g = d.g
  R : ∀ y > 0, c.R y = d.R y
  damp : ∀ y > 0, d.damping y < c.damping y

private theorem Larger.rate_diff {c d : Perko.Chart} (h : Larger c d) {y u v : ℝ}
    (hy : 0 < y) (hp : 0 < u*v) :
    rate c y u - rate d y v =
      weight d y/y*(c.damping y - d.damping y) -
        (weight d y)^2/(y*(u*v)) * (d.R y*(u-v)) := by
  have hw : weight c y = weight d y := by unfold weight; rw [h.q]
  have hu := left_ne_zero_of_mul hp.ne'
  have hv := right_ne_zero_of_mul hp.ne'
  unfold rate
  rw [hw,h.R y hy]
  field_simp
  ring

private theorem Profile.sign {c : Perko.Chart} {L : Loop c.field} {m r : ℝ}
    (g : Profile c L m) (hr : r ∈ Icc g.l g.h) : 0 ≤ g.V true r ∧ g.V false r ≤ 0 := by
  rcases hr.1.eq_or_lt with rfl | h₁
  · simp [g.bot]
  rcases hr.2.eq_or_lt with rfl | h₂
  · simp [g.top]
  exact ⟨(g.up _ ⟨h₁,h₂⟩).le,(g.down _ ⟨h₁,h₂⟩).le⟩

private theorem compare {c d : Perko.Chart} {L : Loop c.field} {M : Loop d.field} {m : ℝ}
    (g : Profile _ L m) (j : Profile _ M m) (ht : Larger c d) (b : Bool) :
    let f := g.V b - j.V b
    let l := max g.l j.l
    let h := min g.h j.h
    (0 ≤ f l → ∀ y ∈ Ioc l h, 0 < f y) ∧ (f h ≤ 0 → ∀ y ∈ Ico l h, f y < 0) := by
  let f := g.V b - j.V b
  let l := max g.l j.l
  let h := min g.h j.h
  have hm : m ∈ Ioo l h := ⟨max_lt g.mark.1 j.mark.1,lt_min g.mark.2 j.mark.2⟩
  have hg := Icc_subset_Icc (le_max_left g.l j.l) (min_le_left g.h j.h)
  have hj := Icc_subset_Icc (le_max_right g.l j.l) (min_le_right g.h j.h)
  have hG := Ioo_subset_Ioo (le_max_left g.l j.l) (min_le_left g.h j.h)
  have hJ := Ioo_subset_Ioo (le_max_right g.l j.l) (min_le_right g.h j.h)
  have hd (y : ℝ) (hy : y ∈ Ioo l h) := (g.ode b y (hG hy)).sub (j.ode b y (hJ hy))
  have hs (y : ℝ) (hy : y ∈ Ioo l h) (hr : d.R y*f y ≤ 0) : 0 < deriv f y := by
    have hy' := g.pos.trans (hG hy).1
    have hw : 0 < weight d y := Real.exp_pos _
    have hp : 0 < g.V b y*j.V b y := by
      cases b
      · exact mul_pos_of_neg_of_neg (g.down y (hG hy)) (j.down y (hJ hy))
      · exact mul_pos (g.up y (hG hy)) (j.up y (hJ hy))
    rw [(hd y hy).deriv,ht.rate_diff hy' hp]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hr).trans_lt (mul_pos (div_pos hw hy') (sub_pos.mpr (ht.damp y hy'))))
  apply end_order hm (((g.cont b).mono hg).sub ((j.cont b).mono hj))
    (fun y hy => (hd y hy).differentiableAt)
  · intro y hy he
    exact hs y hy (by change f y = 0 at he; rw [he,mul_zero])
  · intro y hy hf
    have hi : y ∈ Ioo l h := ⟨hy.1,hy.2.trans hm.2⟩
    exact hs y hi (mul_nonpos_of_nonneg_of_nonpos (j.low _ ⟨(hJ hi).1.le,hy.2⟩).le hf)
  intro y hy hf
  have hi : y ∈ Ioo l h := ⟨hm.1.trans hy.1,hy.2⟩
  exact hs y hi (mul_nonpos_of_nonpos_of_nonneg (j.high _ ⟨hy.1,(hJ hi).2.le⟩).le hf)

private theorem Profile.either_zero {c : Perko.Chart} {L : Loop c.field} {m r : ℝ}
    (g : Profile c L m) (hr : r ∈ Icc g.l g.h) (a b : Bool)
    (hz : g.V a r = 0) : g.V b r = 0 := by
  rcases hr.1.eq_or_lt with rfl | h₁
  · exact g.bot b
  rcases hr.2.eq_or_lt with rfl | h₂
  · exact g.top b
  cases a
  · exact ((g.down _ ⟨h₁,h₂⟩).ne hz).elim
  · exact ((g.up _ ⟨h₁,h₂⟩).ne' hz).elim

private theorem separated {c d : Perko.Chart} {L : Loop c.field} {M : Loop d.field} {m : ℝ}
    (g : Profile _ L m) (j : Profile _ M m) (ht : Larger c d) (b : Bool) {r : ℝ}
    (hr : r ∈ Icc g.l g.h) (hj : r ∈ Icc j.l j.h) : g.V b r ≠ j.V b r := by
  let f := g.V b - j.V b
  let k := g.V (!b) - j.V (!b)
  let l := max g.l j.l
  let h := min g.h j.h
  have hmr : m ∈ Ioo l h := ⟨max_lt g.mark.1 j.mark.1,lt_min g.mark.2 j.mark.2⟩
  have hr' : r ∈ Icc l h := ⟨max_le hr.1 hj.1,le_min hr.2 hj.2⟩
  have edge (s : ℝ) (hs : s ∈ Icc l h)
      (h₀ : (∀ i, g.V i s = 0) ∨ (∀ i, j.V i s = 0)) :
      (f s ≤ 0 → 0 ≤ k s) ∧ (0 ≤ f s → k s ≤ 0) := by
    have hg : s ∈ Icc g.l g.h :=
      ⟨(le_max_left _ _).trans hs.1,hs.2.trans (min_le_left _ _)⟩
    have hj : s ∈ Icc j.l j.h :=
      ⟨(le_max_right _ _).trans hs.1,hs.2.trans (min_le_right _ _)⟩
    by_cases he : f s = 0
    · have hf : g.V b s = j.V b s := sub_eq_zero.mp he
      have h₁ : g.V b s = 0 := h₀.elim (fun h => h _) (fun h => hf.trans (h _))
      have h₂ : j.V b s = 0 := hf.symm.trans h₁
      have hk : k s = 0 := sub_eq_zero.mpr
        ((g.either_zero hg b (!b) h₁).trans (j.either_zero hj b (!b) h₂).symm)
      simp [hk]
    have hsgn : f s*k s ≤ 0 := by
      have hu := mul_nonpos_of_nonneg_of_nonpos (g.sign hg).1 (g.sign hg).2
      have hv := mul_nonpos_of_nonneg_of_nonpos (j.sign hj).1 (j.sign hj).2
      rcases h₀ with h₀ | h₀ <;> cases b <;>
        simp [f,k,h₀] <;> linarith only [hu,hv]
    exact ⟨fun h => nonneg_of_mul_nonpos_right hsgn (h.lt_of_ne he),
      fun h => nonpos_of_mul_nonpos_right hsgn (h.lt_of_ne (Ne.symm he))⟩
  have hlh := hmr.1.trans hmr.2
  have h₁ := edge l ⟨le_rfl,hlh.le⟩ (by
    rcases max_choice g.l j.l with e | e
    · exact Or.inl (fun i => (congrArg (g.V i) e).trans (g.bot i))
    · exact Or.inr (fun i => (congrArg (j.V i) e).trans (j.bot i)))
  have h₂ := edge h ⟨hlh.le,le_rfl⟩ (by
    rcases min_choice g.h j.h with e | e
    · exact Or.inl (fun i => (congrArg (g.V i) e).trans (g.top i))
    · exact Or.inr (fun i => (congrArg (j.V i) e).trans (j.top i)))
  intro he
  have he' : f r = 0 := sub_eq_zero.mpr he
  obtain ⟨ha,hb⟩ := compare g j ht b
  have hl : f l ≤ 0 := by
    rcases hr'.1.eq_or_lt with e | hv
    · rw [e,he']
    exact le_of_not_gt fun h' => (ha h'.le r ⟨hv,hr'.2⟩).ne' he'
  have hh : 0 ≤ f h := by
    rcases hr'.2.eq_or_lt with e | hv
    · rw [←e,he']
    exact le_of_not_gt fun h' => (hb h'.le r ⟨hr'.1,hv⟩).ne he'
  exact (h₂.2 hh).not_gt ((compare g j ht (!b)).1 (h₁.1 hl) h ⟨hlh,le_rfl⟩)

private theorem Larger.disjoint {c d : Perko.Chart} (ht : Larger c d)
    {L : Loop c.field} {M : Loop d.field} {m : ℝ}
    (g : Profile _ L m) (j : Profile _ M m) : Disjoint (range L.z) (range M.z) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨hr,b,hb⟩ := g.rows z hz
  obtain ⟨hs,c,hc⟩ := j.rows z hw
  have hv : g.V b z.2 = j.V c z.2 := by
    rw [hb,hc,speed,speed,weight,weight,ht.q,ht.g]
  apply separated g j ht b hr hs
  by_cases he : b = c
  · rwa [he] at hv ⊢
  have hj₀ : j.V c z.2 = 0 := by
    obtain ⟨h₁,h₂⟩ := g.sign hr
    obtain ⟨h₃,h₄⟩ := j.sign hs
    cases b <;> cases c <;> first | contradiction | linarith
  exact (hv.trans hj₀).trans (j.either_zero hs c b hj₀).symm

theorem twist_disjoint (ht : t ≠ 0) {a : Plane} (he : p.field.eval a = 0) (ha : 0 < a.2)
    (L : Loop (p.twist t).field) (M : Loop p.field)
    (hL : Surrounds (range L.z) a) (hM : Surrounds (range M.z) a) :
    Disjoint (range L.z) (range M.z) := by
  obtain ⟨g⟩ := profile_of_loop L ha ((p.twist_stationary _ _).mpr he) hL
  obtain ⟨j⟩ := profile_of_loop M ha he hM
  have hR (y : ℝ) (hy : 0 < y) : (p.twist t).R y = p.chart.R y := by
    change ((p.twist t).field.eval (-p.chart.g/y,y)).1 = _
    rw [twist_eval,field,p.chart.field_nullcline hy.ne']
    simp
  have hd (y : ℝ) : (p.twist t).damping y = p.chart.damping y + t*y := by
    unfold Perko.Chart.damping twist chart
    dsimp
    ring
  rcases lt_or_gt_of_ne ht with h | h
  · have hc : Larger p.chart (p.twist t) := ⟨rfl,rfl,fun y hy => (hR y hy).symm,
      fun y hy => by rw [hd]; linarith only [mul_neg_of_neg_of_pos h hy]⟩
    exact (hc.disjoint j g).symm
  have hc : Larger (p.twist t) p.chart := ⟨rfl,rfl,hR,
    fun y hy => by rw [hd]; linarith only [mul_pos h hy]⟩
  exact hc.disjoint g j

private theorem orbit_chords {G : Field} (L : Loop G) (M : Loop p.field)
    (hd : Disjoint (range L.z) (range M.z)) {z w : Plane}
    (hz : z ∈ range L.z) (hw : w ∈ range L.z) : z ∈ frame.chords M ↔ w ∈ frame.chords M := by
  have hc : IsPreconnected (range L.z) := isPreconnected_range L.continuous
  have hs : range L.z ⊆ (frame.chords M \ range M.z) ∪ (frame.chords M)ᶜ := by
    intro x hx
    by_cases hi : x ∈ frame.chords M
    · exact Or.inl ⟨hi,Set.disjoint_left.mp hd hx⟩
    · exact Or.inr hi
  rcases hc.subset_or_subset (frame.open_disk p.chart.hor_T M)
    (frame.chords_compact M).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (show frame.chords M \ range M.z ⊆ frame.chords M from fun _ h => h.1))
    hs with h | h
  · exact iff_of_true (h hz).1 (h hw).1
  · exact iff_of_false (h hz) (h hw)

structure Band (p : DoubleParams) (a : Plane) where
  inner : Loop p.field
  outer : Loop p.field
  inside : Surrounds (range inner.z) a
  outside : Surrounds (range outer.z) a
  l : NestAnnulus.Radius inner a
  h : NestAnnulus.Radius outer a
  lt : l.r < h.r
  stationary : p.field.eval a = 0
  positive : 0 < a.2

namespace Band
variable {a : Plane} (B : Band p a)

def K : Set Plane := frame.chords B.outer \ (frame.chords B.inner \ range B.inner.z)

theorem compact : IsCompact B.K :=
  (frame.chords_compact _).diff (frame.open_disk p.chart.hor_T _)

theorem height_pos {z : Plane} (hz : z ∈ B.K) : 0 < z.2 := by
  obtain ⟨r,_,he,_⟩ := hz.1
  simp only [height] at he
  rcases Perko.Chart.half_plane B.outer with h | h
  · rw [← he]; exact h _
  obtain ⟨u,hu⟩ := B.h.hit
  have hy := h u
  simp [Perko.Chart.y,hu] at hy
  exact (hy.not_gt B.positive).elim

theorem no_equilibrium {z : Plane} (hz : z ∈ B.K) : p.field.eval z ≠ 0 := by
  have hn : z ≠ a := by
    intro e
    have hh := (B.l.interval 0 le_rfl).mpr B.l.pos.le
    rw [show launch a 0 = a by ext <;> simp] at hh
    rw [e] at hz
    exact hz.2 ⟨hh,B.inside.1⟩
  have hs := frame.chords_angular p.chart.hor_T B.outer B.outside B.stationary hz.1 hn
  intro he
  change 0 < p.field.Y.dx a * wedge (z-a) (p.field.eval z) at hs
  simp [he,wedge] at hs

theorem trapped_of_ne (ht : t ≠ 0) {r : ℝ} (hr : r ∈ Icc B.l.r B.h.r)
    (L : Loop (p.twist t).field) (hs : Surrounds (range L.z) a)
    (hz : launch a r ∈ range L.z) : r ∈ Ioo B.l.r B.h.r ∧ range L.z ⊆ B.K := by
  have hi := twist_disjoint ht B.stationary B.positive L B.inner hs B.inside
  have ho := twist_disjoint ht B.stationary B.positive L B.outer hs B.outside
  have hl : B.l.r < r :=
    hr.1.lt_of_ne fun h => Set.disjoint_left.mp hi hz (h ▸ B.l.hit)
  have hh : r < B.h.r :=
    hr.2.lt_of_ne fun h => Set.disjoint_left.mp ho hz (h.symm ▸ B.h.hit)
  have hp := (B.l.pos.trans hl).le
  refine ⟨⟨hl,hh⟩,fun z he => ⟨?_,?_⟩⟩
  · exact (orbit_chords L B.outer ho he hz).mpr ((B.h.interval r hp).mpr hh.le)
  exact fun h => hl.not_ge ((B.l.interval r hp).mp ((orbit_chords L B.inner hi he hz).mp h.1))

theorem trapped (ht : 0 < t) {r : ℝ} (hr : r ∈ Icc B.l.r B.h.r)
    (L : Loop (p.twist t).field) (hs : Surrounds (range L.z) a)
    (hz : launch a r ∈ range L.z) : r ∈ Ioo B.l.r B.h.r ∧ range L.z ⊆ B.K :=
  B.trapped_of_ne ht.ne' hr L hs hz

end Band

end FourCycles.DoubleParams
