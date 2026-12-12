module

public import FourCycles.AscendingTour

@[expose] public section

/-!
# Strict comparison on common ordinates

On each monotone arc, two abscissa graphs for fields differing in
the horizontal constant can cross only in a prescribed direction.
When the constants coincide, uniqueness excludes a crossing entirely.
-/

namespace FourCycles.Variation

open Set Filter
open scoped Topology

noncomputable section

variable {p : Params} {b d : ℝ} {h : Trajectory (shift p b)} {k : Trajectory (shift p d)}

/-- Graph over the ordinate of an arc of a periodic tour. -/
structure Sheet (h : Trajectory (shift p b)) (l r : ℝ) where
  τ : ℝ → ℝ
  continuous : ContinuousOn τ (Icc l r)
  bounds : ∀ y ∈ Icc l r, τ y ∈ Icc 0 h.T
  level : ∀ y ∈ Icc l r, h.y (τ y) = y
  regular : ∀ y ∈ Ioo l r, h.Q (τ y) ≠ 0

namespace Sheet

variable {l r : ℝ} (u : Sheet h l r)

def x (y : ℝ) := h.x (u.τ y)
def Q (y : ℝ) := h.Q (u.τ y)
def P (y : ℝ) := h.P (u.τ y)

theorem xc : ContinuousOn u.x (Icc l r) :=
  fun y hy => (h.x_rate _ (u.bounds _ hy)).continuousAt.comp_continuousWithinAt (u.continuous y hy)

include u in
theorem ordinate {y : ℝ} (hy : y ∈ Icc l r) : 0 < y := by
  rw [←u.level _ hy]
  exact h.upper _ (u.bounds _ hy)

theorem point {y : ℝ} (hy : y ∈ Icc l r) : h.z (u.τ y) = (u.x y,y) :=
  Prod.ext rfl (u.level y hy)

theorem evalQ {y : ℝ} (hy : y ∈ Icc l r) : u.Q y = u.x y*y+p.A*p.t := by
  rw [Q,Exterior.Q_eq,u.level _ hy]
  rfl

theorem deriv {y : ℝ} (hy : y ∈ Ioo l r) : HasDerivAt u.x (u.P y/u.Q y) y := by
  have ht := u.bounds _ (Ioo_subset_Icc_self hy)
  have hx := Icc_mem_nhds hy.1 hy.2
  have hi := HasDerivAt.of_local_left_inverse (u.continuous.continuousAt hx)
    (h.y_rate _ ht) (u.regular _ hy) (by filter_upwards [hx] with s hs; exact u.level _ hs)
  exact (h.x_rate _ ht).comp y hi

variable {l' r' : ℝ} (v : Sheet k l' r')

theorem sameQ {y : ℝ} (hy : y ∈ Icc l r) (hz : y ∈ Icc l' r') (he : u.x y = v.x y) :
    u.Q y = v.Q y := by rw [u.evalQ hy,v.evalQ hz,he]

theorem compareQ {y s : ℝ} (hy : y ∈ Icc l r) (hz : y ∈ Icc l' r') :
    0 < s*(v.Q y-u.Q y) ↔ 0 < s*(v.x y-u.x y) := by
  rw [u.evalQ hy,v.evalQ hz,
    show s*(v.x y*y+p.A*p.t-(u.x y*y+p.A*p.t)) = s*(v.x y-u.x y)*y by ring]
  exact mul_pos_iff_of_pos_right (u.ordinate hy)

theorem sameP {y : ℝ} (hy : y ∈ Icc l r) (hz : y ∈ Icc l' r') (he : u.x y = v.x y) :
    v.P y - u.P y = d - b := by
  rw [P,P,Trajectory.P,Trajectory.P,u.point hy,v.point hz,he,Params.field_eval,Params.field_eval]
  simp only [shift]
  ring

theorem disjoint {k : Trajectory (shift p b)} (v : Sheet k l' r')
    (a : Lap h) (c : Lap k) (he : h.z 0 ≠ k.z 0) {y : ℝ}
    (hy : y ∈ Icc l r) (hz : y ∈ Icc l' r') : u.x y ≠ v.x y := by
  intro hi
  apply a.disjoint c he (u.bounds _ hy) (v.bounds _ hz)
  rw [u.point hy,v.point hz,hi]

private lemma forward {f : ℝ → ℝ} (hc : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, DifferentiableAt ℝ f t)
    (hv : ∀ t ∈ Ioo l r, f t = 0 → 0 < _root_.deriv f t) (h₀ : 0 < f l) {y : ℝ} (hy : y ∈ Ioo l r) :
    0 < f y := by
  have h := (hc _ (left_mem_Icc.mpr (hy.1.trans hy.2).le)).eventually (lt_mem_nhds h₀)
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨a,b,⟨ha,hb⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,ht⟩ := exists_between (lt_min hb hy.1)
  have hsy := ht.trans_le (min_le_right _ _)
  have hh : 0 < f s := he ⟨ha.trans hs,ht.trans_le (min_le_left _ _)⟩ ⟨hs.le,(hsy.trans hy.2).le⟩
  have sub : Icc s y ⊆ Ioo l r := fun _ h => ⟨hs.trans_le h.1,h.2.trans_lt hy.2⟩
  exact Excursion.upcross hsy (fun _ h => hd _ (sub h)) (fun _ h => hv _ (sub h)) hh.le

private lemma backward {f : ℝ → ℝ} (hc : ContinuousOn f (Icc l r))
    (hd : ∀ t ∈ Ioo l r, DifferentiableAt ℝ f t)
    (hv : ∀ t ∈ Ioo l r, f t = 0 → _root_.deriv f t < 0) (h₀ : 0 < f r) {y : ℝ} (hy : y ∈ Ioo l r) :
    0 < f y := by
  by_contra! hn
  have h := (hc _ (right_mem_Icc.mpr (hy.1.trans hy.2).le)).eventually (lt_mem_nhds h₀)
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨a,b,⟨ha,hb⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s,hs,ht⟩ := exists_between (max_lt ha hy.2)
  have hys := (le_max_right _ _).trans_lt hs
  have hh : 0 < f s := he ⟨(le_max_left _ _).trans_lt hs,ht.trans hb⟩ ⟨(hy.1.trans hys).le,ht.le⟩
  have sub : Icc y s ⊆ Ioo l r := fun _ h => ⟨hy.1.trans_le h.1,h.2.trans_lt ht⟩
  have hg := Excursion.upcross (f := -f) hys (fun _ h => (hd _ (sub h)).neg) (fun t h e => by
    rw [((hd _ (sub h)).hasDerivAt.neg).deriv,neg_pos]
    exact hv _ (sub h) (neg_eq_zero.mp e)) (neg_nonneg.mpr hn)
  exact hh.not_ge (neg_pos.mp hg).le

theorem compare (a : Lap h) (c : Lap k) (hne : h.z 0 ≠ k.z 0)
    (hl : l' ≤ l) (hr : r ≤ r') {s : ℝ} (hs : ∀ t ∈ Ioo l r, 0 < s*u.Q t)
    (h₁ : 0 < s*(v.Q l-u.Q l)) (h₂ : 0 < s*(v.Q r-u.Q r))
    {y : ℝ} (hy : y ∈ Icc l r) : 0 < s*(v.Q y-u.Q y) := by
  rcases hy.1.eq_or_lt with rfl|hl'
  · exact h₁
  rcases hy.2.eq_or_lt with rfl|hr'
  · exact h₂
  have H : y ∈ Ioo l r := ⟨hl',hr'⟩
  have hu : Icc l r ⊆ Icc l' r' := Icc_subset_Icc hl hr
  have hv : Ioo l r ⊆ Ioo l' r' := Ioo_subset_Ioo hl hr
  have h₀ : l ∈ Icc l r := ⟨le_rfl,hl'.le.trans hr'.le⟩
  have h₃ : r ∈ Icc l r := ⟨hl'.le.trans hr'.le,le_rfl⟩
  have hne' : s ≠ 0 := left_ne_zero_of_mul h₁.ne'
  let F := fun t => s*(v.x t-u.x t)
  have hc : ContinuousOn F (Icc l r) := continuousOn_const.mul ((v.xc.mono hu).sub u.xc)
  have hd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt F (s*(v.P t/v.Q t-u.P t/u.Q t)) t :=
    ((v.deriv (hv ht)).sub (u.deriv ht)).const_mul s
  have slope (t : ℝ) (ht : t ∈ Ioo l r) (hz : F t = 0) :
      ∃ m > 0, _root_.deriv F t = (d-b)*m := by
    have he : u.x t = v.x t := (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne')).symm
    have hx := Ioo_subset_Icc_self ht
    refine ⟨s/u.Q t,div_pos_iff.mpr (mul_pos_iff.mp (hs _ ht)),?_⟩
    rw [(hd _ ht).deriv,←u.sameQ v hx (hu hx) he,←sub_div,u.sameP v hx (hu hx) he]
    ring
  have ht := fun t h => (hd t h).differentiableAt
  have h₄ : 0 < F l := (u.compareQ v h₀ (hu h₀)).mp h₁
  have h₅ : 0 < F r := (u.compareQ v h₃ (hu h₃)).mp h₂
  apply (u.compareQ v hy (hu hy)).mpr
  rcases lt_trichotomy b d with e|e|e
  · apply forward hc ht _ h₄ H
    intro t h he
    obtain ⟨m,hm,ht⟩ := slope t h he
    rw [ht]
    exact mul_pos (sub_pos.mpr e) hm
  · subst d
    apply forward hc ht _ h₄ H
    intro t h he
    have hh := Ioo_subset_Icc_self h
    exact (u.disjoint v a c hne hh (hu hh)
      (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne')).symm).elim
  · apply backward hc ht _ h₅ H
    intro t h he
    obtain ⟨m,hm,ht⟩ := slope t h he
    rw [ht]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr e) hm

end Sheet

namespace Lap

variable (u : Lap h)

def up : Sheet h p.A u.hi where
  τ := u.upInv.x
  continuous := u.upInv.cont
  bounds := fun _ hy => u.first_seg (u.upInv.closed hy)
  level := u.upInv.right
  regular := fun _ hy => (u.rise _ (Ioo_subset_Ico_self (u.upInv.interior hy))).ne'

def down : Sheet h u.lo u.hi where
  τ := u.midInv.x
  continuous := u.midInv.cont
  bounds := fun _ hy => u.mid_seg (u.midInv.closed hy)
  level := u.midInv.right
  regular := fun _ hy => (u.fall _ (u.midInv.interior hy)).ne

def low : Sheet h u.lo p.A where
  τ := u.lowInv.x
  continuous := u.lowInv.cont
  bounds := fun _ hy => u.last_seg (u.lowInv.closed hy)
  level := u.lowInv.right
  regular := fun _ hy => (u.back _ (Ioo_subset_Ioc_self (u.lowInv.interior hy))).ne'

theorem up_eq {s : ℝ} (hs : s ∈ Icc 0 u.e) : u.up.Q (h.y s) = h.Q s := congrArg h.Q (u.upInv.left _ hs)
theorem down_eq {s : ℝ} (hs : s ∈ Icc u.e u.i) : u.down.Q (h.y s) = h.Q s := congrArg h.Q (u.midInv.left _ hs)
theorem low_eq {s : ℝ} (hs : s ∈ Icc u.i h.T) : u.low.Q (h.y s) = h.Q s := congrArg h.Q (u.lowInv.left _ hs)

theorem up_left : u.up.Q p.A = h.Q 0 := by
  have hh := u.up_eq (left_mem_Icc.mpr u.epos.le)
  rwa [u.start.starts] at hh

theorem low_right : u.low.Q p.A = h.Q 0 := by
  have hh := u.low_eq (right_mem_Icc.mpr u.ilt.le)
  rwa [u.ends,show h.Q h.T = h.Q 0 from congrArg (fun z => ((shift p b).field.eval z).2) h.closed] at hh

theorem up_right : u.up.Q u.hi = 0 := (u.up_eq (right_mem_Icc.mpr u.epos.le)).trans u.turn_e

theorem low_left : u.low.Q u.lo = 0 := (u.low_eq (left_mem_Icc.mpr u.ilt.le)).trans u.turn_i

theorem down_left : u.down.Q u.lo = 0 := (u.down_eq (right_mem_Icc.mpr u.order.le)).trans u.turn_i

theorem down_right : u.down.Q u.hi = 0 := (u.down_eq (left_mem_Icc.mpr u.order.le)).trans u.turn_e

theorem up_pos {y : ℝ} (hy : y ∈ Ico p.A u.hi) : 0 < u.up.Q y := by
  rcases hy.1.eq_or_lt with he|he
  · rw [←he,u.up_left]
    exact u.start.pos
  exact u.rise _ (Ioo_subset_Ico_self (u.upInv.interior ⟨he,hy.2⟩))

theorem low_pos {y : ℝ} (hy : y ∈ Ioc u.lo p.A) : 0 < u.low.Q y := by
  rcases hy.2.eq_or_lt with he|he
  · rw [he,u.low_right]
    exact u.start.pos
  exact u.back _ (Ioo_subset_Ioc_self (u.lowInv.interior ⟨hy.1,he⟩))

theorem down_neg {y : ℝ} (hy : y ∈ Ioo u.lo u.hi) : u.down.Q y < 0 :=
  u.fall _ (u.midInv.interior hy)

def rising (y : ℝ) := if p.A ≤ y then u.up.Q y else u.low.Q y

theorem rising_up {y : ℝ} (hy : p.A ≤ y) : u.rising y = u.up.Q y := ite_eq_left hy

theorem rising_low {y : ℝ} (hy : y ≤ p.A) : u.rising y = u.low.Q y := by
  rcases hy.eq_or_lt with he|he
  · rw [he,u.rising_up le_rfl,u.up_left,u.low_right]
  · exact ite_eq_right he.not_ge

theorem rising_nonneg {y : ℝ} (hy : y ∈ Icc u.lo u.hi) : 0 ≤ u.rising y := by
  rcases le_total p.A y with he|he
  · rw [u.rising_up he]
    exact u.turns.first _ (u.upInv.closed ⟨he,hy.2⟩)
  · rw [u.rising_low he]
    exact u.turns.last _ (u.lowInv.closed ⟨hy.1,he⟩)

theorem down_nonpos {y : ℝ} (hy : y ∈ Icc u.lo u.hi) : u.down.Q y ≤ 0 :=
  u.turns.middle _ (u.midInv.closed hy)

theorem sheets {s : ℝ} (hs : s ∈ Icc 0 h.T) :
    h.Q s = u.rising (h.y s) ∨ h.Q s = u.down.Q (h.y s) := by
  rcases le_total s u.e with h₁|h₁
  · left
    have ht : s ∈ Icc 0 u.e := ⟨hs.1,h₁⟩
    rw [u.rising_up (u.range_first ht).1,u.up_eq ht]
  rcases le_total s u.i with h₂|h₂
  · exact Or.inr (u.down_eq ⟨h₁,h₂⟩).symm
  · left
    have ht : s ∈ Icc u.i h.T := ⟨h₂,hs.2⟩
    rw [u.rising_low (u.range_last ht).2,u.low_eq ht]

variable (v : Lap k)

include u v in
theorem launch (ha : h.x 0 < k.x 0) : h.Q 0 < k.Q 0 := by
  rw [Exterior.Q_eq,Exterior.Q_eq,u.start.starts,v.start.starts]
  have hp : 0 < p.A := by rw [←u.start.starts]; exact h.upper _ ⟨le_rfl,h.pos.le⟩
  exact add_lt_add_left (mul_lt_mul_of_pos_right ha hp) _

theorem faster (ha : h.x 0 < k.x 0) (hl : v.lo < u.lo) (hr : u.hi < v.hi) : Faster h k := by
  have hne : h.z 0 ≠ k.z 0 := fun e => ha.ne (congrArg Prod.fst e)
  have hA := u.launch v ha
  have sub (y : ℝ) (hy : y ∈ Icc u.lo u.hi) : y ∈ Ioo v.lo v.hi :=
    ⟨hl.trans_le hy.1,hy.2.trans_lt hr⟩
  have up (y : ℝ) (hy : y ∈ Icc u.lo u.hi) : u.rising y < v.rising y := by
    rcases le_total p.A y with h₁|h₁
    · rw [u.rising_up h₁,v.rising_up h₁]
      have hv := v.up_pos ⟨u.inside.2.le,hr⟩
      have ht := u.up.compare v.up u v hne le_rfl hr.le (s := 1)
        (fun t ht => by simpa using u.up_pos (Ioo_subset_Ico_self ht))
        (by simp [u.up_left,v.up_left,hA]) (by simpa [u.up_right] using hv) ⟨h₁,hy.2⟩
      simpa using ht
    · rw [u.rising_low h₁,v.rising_low h₁]
      have hv := v.low_pos ⟨hl,u.inside.1.le⟩
      have ht := u.low.compare v.low u v hne hl.le le_rfl (s := 1)
        (fun t ht => by simpa using u.low_pos (Ioo_subset_Ioc_self ht))
        (by simpa [u.low_left] using hv) (by simp [u.low_right,v.low_right,hA]) ⟨hy.1,h₁⟩
      simpa using ht
  have dn (y : ℝ) (hy : y ∈ Icc u.lo u.hi) : v.down.Q y < u.down.Q y := by
    have hh := u.inside.1.trans u.inside.2
    have hv := v.down_neg (sub _ ⟨le_rfl,hh.le⟩)
    have hw := v.down_neg (sub _ ⟨hh.le,le_rfl⟩)
    have ht := u.down.compare v.down u v hne hl.le hr.le (s := -1)
      (fun t ht => by simpa using u.down_neg ht)
      (by simpa [u.down_left] using hv) (by simpa [u.down_right] using hw) hy
    simpa using ht
  intro s hs t ht he
  have hy := u.range hs
  have hi := u.rising_nonneg hy
  have hj := u.down_nonpos hy
  have h₁ := up _ hy
  have h₂ := dn _ hy
  rcases v.sheets ht with hq|hq
  · rw [hq,←he]
    refine mul_pos (hi.trans_lt h₁) ?_
    rcases u.sheets hs with e|e <;> rw [e] <;> linarith
  · rw [hq,←he]
    refine mul_pos_of_neg_of_neg (h₂.trans_le hj) ?_
    rcases u.sheets hs with e|e <;> rw [e] <;> linarith

variable {k : Trajectory (shift p b)} (w : Lap k)

theorem wider (ha : h.x 0 < k.x 0) : w.lo < u.lo ∧ u.hi < w.hi := by
  have hn : h.z 0 ≠ k.z 0 := fun e => ha.ne (congrArg Prod.fst e)
  have hq := u.launch w ha
  have no {l r l' r' : ℝ} (s : Sheet h l r) (t : Sheet k l' r')
      (hr : l' ≤ r') (he : Icc l' r' ⊆ Icc l r) (a b : ℝ)
      (ha : a ∈ Icc l' r') (hb : b ∈ Icc l' r') (hA : s.Q a < t.Q a) : s.Q b < t.Q b := by
    have pos {x : ℝ} (hx : x ∈ Icc l' r') : s.Q x < t.Q x ↔ 0 < t.x x - s.x x := by
      simpa only [one_mul,sub_pos] using s.compareQ t (s := 1) (he hx) hx
    rw [pos ha] at hA
    rw [pos hb]
    by_contra! hv
    have hc := t.xc.sub (s.xc.mono he)
    obtain ⟨x,hx,hzero⟩ := isPreconnected_Icc.intermediate_value hb ha hc ⟨hv,hA.le⟩
    exact s.disjoint t u w hn (he hx) hx (sub_eq_zero.mp hzero).symm
  constructor
  · by_contra! hf
    have ht := w.inside.1.le
    have ht' : w.lo ∈ Icc u.lo u.hi := ⟨hf,ht.trans u.inside.2.le⟩
    have hs := no u.low w.low ht (Icc_subset_Icc_left hf) p.A w.lo ⟨ht,le_rfl⟩ ⟨le_rfl,ht⟩
      (by simpa only [u.low_right,w.low_right] using hq)
    rw [w.low_left,←u.rising_low ht] at hs
    exact hs.not_ge (u.rising_nonneg ht')
  · by_contra! hf
    have ht := w.inside.2.le
    have ht' : w.hi ∈ Icc u.lo u.hi := ⟨u.inside.1.le.trans ht,hf⟩
    have hs := no u.up w.up ht (Icc_subset_Icc_right hf) p.A w.hi ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩
      (by simpa only [u.up_left,w.up_left] using hq)
    rw [w.up_right,←u.rising_up ht] at hs
    exact hs.not_ge (u.rising_nonneg ht')

include u w in
theorem same_faster (ha : h.x 0 < k.x 0) : Faster h k :=
  u.faster w ha (u.wider w ha).1 (u.wider w ha).2

end Lap

end
end FourCycles.Variation
