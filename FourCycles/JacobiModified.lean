module

public import FourCycles.JacobiOuter

@[expose] public section

/-!
# The modified root on the rising interior branch

The true reciprocal fifth root is continued by solving a first
order equation in height, then kept constant after the force
slope reaches one quarter. Both one-sided tests are retained
when these two joins coincide.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter Response Motion
open scoped Topology

namespace Motion.Leg

variable {M τ : ℝ → ℝ} {T E d : ℝ} {v : Traversal M τ E} {p : Leg v T d}

namespace Law

variable (h : p.Law)

def D (y : ℝ) := deriv (deriv h.l) y / (5*deriv h.l y)
def S (y : ℝ) := 6 - 5*deriv h.l y*deriv (deriv (deriv h.l)) y/(deriv (deriv h.l) y)^2
def ξ (y : ℝ) := 9/5*(1/4-h.l y)
def η (y : ℝ) := -h.ξ y/h.W y

def Original (y : ℝ) : Prop := ∃ α : ℝ, α < 1 ∧ 0 < h.S y+1-α ∧
  (1+3*α)^2/100 < (h.l y-6/25+α*h.D y*h.W y)*(h.S y+1-α)

variable {y : ℝ}

theorem η_deriv (hy : y ∈ Ioc 0 p.fold.H) (hw : h.W y ≠ 0) :
    HasDerivAt h.η ((h.ξ y*h.l y+9/5*deriv h.l y*h.W y)/h.W y^2) y := by
  have hd := ((h.slope _ hy).hasDerivAt.const_sub (1/4)).const_mul (9/5)
  convert! hd.neg.div (h.force _ hy) hw using 1
  simp only [ξ,Pi.neg_apply]
  ring

theorem D_deriv (hc : ContDiffAt ℝ 3 h.l y) (hp : 0 < deriv h.l y) (hq : 0 < deriv (deriv h.l) y) :
    HasDerivAt (-h.D) ((h.S y-1)*(h.D y)^2) y := by
  have h₁ : ContDiffAt ℝ 2 (deriv h.l) y := hc.derivWithin (by norm_num)
  have h₂ : ContDiffAt ℝ 1 (deriv (deriv h.l)) y := h₁.derivWithin (by norm_num)
  have hd := ((h₂.differentiableAt one_ne_zero).hasDerivAt.div
    ((h₁.differentiableAt (by norm_num)).hasDerivAt.const_mul 5) (show 5*deriv h.l y ≠ 0 by positivity)).neg
  apply hd.congr_deriv
  unfold D S
  field_simp
  ring

end Law

/-- The rising interval and the pointwise tests of Proposition 14.7.
The two heights "cut" and "join" may agree. -/
structure Rising (h : p.Law) where
  low : ℝ
  cut : ℝ
  join : ℝ
  positive : 0 < low
  cuts : low < cut
  order : cut ≤ join
  top : join < p.fold.H
  quarter : h.l join = 1/4
  regular : ∀ y ∈ Ioc low p.fold.H, ContDiffAt ℝ 3 h.l y
  rise : ∀ y ∈ Ioc low p.fold.H, 0 < deriv h.l y
  convex : ∀ y ∈ Ioc low p.fold.H, 0 < deriv (deriv h.l) y
  force : ∀ y ∈ Ioc low p.fold.H, 0 < h.W y
  original : ∀ y ∈ Ioo low cut, h.Original y
  late : ∀ y ∈ Icc cut p.fold.H, h.ξ y < h.D y*h.W y

namespace Rising

variable {h : p.Law} (r : Rising h) {y : ℝ}

def A (_ : Rising h) (y : ℝ) := Profiles.root (deriv h.l y)

def B (y : ℝ) := r.A r.cut * Real.exp (∫ t in r.cut..y, h.η t)

def C (_ : ℝ) := r.B r.join

def replacement (y : ℝ) := if y < r.cut then r.A y else if y < r.join then r.B y else r.C y

def scale (y : ℝ) := r.A y/r.replacement y

theorem Apos (y : ℝ) : 0 < r.A y := Profiles.root_pos _
theorem Bpos (y : ℝ) : 0 < r.B y := mul_pos (r.Apos _) (Real.exp_pos _)
theorem Cpos (y : ℝ) : 0 < r.C y := r.Bpos _

theorem pos (y : ℝ) : 0 < r.replacement y := by
  unfold replacement
  split
  · exact r.Apos _
  split
  · exact r.Bpos _
  · exact r.Cpos _

theorem scalePos (y : ℝ) : 0 < r.scale y := div_pos (r.Apos _) (r.pos _)

theorem A_eq_B : r.A r.cut = r.B r.cut := by simp [B]

theorem low_top : r.low < p.fold.H := (r.cuts.trans_le r.order).trans r.top
theorem cut_top : r.cut < p.fold.H := r.order.trans_lt r.top
theorem below (hy : y ∈ Ioc r.low p.fold.H) : y ∈ Ioc 0 p.fold.H := ⟨r.positive.trans hy.1,hy.2⟩
theorem middle (hy : y ∈ Icc r.cut r.join) : y ∈ Ioo r.low p.fold.H :=
  ⟨r.cuts.trans_le hy.1,hy.2.trans_lt r.top⟩

theorem rising : StrictMonoOn h.l (Icc r.low p.fold.H) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun y hy => (h.slope y ⟨r.positive.trans_le hy.1,hy.2⟩).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ hy => r.rise _ (Ioo_subset_Ioc_self hy)

theorem Dpos (hy : y ∈ Ioc r.low p.fold.H) : 0 < h.D y :=
  div_pos (r.convex _ hy) (mul_pos (by norm_num) (r.rise _ hy))

theorem Ap (hy : y ∈ Ioc r.low p.fold.H) : HasDerivAt r.A (r.A y*(-h.D y)) y := by
  have hd : ContDiffAt ℝ 2 (deriv h.l) y := (r.regular _ hy).derivWithin (by norm_num)
  have hb := r.rise _ hy
  apply Profiles.root_deriv hb
  apply (hd.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
  unfold Law.D
  field_simp

theorem Bp (hy : y ∈ Ioo r.low p.fold.H) : HasDerivAt r.B (r.B y*h.η y) y := by
  have hc : ∀ x ∈ Ioo r.low p.fold.H, ContinuousAt h.η x := by
    intro x hx
    have h' := Ioo_subset_Ioc_self hx
    exact (h.η_deriv (r.below h') (r.force _ h').ne').continuousAt
  have hb : HasDerivAt (fun u => ∫ t in r.cut..u, h.η t) (h.η y) y := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      exact (hc t ⟨(lt_min r.cuts hy.1).trans_le ht.1,ht.2.trans_lt (max_lt r.cut_top hy.2)⟩).continuousWithinAt
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (fun _ ht => (hc _ ht).continuousWithinAt) y hy
    · exact hc y hy
  apply (hb.exp.const_mul (r.A r.cut)).congr_deriv
  unfold B
  ring

theorem Cp (y : ℝ) : HasDerivAt r.C (r.C y*0) y := by
  rw [mul_zero]
  exact hasDerivAt_const _ _

theorem before (hy : y ≤ r.cut) : r.replacement y = r.A y := by
  rcases hy.lt_or_eq with hh|rfl
  · rw [replacement,ite_eq_left hh]
  rw [r.A_eq_B,replacement,ite_eq_right (lt_irrefl _)]
  split
  · rfl
  · rename_i h
    exact congrArg r.B (le_antisymm (le_of_not_gt h) r.order)

theorem between (hy : y ∈ Icc r.cut r.join) : r.replacement y = r.B y := by
  rw [replacement,ite_eq_right hy.1.not_gt]
  rcases hy.2.lt_or_eq with hh|rfl
  · rw [ite_eq_left hh]
  · rw [ite_eq_right (lt_irrefl _)]; rfl

theorem after (hy : r.join ≤ y) : r.replacement y = r.C y := by
  rw [replacement,ite_eq_right (r.order.trans hy).not_gt,ite_eq_right hy.not_gt]

theorem unchanged (hy : y ≤ r.cut) : r.scale y = 1 := by
  rw [scale,r.before hy,div_self (r.Apos _).ne']

theorem gap (hy : y ∈ Icc r.cut p.fold.H) : -h.D y < h.η y := by
  apply (lt_div_iff₀ (r.force _ ⟨r.cuts.trans_le hy.1,hy.2⟩)).mpr
  linarith only [r.late _ hy]

private theorem decreasing {i j : ℝ} {f Dfun : ℝ → ℝ} (hi : r.low < i) (hj : j ≤ p.fold.H)
    (eq : ∀ y ∈ Icc i j, r.replacement y = f y)
    (hd : ∀ y ∈ Icc i j, HasDerivAt f (f y*Dfun y) y) (hm : ∀ y ∈ Ioo i j, -h.D y < Dfun y) :
    AntitoneOn r.scale (Icc i j) := by
  have hr (y : ℝ) (hy : y ∈ Icc i j) : 0 < f y := (eq _ hy) ▸ r.pos y
  have ht (y : ℝ) (hy : y ∈ Icc i j) : y ∈ Ioc r.low p.fold.H := ⟨hi.trans_le hy.1,hy.2.trans hj⟩
  have ha : StrictAntiOn (r.A/f) (Icc i j) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y hy => ((r.Ap (ht _ hy)).div (hd _ hy) (hr _ hy).ne').continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro y hy
    have hh := Ioo_subset_Icc_self hy
    have hf := hr _ hh
    rw [((r.Ap (ht _ hh)).div (hd _ hh) hf.ne').deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hf)
    linarith only [mul_lt_mul_of_pos_right (hm _ hy) (mul_pos (r.Apos y) hf)]
  intro x hx y hy hxy
  rw [scale,scale,eq _ hx,eq _ hy]
  exact ha.antitoneOn hx hy hxy

theorem antitone : AntitoneOn r.scale (Icc r.cut p.fold.H) := by
  have h₁ := r.decreasing r.cuts r.top.le (fun _ hy => r.between hy) (fun _ hy => r.Bp (r.middle hy))
    (fun _ hy => r.gap ⟨hy.1.le,(hy.2.trans r.top).le⟩)
  have hm := r.cuts.trans_le r.order
  have h₂ := r.decreasing (Dfun := fun _ => 0) hm le_rfl (fun _ hy => r.after hy.1) (fun y _ => r.Cp y)
    (fun _ hy => neg_neg_of_pos (r.Dpos ⟨hm.trans hy.1,hy.2.le⟩))
  intro x hx y hy hxy
  rcases le_total y r.join with h|h
  · exact h₁ ⟨hx.1,hxy.trans h⟩ ⟨hy.1,h⟩ hxy
  rcases le_total r.join x with h'|h'
  · exact h₂ ⟨h',hx.2⟩ ⟨h,hy.2⟩ hxy
  exact (h₂ ⟨le_rfl,r.top.le⟩ ⟨h,hy.2⟩ h).trans (h₁ ⟨hx.1,h'⟩ ⟨r.order,le_rfl⟩ h')

theorem quarterLow (hy : y ∈ Ico r.low r.join) : h.l y < 1/4 := by
  rw [←r.quarter]
  exact r.rising ⟨hy.1,(hy.2.trans r.top).le⟩ ⟨r.cuts.le.trans r.order,r.top.le⟩ hy.2

theorem quarterHigh (hy : y ∈ Icc r.join p.fold.H) : 1/4 ≤ h.l y := by
  have hj := r.cuts.le.trans r.order
  rw [←r.quarter]
  exact r.rising.monotoneOn ⟨hj,r.top.le⟩ ⟨hj.trans hy.1,hy.2⟩ hy.1

theorem η_zero : h.η r.join = 0 := by simp [Law.η,Law.ξ,r.quarter]

variable {σ x : ℝ}
  (hs : σ^2 = 1) (hx : point σ x ∈ Ioo (0:ℝ) 1)
  (hy : p.visits.heightAt σ x ∈ Ioo r.low p.fold.H)

def originalData : RootData p.F σ x := by
  have hi := Ioo_subset_Ioc_self hy
  exact p.visits.rootData (d := -h.D) hs hx (r.Apos _)
    (Eventually.mono (isOpen_Ioo.mem_nhds hy) (fun _ hz => r.Ap (Ioo_subset_Ioc_self hz)))
    (h.D_deriv (r.regular _ hi) (r.rise _ hi) (r.convex _ hi)).differentiableAt

def middleData : RootData p.F σ x := by
  have hi := Ioo_subset_Ioc_self hy
  exact p.visits.rootData (d := h.η) hs hx (r.Bpos _)
    (Eventually.mono (isOpen_Ioo.mem_nhds hy) (fun _ hz => r.Bp hz))
    (h.η_deriv (r.below hi) (r.force _ hi).ne').differentiableAt

def flatData : RootData p.F σ x :=
  p.visits.rootData (d := fun _ => 0) hs hx (r.Cpos _)
    (Eventually.of_forall r.Cp) (differentiableAt_const _)

theorem original_test (hc : p.visits.heightAt σ x < r.cut) :
    (r.originalData hs hx hy).InteriorBounds := by
  let t := r.originalData hs hx hy
  have h₀ : x ≠ 0 := by rintro rfl; rw [p.height_turn] at hc; exact hc.not_ge r.cut_top.le
  have hr := Ioo_subset_Ioc_self hy
  have hl : t.l = h.l t.y := h.a t.time
  have he : t.W = h.W t.y := h.matchForce _ (p.height_pos hx)
  have hd : deriv t.d t.y = (h.S t.y-1)*(h.D t.y)^2 :=
    (h.D_deriv (r.regular _ hr) (r.rise _ hr) (r.convex _ hr)).deriv
  obtain ⟨α,hα,hp,ha⟩ := r.original _ ⟨hy.1,hc⟩
  change t.InteriorBounds
  refine .original (h.D t.y) (h.S t.y) α h₀ (r.Dpos hr) rfl (by rw [hd]; ring) hα hp ?_
  rw [hl,he]
  exact ha

theorem middle_test (hc : p.visits.heightAt σ x ≤ r.join) :
    (r.middleData hs hx hy).InteriorBounds := by
  let t := r.middleData hs hx hy
  have hi := Ioo_subset_Ioc_self hy
  have hl : t.l = h.l t.y := h.a t.time
  have he : t.W = h.W t.y := h.matchForce _ (p.height_pos hx)
  have hd : 0 < deriv h.l t.y := r.rise _ hi
  have hw : 0 < h.W t.y := r.force _ hi
  have hη : t.d t.y = -h.ξ t.y / h.W t.y := rfl
  have hh : deriv t.d t.y = (h.ξ t.y*h.l t.y+9/5*deriv h.l t.y*h.W t.y)/h.W t.y^2 :=
    (h.η_deriv (r.below hi) hw.ne').deriv
  change t.InteriorBounds
  rcases hc.lt_or_eq with hc|hc
  · have hξ : 0 < h.ξ t.y := mul_pos (by norm_num) (sub_pos.mpr (r.quarterLow ⟨hy.1.le,hc⟩))
    refine .modified (h.ξ t.y) (-9/5*deriv h.l t.y) (by rw [hl]; rfl) hξ
      (by linarith) (he.symm ▸ hw) (by rw [he]; exact hη) ?_
    rw [he,hl,hh]
    ring
  · have hv : h.l t.y = 1/4 := (congrArg h.l hc).trans r.quarter
    have hξ : h.ξ t.y = 0 := by rw [Law.ξ,hv,sub_self,mul_zero]
    exact .flat (hl.trans hv).ge (by rw [hη,hξ,neg_zero,zero_div]) (by rw [hh,hξ,zero_mul,zero_add]; positivity)

theorem flat_test (hc : r.join ≤ p.visits.heightAt σ x) : (r.flatData hs hx).InteriorBounds := by
  let t := r.flatData hs hx
  have hl : t.l = h.l t.y := h.a t.time
  exact .flat (hl.ge.trans' (r.quarterHigh ⟨hc,(p.height_pos hx).2⟩)) rfl (by
    change 0 ≤ deriv (fun _ : ℝ => (0:ℝ)) t.y
    rw [deriv_const])

end Rising
end Motion.Leg

end FourCycles.Jacobi
