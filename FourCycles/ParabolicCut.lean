module

public import FourCycles.ParabolicFlow

@[expose] public section

/-!
# Regular equal-height cuts of a stationary-start solution

A branch is followed only while its velocity has the ordinary
sign. Division by signed elapsed time makes this an open
condition, including at the stationary start.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {s t : ℝ}

def lift (u : Data) : Phase := (u.1,0,u.2)
def pos := x ∘ lift
def vel := v ∘ lift
def acc₀ := acc ∘ lift

@[simp] theorem pos0 (k : Plane) : pos (0,k) = 0 := by simp [pos,lift]
@[simp] theorem vel0 (k : Plane) : vel (0,k) = 0 := by simp [vel,lift]
@[simp] theorem acc0 (k : Plane) : acc₀ (0,k) = -1 := by simp [acc₀,lift,force]

theorem lift_smooth : ContDiff ℝ ω lift := by unfold lift; fun_prop

theorem pos_d (h : ExistsAt (lift u)) :
    HasDerivAt (fun t => pos (t,u.2)) (vel u) u.1 := h.xd

theorem vel_d (h : ExistsAt (lift u)) :
    HasDerivAt (fun t => vel (t,u.2)) (acc₀ u) u.1 := h.vd

def divide (f : Data → ℝ) (u : Data) :=
  if u.1 = 0 then deriv (fun t => f (t,u.2)) 0 else f u / u.1

theorem div_eq {f : Data → ℝ} (h : f (0,u.2) = 0) : u.1 * divide f u = f u := by
  obtain ⟨t,k⟩ := u
  by_cases he : t=0
  · subst t; simpa only [zero_mul] using h.symm
  · simp only [divide,ite_eq_right he]
    exact mul_div_cancel₀ _ he

theorem div0 (f : Data → ℝ) (k : Plane) :
    divide f (0,k) = deriv (fun t => f (t,k)) 0 := by simp [divide]

theorem div_smooth {f : Data → ℝ} (hf : ∀ k, ContDiffAt ℝ ∞ f (0,k))
    (h₀ : ∀ k, f (0,k) = 0) (k : Plane) : ContDiffAt ℝ ∞ (divide f) (0,k) := by
  apply (Joint.smooth_divide (hf k)).congr_of_eventuallyEq
  filter_upwards [Joint.division (hf k)] with ⟨t,b⟩ h
  rw [h₀,zero_add] at h
  by_cases ht : t = 0
  · subst t
    have he : (fun t => f (t,b)) =ᶠ[𝓝 0] fun t => t * Joint.divide f (t,b) := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (Joint.division (hf b))]
        with t h
      simpa only [id_eq,h₀,zero_add] using h
    have hd := (Joint.smooth_divide (hf b)).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hh := ((hasDerivAt_id' (0:ℝ)).mul (hd.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq he
    rw [div0,hh.deriv]
    simp
  · exact mul_left_cancel₀ ht ((div_eq (u := (t,b)) (h₀ b)).trans h)

theorem div_slice {f : Data → ℝ} (hf : ContDiffAt ℝ ω (fun t => f (t,k)) 0)
    (h₀ : f (0,k) = 0) : ContDiffAt ℝ ω (fun t => divide f (t,k)) 0 := by
  obtain ⟨w,hw,hz,he⟩ := Response.Turn.first_factor hf h₀
  apply hw.congr_of_eventuallyEq
  filter_upwards [he] with t ht
  by_cases h : t=0
  · subst t; exact (div0 f k).trans hz.symm
  exact mul_left_cancel₀ h ((div_eq (u := (t,k)) h₀).trans ht)

theorem pos_smooth (h : ExistsAt (lift u)) : ContDiffAt ℝ ω pos u :=
  h.xs.comp u lift_smooth.contDiffAt

theorem vel_smooth (h : ExistsAt (lift u)) : ContDiffAt ℝ ω vel u :=
  h.vs.comp u lift_smooth.contDiffAt

theorem base (k : Plane) : ExistsAt (lift (0,k)) := origin _

@[simp] theorem div_vel0 (k : Plane) : divide vel (0,k) = -1 := by
  rw [div0,(vel_d (base k)).deriv,acc0]

@[simp] theorem div_pos0 (k : Plane) : divide pos (0,k) = 0 := by
  rw [div0,(pos_d (base k)).deriv,vel0]

theorem div_vel_smooth (h : ExistsAt (lift u)) : ContDiffAt ℝ ∞ (divide vel) u := by
  obtain ⟨t,k⟩ := u
  by_cases he : t = 0
  · subst t
    exact div_smooth (fun y => (vel_smooth (base y)).of_le le_top) vel0 k
  apply (((vel_smooth h).of_le le_top).div contDiffAt_fst he).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually_ne he] with q h
  exact ite_eq_right h

def Ready (u : Data) := ExistsAt (lift u) ∧ divide vel u < 0

theorem Ready.near (h : Ready u) : ∀ᶠ b in 𝓝 u, Ready b :=
  (lift_smooth.continuous.continuousAt.eventually h.1.near).and
    ((div_vel_smooth h.1).continuousAt.eventually_lt continuousAt_const h.2)

theorem ready0 (k : Plane) : Ready (0,k) := ⟨base _,by simp⟩

def Branch (u : Data) := ∀ s ∈ uIcc 0 u.1, Ready (s,u.2)

theorem branch0 (k : Plane) : Branch (0,k) := by
  simpa [Branch] using ready0 k

theorem Branch.active (h : Branch u) : Ready u := h _ right_mem_uIcc

theorem Branch.cut (h : Branch u) (hs : s ∈ uIcc 0 u.1) : Branch (s,u.2) :=
  fun _ ht => h _ ((uIcc_subset_uIcc left_mem_uIcc hs) ht)

theorem Branch.near (h : Branch u) : ∀ᶠ a in 𝓝 u, Branch a := by
  have hh : ∀ᶠ a in 𝓝 u, ∀ r ∈ Icc (0:ℝ) 1, Ready (r*a.1,a.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have he : r*u.1 ∈ uIcc 0 u.1 := by
      rw [mem_uIcc]
      rcases le_total 0 u.1 with hp|hp
      · left; constructor <;> nlinarith only [hp,hr.1,hr.2]
      · right; constructor <;> nlinarith only [hp,hr.1,hr.2]
    exact ((continuousAt_snd.mul continuousAt_fst.fst).prodMk continuousAt_fst.snd).eventually
      (h _ he).near
  filter_upwards [hh] with a ha s hs
  rcases lt_trichotomy 0 a.1 with hp|he|hn
  · rw [uIcc_of_le hp.le] at hs
    simpa [hp.ne'] using ha (s/a.1) ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2⟩
  · have hz : s=0 := by simpa [←he] using hs
    rw [hz]; exact ready0 _
  · rw [uIcc_of_ge hn.le] at hs
    simpa [hn.ne] using ha (s/a.1) ⟨div_nonneg_of_nonpos hs.2 hn.le,
      (div_le_iff_of_neg hn).mpr (by simpa using hs.1)⟩

theorem Ready.positive (h : Ready (s,k)) (hs : s<0) : 0 < vel (s,k) :=
  (mul_pos_of_neg_of_neg hs h.2).trans_eq (div_eq (u := (s,k)) (vel0 k))

theorem Ready.negative (h : Ready (s,k)) (hs : 0<s) : vel (s,k) < 0 :=
  (div_eq (vel0 k)).symm.trans_lt (mul_neg_of_pos_of_neg hs h.2)

theorem Branch.up (h : Branch (s,k)) : StrictMonoOn (fun t => pos (t,k)) (Icc s 0) := by
  have hh (t) (ht : t ∈ Icc s 0) : Ready (t,k) := h t (mem_uIcc.mpr (Or.inr ht))
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (pos_d (hh t ht).1).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  have ha := hh t (Ioo_subset_Icc_self ht)
  exact (pos_d ha.1).deriv.symm ▸ ha.positive ht.2

theorem Branch.down (h : Branch (s,k)) : StrictAntiOn (fun t => pos (t,k)) (Icc 0 s) := by
  have hh (t) (ht : t ∈ Icc 0 s) : Ready (t,k) := h t (mem_uIcc.mpr (Or.inl ht))
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (pos_d (hh t ht).1).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  have ha := hh t (Ioo_subset_Icc_self ht)
  exact (pos_d ha.1).deriv.symm ▸ ha.negative ht.1

theorem Branch.below (h : Branch (s,k)) (hs : s ≠ 0) : pos (s,k) < 0 := by
  rcases lt_or_gt_of_ne hs with hl|hr
  · exact (h.up ⟨le_rfl,hl.le⟩ ⟨hl.le,le_rfl⟩ hl).trans_eq (pos0 k)
  · exact (h.down ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr).trans_eq (pos0 k)

structure Cut (u : Data) (l : ℝ) : Prop where
  before : l < 0
  after : 0 < l+u.1
  left : Branch (l,u.2)
  right : Branch (l+u.1,u.2)
  hits : pos (l,u.2) = pos (l+u.1,u.2)

def region := {u | ∃ l, Cut u l}

def minus (u : Data) := Classical.epsilon (Cut u)
def plus (u : Data) := minus u+u.1

variable {l m : ℝ}

theorem Cut.time (h : Cut u l) : 0 < u.1 := by linarith only [h.before,h.after]

theorem Cut.ordered (h : Cut u l) (g : Cut u m) : l ≤ m := by
  by_contra! hn
  have hi := g.left.up ⟨le_rfl,g.before.le⟩ ⟨hn.le,h.before.le⟩ hn
  have hj := h.right.down ⟨g.after.le,(add_lt_add_left hn _).le⟩ ⟨h.after.le,le_rfl⟩
    (add_lt_add_left hn _)
  exact hi.not_gt (h.hits.trans_lt (hj.trans_eq g.hits.symm))

theorem chosen (hu : u ∈ region) : Cut u (minus u) := Classical.epsilon_spec hu

theorem Cut.actual (h : Cut u l) : minus u = l := by
  have p := chosen (show u ∈ region from ⟨_,h⟩)
  exact le_antisymm (p.ordered h) (h.ordered p)

theorem IVT (ht : 0 < t) (hl : Branch (l,k)) (hr : Branch (m+t,k))
    (hlm : l ≤ m) (hm : m ≤ 0) (ha : 0 ≤ l+t)
    (hu : pos (l,k) ≤ pos (l+t,k)) (hv : pos (m+t,k) ≤ pos (m,k)) : (t,k) ∈ region := by
  let f := fun s => pos (s,k)-pos (s+t,k)
  have hL (s) (hs : s ∈ Icc l m) : Branch (s,k) := hl.cut (mem_uIcc.mpr (Or.inr ⟨hs.1,hs.2.trans hm⟩))
  have hR (s) (hs : s ∈ Icc l m) : Branch (s+t,k) := hr.cut (mem_uIcc.mpr
    (Or.inl ⟨ha.trans (add_le_add_left hs.1 _),add_le_add_left hs.2 _⟩))
  have hc : ContinuousOn f (Icc l m) := by
    intro s hs
    have h₁ := (pos_d (hL s hs).active.1).continuousAt
    have h₂ := (pos_d (hR s hs).active.1).continuousAt
    exact (h₁.sub (h₂.comp_of_eq (continuousAt_id.add continuousAt_const) rfl)).continuousWithinAt
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc hlm hc ⟨sub_nonpos.mpr hu,sub_nonneg.mpr hv⟩
  have he := sub_eq_zero.mp he
  have h₁ := hL q hq
  have h₂ := hR q hq
  have h₃ : q < 0 := by
    refine (hq.2.trans hm).lt_of_ne ?_
    intro hn
    have hp := h₂.below (by linarith : q+t ≠ 0)
    rw [←he,hn,pos0] at hp
    exact hp.false
  have h₄ : 0 < q+t := by
    refine (ha.trans (add_le_add_left hq.1 _)).lt_of_ne ?_
    intro hn
    have hp := h₁.below h₃.ne
    rw [he,←hn,pos0] at hp
    exact hp.false
  exact ⟨q,h₃,h₄,h₁,h₂,he⟩

theorem complete (ht : 0 < t) (hl : Branch (-t,k)) (hr : Branch (t,k)) : (t,k) ∈ region := by
  apply IVT (l := -t) (m := 0) ht hl (by simpa using hr) (neg_nonpos.mpr ht.le) le_rfl (by simp)
  · simpa using (hl.below (neg_ne_zero.mpr ht.ne')).le
  · simpa using (hr.below ht.ne').le

theorem short (k : Plane) : ∀ᶠ u in 𝓝 ((0:ℝ),k), 0 < u.1 → u ∈ region := by
  have he : Tendsto (fun u : Data => (-u.1,u.2)) (𝓝 (0,k)) (𝓝 (0,k)) := by
    simpa only [neg_zero] using
      (show ContinuousAt (fun u : Data => (-u.1,u.2)) (0,k) by fun_prop).tendsto
  filter_upwards [(branch0 k).near,he.eventually (branch0 k).near] with u hu hv h
  exact complete h hv hu

theorem shorter (hu : u ∈ region) (ht : t ∈ Ioc 0 u.1) : (t,u.2) ∈ region := by
  obtain ⟨l,h⟩ := hu
  let a := max l (-t)
  let b := min 0 (l+u.1-t)
  have ha : l ≤ a := le_max_left _ _
  have hb : b ≤ 0 := min_le_left _ _
  have ha' : 0 ≤ a+t := by linarith only [show -t ≤ a from le_max_right _ _]
  have hb' : b+t ≤ l+u.1 := by linarith only [show b ≤ l+u.1-t from min_le_right _ _]
  have hab : a ≤ b := by
    apply max_le <;> apply le_min <;> linarith only [h.before,h.after,ht.1,ht.2]
  have hi := h.left.cut (s := a) (mem_uIcc.mpr (Or.inr ⟨ha,hab.trans hb⟩))
  have hj := h.right.cut (s := b+t) (mem_uIcc.mpr (Or.inl ⟨by linarith,hb'⟩))
  refine IVT ht.1 hi hj hab hb ha' ?_ ?_
  · rcases max_choice l (-t) with hl|hr
    · change a = l at hl
      rw [hl,h.hits]
      exact h.right.down.antitoneOn ⟨by linarith,by linarith [ht.2]⟩
        ⟨h.after.le,le_rfl⟩ (by linarith [ht.2])
    · change a = -t at hr
      rw [show a+t=0 by linarith,pos0]
      exact (hi.below (by linarith [ht.1])).le
  rcases min_choice 0 (l+u.1-t) with hl|hr
  · change b = 0 at hl
    rw [show pos (b,u.2) = 0 by rw [hl,pos0]]
    exact (hj.below (by linarith [ht.1])).le
  · change b = l+u.1-t at hr
    rw [show b+t=l+u.1 by linarith,←h.hits]
    exact h.left.up.monotoneOn ⟨le_rfl,h.before.le⟩ ⟨ha.trans hab,hb⟩ (ha.trans hab)

theorem implicit_cut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E × ℝ → ℝ} {a : E} {l d : ℝ}
    (hf : ContDiffAt ℝ n f (a,l)) (hz : f (a,l)=0)
    (hd : HasDerivAt (fun t => f (a,t)) d l) (hr : d ≠ 0) :
    ∃ g : E → ℝ, g a = l ∧ ContDiffAt ℝ n g a ∧
      (∀ᶠ u in 𝓝 a, f (u,g u) = 0) ∧
      (∀ᶠ p in 𝓝 (a,l), f p = 0 → g p.1 = p.2) := by
  have he := (hf.differentiableAt hn).hasFDerivAt.comp_hasDerivAt l
    ((hasDerivAt_const l a).prodMk (hasDerivAt_id' l))
  rw [hd.unique he] at hr
  have hi : (fderiv ℝ f (a,l) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hr),?_⟩
    ext
    simp
  refine ⟨_,hf.implicitFunction_apply_self hn hi,hf.contDiffAt_implicitFunction hn hi,
    (hf.eventually_apply_implicitFunction hn hi).mono (fun _ h => h.trans hz),?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hn hi] with u h h0
  exact h.mp (h0.trans hz.symm)

theorem smooth (hu : u ∈ region) : ContDiffAt ℝ ω minus u ∧ ∀ᶠ w in 𝓝 u, w ∈ region := by
  obtain ⟨l,h⟩ := hu
  let f := fun p : Data × ℝ => pos (p.2,p.1.2)-pos (p.2+p.1.1,p.1.2)
  have h₁ := h.left.active
  have h₂ := h.right.active
  have hc : ContDiffAt ℝ ω f (u,l) :=
    ((pos_smooth h₁.1).comp (u,l) (contDiffAt_snd.prodMk contDiffAt_fst.snd)).sub
      ((pos_smooth h₂.1).comp (u,l) ((contDiffAt_snd.add contDiffAt_fst.fst).prodMk contDiffAt_fst.snd))
  have hd := (pos_d h₁.1).sub ((pos_d h₂.1).comp_of_eq l ((hasDerivAt_id' l).add_const u.1) rfl)
  obtain ⟨g,he,hg,hn,_⟩ := implicit_cut (by simp) hc (sub_eq_zero.mpr h.hits) hd
    (by have hp := h₁.positive h.before; have hq := h₂.negative h.after; linarith)
  have hh : ∀ᶠ w in 𝓝 u, Cut w (g w) := by
    have hb := hg.continuousAt
    have hr : ContinuousAt (fun w => g w+w.1) u := hb.add continuousAt_fst
    have hl : Branch (g u,u.2) := he.symm ▸ h.left
    have hj : Branch (g u+u.1,u.2) := he.symm ▸ h.right
    filter_upwards [hn,(hb.prodMk continuousAt_snd).eventually hl.near,
      (hr.prodMk continuousAt_snd).eventually hj.near,
      hb.eventually_lt continuousAt_const (he.trans_lt h.before),
      continuousAt_const.eventually_lt hr (he.symm ▸ h.after)] with w hn hh hk hp hq
    exact ⟨hp,hq,hh,hk,sub_eq_zero.mp hn⟩
  exact ⟨hg.congr_of_eventuallyEq (hh.mono fun _ h => h.actual),hh.mono fun _ h => ⟨_,h⟩⟩

theorem open_region : IsOpen region := isOpen_iff_mem_nhds.mpr fun _ h => (smooth h).2

end Parabolic

end
end FourCycles.Quarter
