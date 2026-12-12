module

public import FourCycles.DensityVariation
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Variation of a force along a mechanical excursion

The derivative in launch energy of the normalized force variation at fixed
height extends continuously through the turn. This lets us compare the two
variations by Rolle's theorem without differentiating an improper integral.
-/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace FourCycles.Response.Traversal
open Flight

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E) (W : Family) (φ : ℝ → ℝ)

def coeff (q : Plane) := -φ (v.Y q)/column v.Y v.V v.a v.b q

def corrected (q : Plane) := D W q-v.coeff φ q * D v.Y q

def diffRow (x : ℝ) := W (E,v.ret x)-W (E,v.out x)

def kernel (x : ℝ) := 1/v.R x-1/v.U x

theorem kernel_pos {x : ℝ} (hx : x ∈ Ico 0 v.h) : 0 < v.kernel x :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (v.labels (Ico_subset_Icc_self hx)).2 (v.gap_pos hx))

theorem kernel_c : ContinuousOn v.kernel (Icc 0 v.h) :=
  (continuousOn_const.div v.continuous_R (fun _ hx => (v.labels hx).2.ne')).sub
    (continuousOn_const.div v.continuous_U (fun _ hx => (v.labels hx).1.ne'))

theorem diffRow_stop : v.diffRow W v.h = 0 := by rw [diffRow,v.turn,sub_self]

/-- Normalized variation in physical time. -/
structure Motion : Prop where
  cf : ∀ x ∈ Icc 0 v.h, ContinuousAt φ x
  smooth : ∀ x ∈ Icc 0 v.h, ∀ t, t = v.out x ∨ t = v.ret x → ContDiffAt ℝ ω W (E,t)
  rate : ∀ x ∈ Icc 0 v.h, ∀ t, t = v.out x ∨ t = v.ret x →
    ∀ᶠ q in 𝓝 (E,t), DX W q = v.coeff φ q * DX v.Y q

namespace Motion
variable {v W φ} (d : v.Motion W φ)
include d

theorem cont (t : ℝ → ℝ) (ht : t = v.out ∨ t = v.ret) :
    ContinuousOn (fun x => W (E,t x)) (Icc 0 v.h) ∧
    ContinuousOn (fun x => v.corrected W φ (E,t x)) (Icc 0 v.h) := by
  have hj (x : ℝ) (hx : x ∈ Icc 0 v.h) :
      ContinuousAt (fun x => W (E,t x)) x ∧ ContinuousAt (fun x => v.corrected W φ (E,t x)) x := by
    obtain ⟨hc,hk,hy,hp,he⟩ : ContinuousAt t x ∧ Kinetic v.Y v.V v.a v.b (E,t x) ∧
        v.Y (E,t x) = x ∧ 0 < column v.Y v.V v.a v.b (E,t x) ∧ (t x = v.out x ∨ t x = v.ret x) := by
      rcases ht with rfl | rfl
      · exact ⟨v.co _ hx,v.ko _ hx,v.yo _ hx,(v.labels hx).1,Or.inl rfl⟩
      · exact ⟨v.cr _ hx,v.kr _ hx,v.yr _ hx,(v.labels hx).2,Or.inr rfl⟩
    have hw := d.smooth x hx _ he
    have hcol := smooth_column hk (hy.symm ▸ v.ca _ hx) (hy.symm ▸ v.cb _ hx)
    have hcf : ContinuousAt (v.coeff φ) (E,t x) :=
      ((d.cf _ hx).comp_of_eq hk.position.continuousAt hy).neg.div hcol.continuousAt hp.ne'
    have hcor : ContinuousAt (v.corrected W φ) (E,t x) :=
      (smooth_D hw).continuousAt.sub (hcf.mul (smooth_D hk.position).continuousAt)
    have hrow : ContinuousAt (fun x => (E,t x)) x := continuousAt_const.prodMk hc
    exact ⟨hw.continuousAt.comp_of_eq hrow rfl,hcor.comp_of_eq hrow rfl⟩
  exact ⟨fun x hx => (hj x hx).1.continuousWithinAt,fun x hx => (hj x hx).2.continuousWithinAt⟩

theorem continuous : ContinuousOn (v.diffRow W) (Icc 0 v.h) ∧
    ContinuousOn (v.diffRow (v.corrected W φ)) (Icc 0 v.h) := by
  obtain ⟨hl,hl'⟩ := d.cont _ (Or.inl rfl)
  obtain ⟨hr,hr'⟩ := d.cont _ (Or.inr rfl)
  exact ⟨hr.sub hl,hr'.sub hl'⟩

theorem branch (t : ℝ → ℝ) (ht : t = v.out ∨ t = v.ret) {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    let f := atRow v.Y v.V t
    HasDerivAt (fun x => W (E,t x)) (-φ x/D f (E,x)) x ∧
    HasDerivAt (fun x => v.corrected W φ (E,t x)) (φ x*A f (E,x)/D f (E,x)) x := by
  let f := atRow v.Y v.V t
  let s := Response.crossing v.Y t
  let p := fun w : Plane => (w.1,s w)
  let g := W ∘ p
  have hx₀ := Ioo_subset_Icc_self hx
  have hx₁ := Ioo_subset_Ico_self hx
  have hy (y : ℝ) (hy : y ∈ Icc 0 v.h) : v.Y (E,t y) = y := by
    rcases ht with rfl|rfl
    · exact v.yo _ hy
    · exact v.yr _ hy
  obtain ⟨hc,hk,hd,he,hf,hp,hD⟩ : ContinuousAt t x ∧ Kinetic v.Y v.V v.a v.b (E,t x) ∧
      DX v.Y (E,t x) ≠ 0 ∧ (t x = v.out x ∨ t x = v.ret x) ∧ ContDiffAt ℝ ω f (E,x) ∧
      0 < D f (E,x) ∧ (D f =ᶠ[𝓝 (E,x)] fun w => column v.Y v.V v.a v.b (p w)) := by
    rcases ht with rfl|rfl
    · exact ⟨v.co _ hx₀,v.ko _ hx₀,(v.vo _ hx₁).2,Or.inl rfl,(v.left hx₁).1.smooth,
        (v.branches hx₁).df,((v.ko _ hx₀).germ (hy _ hx₀) (v.vo _ hx₁).2 (v.co _ hx₀)
          (s := 1) (by norm_num) (by simpa using (v.vo _ hx₁).1)).2⟩
    · exact ⟨v.cr _ hx₀,v.kr _ hx₀,(v.vr _ hx₁).2,Or.inr rfl,(v.right hx₁).1.smooth,
        (v.branches hx₁).dg,((v.kr _ hx₀).germ (hy _ hx₀) (v.vr _ hx₁).2 (v.cr _ hx₀)
          (s := -1) (by norm_num) (by simpa using (v.vr _ hx₁).1)).2⟩
  obtain ⟨hs,hY,_⟩ := Response.crossing_smooth hk.position (hy x hx₀) hd hc
  have heq (y : ℝ) (hy' : y ∈ Icc 0 v.h) : p (E,y) = (E,t y) := by
    dsimp only [p,s]; rw [Response.crossing_eq (hy y hy')]
  have hpc : ContDiffAt ℝ ω p (E,x) := contDiffAt_fst.prodMk hs
  have hpt : Tendsto p (𝓝 (E,x)) (𝓝 (E,t x)) := heq x hx₀ ▸ hpc.continuousAt
  have hw := d.smooth x hx₀ _ he
  have hg : ContDiffAt ℝ ω g (E,x) := ((heq x hx₀).symm ▸ hw).comp _ hpc
  have hr : ∀ᶠ q in 𝓝 (E,x), DX g q = -φ q.2 / D f q ∧ D g q = v.corrected W φ (p q) := by
    filter_upwards [hpt.eventually (d.rate x hx₀ _ he),hpt.eventually (hw.eventually (by simp)),
      hpt.eventually (hk.position.eventually (by simp)),hs.eventually (by simp),hY.eventually_nhds,hD]
      with q hrate hw₁ hy₁ hs₁ he₁ hD₁
    obtain ⟨h₁,h₂⟩ := row_rates (τ := s) hy₁ hw₁ hs₁ he₁ hrate
    have hrow : v.Y (p q) = q.2 := he₁.self_of_nhds
    exact ⟨h₁.trans (by rw [coeff,hrow,hD₁]),h₂⟩
  have h₁ : (fun y => W (E,t y)) =ᶠ[𝓝 x] fun y => g (E,y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y h
    exact congrArg W (heq y h).symm
  have h₂ : (fun y => v.corrected W φ (E,t y)) =ᶠ[𝓝 x] fun y => D g (E,y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2,(continuousAt_const.prodMk continuousAt_id).eventually hr]
      with y h h'
    exact (congrArg (v.corrected W φ) (heq y h).symm).trans h'.2.symm
  have h₃ : (fun u => DX g (u,x)) =ᶠ[𝓝 E] fun u => -φ x / D f (u,x) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hr.mono fun _ h => h.1)
  have hm := (derivative_D (smooth_DX hg)).unique
    (((hasDerivAt_const E (-φ x)).div (derivative_D (smooth_D hf)) hp.ne').congr_of_eventuallyEq h₃)
  refine ⟨((derivative_DX hg).congr_of_eventuallyEq h₁).congr_deriv hr.self_of_nhds.1,
    ((derivative_DX (smooth_D hg)).congr_of_eventuallyEq h₂).congr_deriv ?_⟩
  change DX (D g) (E,x) = φ x*A f (E,x)/D f (E,x)
  rw [commute hg,hm,A]
  ring

theorem difference {x : ℝ} (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt (v.diffRow W) (-(v.kernel x*φ x)) x ∧
    HasDerivAt (v.diffRow (v.corrected W φ)) (-(v.kernel x*φ x)*elasticity v.f v.g (E,x)) x := by
  have hl := d.branch _ (Or.inl rfl) hx
  have hr := d.branch _ (Or.inr rfl) hx
  have h := Ioo_subset_Ico_self hx
  have hu := (v.left h).2
  have hv := (v.right h).2
  have hp := (v.labels (Ioo_subset_Icc_self hx)).1
  have hn := (v.labels (Ioo_subset_Icc_self hx)).2
  have hh := (sub_pos.mpr (v.gap_pos h)).ne'
  constructor
  · refine (hr.1.sub hl.1).congr_deriv ?_
    change -φ x/D v.g (E,x)-(-φ x/D v.f (E,x)) = _
    rw [hu,hv,kernel]; ring
  refine (hr.2.sub hl.2).congr_deriv ?_
  change φ x*A v.g (E,x)/D v.g (E,x)-φ x*A v.f (E,x)/D v.f (E,x) = _
  rw [elasticity,hu,hv,kernel]
  field_simp
  ring

theorem integral :
    v.diffRow W 0 = (∫ x in 0..v.h, v.kernel x*φ x) ∧
    W (E,v.out v.h)-W (E,v.out 0) = -(∫ x in 0..v.h, φ x/v.U x) := by
  have hφ : ContinuousOn φ (Icc 0 v.h) := fun _ hx => (d.cf _ hx).continuousWithinAt
  have hc : ContinuousOn (fun x => -(v.kernel x*φ x)) (Icc 0 v.h) := (v.kernel_c.mul hφ).neg
  have hd : ContinuousOn (fun x => -(φ x/v.U x)) (Icc 0 v.h) :=
    (hφ.div v.continuous_U (fun _ hx => (v.labels hx).1.ne')).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le v.pos.le d.continuous.1
    (fun _ hx => (d.difference hx).1) (hc.intervalIntegrable_of_Icc v.pos.le)
  rw [intervalIntegral.integral_neg,v.diffRow_stop,zero_sub] at h
  refine ⟨(neg_inj.mp h).symm,?_⟩
  have hk (x : ℝ) (hx : x ∈ Ioo 0 v.h) : HasDerivAt (fun x => W (E,v.out x)) (-(φ x/v.U x)) x := by
    rw [←(v.left (Ioo_subset_Ico_self hx)).2,←neg_div]
    exact (d.branch _ (Or.inl rfl) hx).1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le v.pos.le (d.cont _ (Or.inl rfl)).1
    hk (hd.intervalIntegrable_of_Icc v.pos.le)
  rw [intervalIntegral.integral_neg] at he
  exact he.symm

theorem positive (hf : ∀ x ∈ Ioo 0 v.h, 0 < φ x) : 0 < v.diffRow W 0 := by
  have hd : StrictAntiOn (v.diffRow W) (Icc 0 v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) d.continuous.1
    rw [interior_Icc]
    intro x hx
    rw [(d.difference hx).1.deriv]
    exact neg_neg_of_pos (mul_pos (v.kernel_pos (Ioo_subset_Ico_self hx)) (hf _ hx))
  exact (v.diffRow_stop W).symm.trans_lt
    (hd (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos)

/-- At zero mean the mixed variation is strictly positive. -/
theorem covariance (h : v.diffRow W 0 = 0)
    (hp : StrictMonoOn (fun x => φ x/v.a x) (Ioo 0 v.h))
    (he : StrictMonoOn (fun x => elasticity v.f v.g (E,x)) (Ioo 0 v.h)) :
    0 < v.diffRow (v.corrected W φ) 0 := by
  obtain ⟨z,hz,h₀⟩ := exists_deriv_eq_zero v.pos d.continuous.1 (h.trans (v.diffRow_stop W).symm)
  rw [(d.difference hz).1.deriv,neg_eq_zero,mul_eq_zero] at h₀
  have hf := h₀.resolve_left (v.kernel_pos (Ioo_subset_Ico_self hz)).ne'
  let c := elasticity v.f v.g (E,z)
  let j := fun x => v.diffRow (v.corrected W φ) x-c*v.diffRow W x
  have hc : ContinuousOn j (Icc 0 v.h) := d.continuous.2.sub (continuousOn_const.mul d.continuous.1)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 v.h) (hne : x ≠ z) : deriv j x < 0 := by
    have ha := v.damping x (Ioo_subset_Ioc_self hx)
    have hv : 0 < φ x*(elasticity v.f v.g (E,x)-c) := by
      rcases lt_or_gt_of_ne hne with hl|hl
      · have hu : φ x/v.a x < 0 := by simpa [hf] using hp hx hz hl
        exact mul_pos_of_neg_of_neg (by simpa using (div_lt_iff₀ ha).mp hu) (sub_neg.mpr (he hx hz hl))
      have hu : 0 < φ x/v.a x := by simpa [hf] using hp hz hx hl
      exact mul_pos (by simpa using (lt_div_iff₀ ha).mp hu) (sub_pos.mpr (he hz hx hl))
    obtain ⟨hl,hr⟩ := d.difference hx
    change deriv (fun x => v.diffRow (v.corrected W φ) x-c*v.diffRow W x) x < 0
    have heq : HasDerivAt j (-(v.kernel x*(φ x*(elasticity v.f v.g (E,x)-c)))) x :=
      (hr.sub (hl.const_mul c)).congr_deriv (by ring)
    exact heq.deriv.trans_lt (neg_neg_of_pos (mul_pos (v.kernel_pos (Ioo_subset_Ico_self hx)) hv))
  have hl : StrictAntiOn j (Icc 0 z) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_right hz.2.le))
    rw [interior_Icc]
    exact fun x hx => hd x ⟨hx.1,hx.2.trans hz.2⟩ hx.2.ne
  have hr : StrictAntiOn j (Icc z v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hz.1.le))
    rw [interior_Icc]
    exact fun x hx => hd x ⟨hz.1.trans hx.1,hx.2⟩ hx.1.ne'
  have hcomp : j v.h < j 0 :=
    (hr (left_mem_Icc.mpr hz.2.le) (right_mem_Icc.mpr hz.2.le) hz.2).trans
      (hl (left_mem_Icc.mpr hz.1.le) (right_mem_Icc.mpr hz.1.le) hz.1)
  simpa only [j,h,diffRow_stop,mul_zero,sub_zero] using hcomp

end Motion
end FourCycles.Response.Traversal
end
