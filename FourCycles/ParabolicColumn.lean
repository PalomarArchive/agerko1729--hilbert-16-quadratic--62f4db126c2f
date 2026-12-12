module

public import FourCycles.ParabolicFamily

@[expose] public section

/-!
# Slope variation of a stationary-start flight

The velocity solves the homogeneous variational equation.
Its weighted Wronskian with the slope variation has derivative
minus the product of position, velocity and the exponential
weight. This gives the sign of the variation on each branch.
-/

namespace FourCycles.Quarter

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Parabolic

variable {u : Data} {k : Plane} {s t : ℝ}

def column := δ e₁ x ∘ lift
def dc := δ e₁ v ∘ lift
def disk (u : Data) := vel u * dc u - acc₀ u * column u
def weighted (u : Data) := Real.exp u.1 * disk u
def quotient (u : Data) := column u / vel u

@[simp] theorem column0 (k : Plane) : column (0,k) = 0 := by simp [column,lift,e₁]
@[simp] theorem dc0 (k : Plane) : dc (0,k) = 0 := by simp [dc,lift]
@[simp] theorem weighted0 (k : Plane) : weighted (0,k) = 0 := by simp [weighted,disk]
@[simp] theorem quotient0 (k : Plane) : quotient (0,k) = 0 := by simp [quotient]

theorem cd (h : ExistsAt (lift u)) : HasDerivAt (fun s => column (s,u.2)) (dc u) u.1 :=
  h.xeq e₁

theorem disk_rate (h : ExistsAt (lift u)) :
    HasDerivAt (fun s => weighted (s,u.2)) (-Real.exp u.1*vel u*pos u) u.1 := by
  have hh := (Real.hasDerivAt_exp u.1).mul ((h.vd.mul (h.veq e₁)).sub (h.Ad.mul (h.xeq e₁)))
  rw [h.varied] at hh
  convert! hh using 1
  simp only [Pi.sub_apply,Pi.mul_apply,vel,pos,lift,Function.comp_apply,e₁]
  ring

theorem Branch.disk_neg (h : Branch (t,k)) (ht : t ≠ 0) : disk (t,k) < 0 := by
  have hc : ContinuousOn (fun s => weighted (s,k)) (uIcc 0 t) :=
    fun s hs => (disk_rate (h _ hs).1).continuousAt.continuousWithinAt
  have hh : weighted (t,k) < weighted (0,k) := by
    rcases lt_or_gt_of_ne ht with hn|hp
    · rw [uIcc_of_ge hn.le] at hc
      have hm : StrictMonoOn (fun s => weighted (s,k)) (Icc t 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
        rw [interior_Icc]
        intro s hs
        have hb := h.cut (mem_uIcc.mpr (Or.inr (Ioo_subset_Icc_self hs)))
        rw [(disk_rate hb.active.1).deriv]
        exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
          (hb.active.positive hs.2)) (hb.below hs.2.ne)
      exact hm ⟨le_rfl,hn.le⟩ ⟨hn.le,le_rfl⟩ hn
    · rw [uIcc_of_le hp.le] at hc
      have hm : StrictAntiOn (fun s => weighted (s,k)) (Icc 0 t) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
        rw [interior_Icc]
        intro s hs
        have hb := h.cut (Icc_subset_uIcc (Ioo_subset_Icc_self hs))
        rw [(disk_rate hb.active.1).deriv]
        exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (neg_neg_of_pos (Real.exp_pos _))
          (hb.active.negative hs.1)) (hb.below hs.1.ne')
      exact hm ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp
  rw [weighted0,weighted] at hh
  exact neg_of_mul_neg_right hh (Real.exp_pos _).le

theorem q_cont (k : Plane) : ContinuousAt (fun t => quotient (t,k)) 0 := by
  have he : divide column (0,k) = 0 := by rw [div0,(cd (base k)).deriv,dc0]
  have hc : ContDiffAt ℝ ω (fun s => column (s,k)) 0 := by
    have hu := δ_smooth (base k).xs e₁
    have h : ContDiffAt ℝ ω (fun s : ℝ => (s,(0:ℝ),k)) 0 := by fun_prop
    exact hu.comp 0 h
  have hh := (div_slice hc (column0 k)).continuousAt
  have hg := (div_vel_smooth (base k)).continuousAt.comp_of_eq
    (show ContinuousAt (fun s : ℝ => (s,k)) 0 by fun_prop) rfl
  apply (hh.div hg (by simp)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t = 0
  · simp [ht,he]
  change column (t,k) / vel (t,k) = divide column (t,k) / divide vel (t,k)
  rw [←div_eq (u := (t,k)) (column0 _),←div_eq (u := (t,k)) (vel0 _),mul_div_mul_left _ _ ht]

theorem q_rate (h : Ready (s,k)) (hs : s ≠ 0) :
    HasDerivAt (fun t => quotient (t,k)) (disk (s,k)/vel (s,k)^2) s := by
  have he : vel (s,k) ≠ 0 := by
    rw [←div_eq (u := (s,k)) (vel0 _)]
    exact mul_ne_zero hs h.2.ne
  convert! (cd h.1).div (vel_d h.1) he using 1
  unfold disk
  ring

theorem Branch.column_pos (h : Branch (t,k)) (ht : t ≠ 0) : 0 < column (t,k) := by
  have hc : ContinuousOn (fun s => quotient (s,k)) (uIcc 0 t) := by
    intro s hs
    by_cases he : s = 0
    · subst s
      exact (q_cont k).continuousWithinAt
    exact (q_rate (h _ hs) he).continuousAt.continuousWithinAt
  have hm : StrictAntiOn (fun s => quotient (s,k)) (uIcc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro s hs
    have hi := interior_subset hs
    have he : s ≠ 0 := by
      rw [interior_Icc] at hs
      rcases le_total 0 t with hv|hv
      · exact (by simpa only [min_eq_left hv] using hs.1 : 0<s).ne'
      · exact (by simpa only [max_eq_left hv] using hs.2 : s<0).ne
    rw [(q_rate (h _ hi) he).deriv]
    apply div_neg_of_neg_of_pos ((h.cut hi).disk_neg he)
    rw [←div_eq (u := (s,k)) (vel0 _)]
    exact sq_pos_of_ne_zero (mul_ne_zero he (h s hi).2.ne)
  rcases lt_or_gt_of_ne ht with hn|hp
  · have he := hm right_mem_uIcc left_mem_uIcc hn
    change quotient (0,k) < column (t,k) / vel (t,k) at he
    rw [quotient0,div_pos_iff_of_pos_right (h.active.positive hn)] at he
    exact he
  · have he := hm left_mem_uIcc right_mem_uIcc hp
    change column (t,k)/vel (t,k) < quotient (0,k) at he
    rw [quotient0,div_lt_iff_of_neg (h.active.negative hp),zero_mul] at he
    exact he

theorem first_column (h : ExistsAt (lift (s,k))) (b : ℝ) :
    fderiv ℝ x (lift (s,k)) (b,e₁) = b*vel (s,k)+column (s,k) := by
  have he := (along h.xs).unique h.xd
  rw [show (b,e₁) = b • ((1,0) : Phase) + (0,e₁) by simp,map_add,map_smul,smul_eq_mul,he]
  rfl

theorem height_column (h : u ∈ region) : 0 < vary height e₁ u := by
  let r := move u e₁
  have hd : HasDerivAt (fun t => ((0:ℝ),(r t).2)) e₁ 0 :=
    (hasDerivAt_const _ _).prodMk (move_rate u e₁).snd
  have hc := push e₁ ((positive_center h).differentiableAt (by simp))
  have ht : HasDerivAt (fun t => (r t).1) 0 0 := (move_rate u e₁).fst
  have ho : HasDerivAt (out ∘ r) (vary center e₁ u,e₁) 0 := hc.prodMk hd
  have hb : HasDerivAt (back ∘ r) (vary center e₁ u,e₁) 0 := by
    have hr := (hc.add ht).prodMk hd
    rwa [add_zero] at hr
  have hl := ((launched h).xs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ho (by simp [r])
  have hr := ((returned h).xs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hb (by simp [r])
  have eq : (height ∘ r) =ᶠ[𝓝 0] x ∘ (back ∘ r) := by
    filter_upwards [(move_lim _ _).eventually (smooth h).2] with t ht
    exact (end_height ht).symm
  have hg := push e₁ ((h_s h).differentiableAt (by simp))
  have h₁ := hg.unique hl
  have h₂ := hg.unique (hr.congr_of_eventuallyEq eq)
  have hh := cuts h
  rcases le_total 0 (vary center e₁ u) with hv|hv
  · rw [h₁,show out u = lift (center u,u.2) from rfl,first_column hh.left.active.1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hv (positive_p h).le) (hh.left.column_pos hh.before.ne)
  rw [h₂,show back u = lift (center u+u.1,u.2) from rfl,first_column hh.right.active.1]
  exact add_pos_of_nonneg_of_pos (mul_nonneg_of_nonpos_of_nonpos hv (hh.right.active.negative hh.after).le)
    (hh.right.column_pos hh.after.ne')

theorem increasing : family.increasing := by
  intro u hu
  have hd := push e₁ ((h_s hu.1).differentiableAt (by simp))
  have ha : HasDerivAt (fun t => (move u e₁ t).2.1) 1 0 := (move_rate u e₁).snd.fst
  have hb : HasDerivAt (fun t => (move u e₁ t).2.2) 0 0 := (move_rate u e₁).snd.snd
  have he := (push e₁ ((input_s hu.1).differentiableAt (by simp))).unique (ha.add (hb.mul hd))
  simp only [zero_mul,zero_add,move_start] at he
  change 0 < vary input e₁ u
  rw [he]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu.2.2 (height_column hu.1).le)

end Parabolic

end
end FourCycles.Quarter
