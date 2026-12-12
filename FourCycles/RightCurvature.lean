module

public import FourCycles.RightShape

@[expose] public section

/-!
# Curvature on the increasing branch (§7.2)

The two position derivatives are combined with the logarithmic
derivative of the inverse height speed. This gives the second
height derivative divided by the square of that speed.
-/

namespace FourCycles.Source.Right.Shape
open Set Filter
open scoped Topology
noncomputable section
variable (a : Shape) {x : ℝ}

theorem slope_limit (e : ℝ) : Tendsto (a.slope e) atTop (𝓝 1) := by
  let f := fun u : ℝ => (1-a.B*u)*(1-a.C*u)/((1-a.A*u)*(1+u)^3)+
    e*u*(1+a.m*a.A*u)/((1-a.A*u)^3*(1+u))
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have hv := hf.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [show f 0=1 by simp [f]] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop a.A] with x hx
  have ht := a.bounds.pos.trans hx
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hh : 0 < 1-a.A*x⁻¹ := sub_pos.mpr ((div_lt_one ht).mpr hx)
  dsimp only [Function.comp_apply,f,slope,M,N]
  field_simp
  unfold l w; ring

theorem slope_upper {e : ℝ} (hx : a.B < x) (he : 0 ≤ e) (hr : e ≤ a.R x) :
    a.slope e x < 1 := by
  have hf := a.slope_after hx he hr
  have h := lt_add_one x
  refine (hf (le_refl x) h.le h).trans_le (ge_of_tendsto (a.slope_limit e) ?_)
  filter_upwards [eventually_gt_atTop (x+1)] with t ht
  exact (hf h.le (h.trans ht).le ht).le

def rate (x : ℝ) := (3-a.m/a.k)/x-1/a.w x-1/a.l x
def DM (x : ℝ) := (a.part x).P/(a.k*(a.l x)^3*(a.w x)^5)
def DN (x : ℝ) := -(a.part x).Q/(a.k*(a.l x)^5*(a.w x)^3)
def dd (e x : ℝ) := a.DM x+e*a.DN x

theorem Md_deriv (hx : a.A < x) : HasDerivAt a.Md (a.DM x-a.rate x*a.Md x) x := by
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hk := a.k_pos
  have ht := a.bounds.pos.trans hx
  have hn := (hasDerivAt_id x).mul (a.Z_deriv x)
  have hd := ((a.l_deriv x).pow 2).mul ((a.w_deriv x).pow 4)
  convert! hn.div hd (show (a.l x)^2*(a.w x)^4 ≠ 0 by positivity) using 1
  simp only [Md,DM,rate,id_eq,Nat.cast_ofNat,Nat.reduceSub,Pi.mul_apply,Pi.pow_apply]
  field_simp
  unfold k w l Z part cluster
  dsimp only; ring

theorem Nd_deriv (hx : a.A < x) : HasDerivAt a.Nd (a.DN x-a.rate x*a.Nd x) x := by
  have hl := a.l_pos hx
  have hw := a.w_pos hx
  have hk := a.k_pos
  have ht := a.bounds.pos.trans hx
  have hn := (hasDerivAt_id x).neg.mul (a.J_deriv x)
  have hd := ((a.l_deriv x).pow 4).mul ((a.w_deriv x).pow 2)
  convert! hn.div hd (show (a.l x)^4*(a.w x)^2 ≠ 0 by positivity) using 1
  simp only [Nd,DN,rate,id_eq,Nat.cast_ofNat,Nat.reduceSub,Pi.neg_apply,Pi.mul_apply,Pi.pow_apply]
  field_simp
  unfold k w l J part cluster
  dsimp only; ring

theorem sd_deriv (e : ℝ) (hx : a.A < x) :
    HasDerivAt (a.sd e) (a.dd e x-a.rate x*a.sd e x) x := by
  convert! (a.Md_deriv hx).add ((a.Nd_deriv hx).const_mul e) using 1
  unfold sd dd; ring

theorem dd_stationary (hx : a.B < x) (hr : 0 ≤ a.R x) : 0 < a.dd (a.R x) x := by
  have ha := a.bounds.slope.trans hx
  obtain ⟨t,ht,ht'⟩ := a.R_rises hx (a.cut_lt hx hr) (a.Z_nonneg ha hr)
  have he : a.sd (a.R x) =ᶠ[𝓝 x] fun y => -a.Nd y*(a.R y-a.R x) := by
    filter_upwards [eventually_gt_nhds ha] with y hy
    exact a.sd_eq _ hy
  have hv := ((a.Nd_deriv ha).neg.mul (ht'.sub_const (a.R x))).congr_of_eventuallyEq he
  have hh := (a.sd_deriv (a.R x) ha).unique hv
  rw [a.sd_eq (a.R x) ha] at hh
  simp only [sub_self,mul_zero,zero_add,sub_zero,Pi.neg_apply] at hh
  exact hh.symm ▸ mul_pos (neg_pos.mpr (a.Nd_neg ha)) ht

def convex (e x : ℝ) := 5*(a.sd e x)^2+3*(1-a.slope e x)*a.dd e x
def middle (x : ℝ) := (1-a.M x)*a.dd (a.R x) x+(1-a.slope (a.R x) x)*a.DM x

theorem convex_zero (hx : a.B < x) (hr : 0 ≤ a.R x) : 0 < a.convex 0 x := by
  have hv := a.bounds.sign_pos false hx (a.cut_lt hx hr)
  have ha := a.bounds.slope.trans hx
  have hl := a.l_pos ha
  have hw := a.w_pos ha
  have hk := a.k_pos
  have hid : a.k*(a.l x)^4*(a.w x)^8*a.convex 0 x =
      sign false a.m 1 a.A 1 a.B 1 a.C 1 x 1 := by
    simp only [sign,Bool.false_eq_true,if_false,mul_one]
    change _ = 5*a.k*x^2*(a.Z x)^2+3*(a.part x).Y*(a.part x).P
    rw [show (a.part x).Y=a.l x*(a.w x)^3-x^2*(x-a.B)*(x-a.C) by
      unfold part cluster l w; dsimp only; ring]
    simp only [convex,sd,slope,dd,zero_mul,add_zero]
    unfold Md M DM
    field_simp
  exact pos_of_mul_pos_right (hid.symm ▸ hv) (by positivity)

theorem middle_pos (hx : a.B < x) (hr : 0 ≤ a.R x) : 0 < a.middle x := by
  have hv := a.bounds.sign_pos true hx (a.cut_lt hx hr)
  have ha := a.bounds.slope.trans hx
  have hl := a.l_pos ha
  have hw := a.w_pos ha
  have hk := a.k_pos
  have hj := a.J_pos ha
  have hid : a.k*(a.l x)^4*(a.w x)^8*a.J x*a.middle x =
      sign true a.m 1 a.A 1 a.B 1 a.C 1 x 1 := by
    simp only [sign,if_true,mul_one]
    change _ = (a.part x).Y*((a.part x).P*a.J x-a.Z x*(a.part x).Q)+
      ((a.part x).Y*a.J x-a.Z x*(a.part x).H)*(a.part x).P
    rw [show (a.part x).Y=a.l x*(a.w x)^3-x^2*(x-a.B)*(x-a.C) by
      unfold part cluster l w; dsimp only; ring,
      show (a.part x).H=x^2*(x+a.m*a.A) by unfold part cluster; dsimp only; ring]
    unfold middle slope dd M N R DM DN
    field_simp
    ring
  exact pos_of_mul_pos_right (hid.symm ▸ hv) (by positivity)

theorem convex_pos {e : ℝ} (hx : a.B < x) (he : 0 < e) (hr : e ≤ a.R x) :
    0 < a.convex e x := by
  have hh := he.trans_le hr
  have hzero := a.convex_zero hx hh.le
  have hm := a.middle_pos hx hh.le
  have hd := a.dd_stationary hx hh.le
  have hs := a.slope_upper hx hh.le le_rfl
  have hhi : 0 < a.convex (a.R x) x := by unfold convex; positivity
  have hid : (a.R x)^2*a.convex e x =
      (a.R x-e)^2*a.convex 0 x +3*e*(a.R x-e)*a.middle x+e^2*a.convex (a.R x) x := by
    have hv := a.sd_eq (a.R x) (a.bounds.slope.trans hx)
    rw [sub_self,mul_zero] at hv
    unfold convex middle slope dd sd
    unfold sd at hv
    rw [show a.Md x= -a.R x*a.Nd x by linarith only [hv]]
    ring
  apply pos_of_mul_pos_right _ (sq_nonneg (a.R x))
  rw [hid]
  positivity

end
end FourCycles.Source.Right.Shape
