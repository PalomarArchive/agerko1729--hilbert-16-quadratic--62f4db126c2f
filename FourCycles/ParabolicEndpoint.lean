module

public import FourCycles.ParabolicIncrease

@[expose] public section

/-!
# Endpoint formulas for the second response

Subtracting a constant multiple of the velocity from the height
column freezes the outgoing section. The corresponding second
variation and a homogeneous column give a smooth primitive of
the Green diagonal times the right column.
-/

namespace FourCycles.Quarter.Parabolic

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u : Data} {a : Phase} {s : ℝ}

def jerk (a : Phase) := -acc a-slope a.2.2 (x a)*v a

namespace ExistsAt

variable (h : ExistsAt a)
include h

theorem Sd : HasDerivAt (fun s => slope a.2.2 (x (s,a.2))) (a.2.2.2*v a) a.1 :=
  (h.xd.const_mul a.2.2.2).const_add a.2.2.1

theorem jd : HasDerivAt (fun s => jerk (s,a.2))
    (-jerk a-slope a.2.2 (x a)*acc a-a.2.2.2*v a^2) a.1 := by
  convert! h.Ad.neg.sub (h.Sd.mul h.vd) using 1
  unfold jerk
  ring

theorem Bd : HasDerivAt (fun s => B (s,a.2))
    (-B a-slope a.2.2 (x a)*U a-a.2.2.2*v a*Y a) a.1 := by
  have hd := h.Ud.neg.sub (h.Sd.mul h.Yd)
  have hw : (fun s => B (s,a.2)) =ᶠ[𝓝 a.1] fun s => -U (s,a.2)-slope a.2.2 (x (s,a.2))*Y (s,a.2) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually h.near).mono fun s h => h.B_eq
  convert! hd.congr_of_eventuallyEq hw using 1
  ring

theorem Nd : HasDerivAt (fun s => N (s,a.2))
    (-N a-slope a.2.2 (x a)*Z a-a.2.2.2*Y a^2) a.1 := by
  have hd := mixed e₀ h.Us (h.near.mono fun p h => h.Ud)
  have hC : ContDiffAt ℝ ω B a := δ_smooth h.As _
  have hs := ((δ_rate h.xs e₀).const_mul a.2.2.2).const_add a.2.2.1
  have hq := (δ_rate h.Us e₀).neg.sub (hs.mul (δ_rate h.Ys e₀))
  have he : (fun t => B (a.1,move a.2 e₀ t)) =ᶠ[𝓝 0]
      (fun t => -U (a.1,move a.2 e₀ t)-slope a.2.2 (x (a.1,move a.2 e₀ t))*Y (a.1,move a.2 e₀ t)) := by
    filter_upwards [(before a e₀).eventually h.near] with t ht
    rw [ht.B_eq,show (move a.2 e₀ t).2 = a.2.2 by simp [move,e₀,Prod.ext_iff]]
  have ha := (δ_rate hC e₀).unique (hq.congr_of_eventuallyEq he)
  simp only [move_start] at ha
  rw [ha] at hd
  convert! hd using 1
  unfold N Z Y slope
  ring

end ExistsAt

namespace Dirichlet

def first (u : Data) := L (out u)
def last (u : Data) := L (back u)
def gap (u : Data) := first u-last u
def curve (a : Phase) := Z (visit a)-2*first a.2*U (visit a)+first a.2^2*acc (visit a)
def curveD (a : Phase) := Parabolic.N (visit a)-2*first a.2*B (visit a)+first a.2^2*jerk (visit a)
def Hs (a : Phase) := -(d a.2 * p a.2^2 / (a.2.2.2*delta a.2^2)) * Real.exp a.1 *
  (l a * curveD a-ld a*curve a)
def H (u : Data) := Hs (u.1,u)-Hs (0,u)

theorem first_eq (hu : u ∈ region) : first u*p u=Y (out u) :=
  div_mul_cancel₀ _ (positive_p hu).ne'

theorem last_eq (hu : u ∈ region) : last u*(-n u)=Y (back u) := by
  rw [last,L,end_vel,div_mul_cancel₀ _ (neg_ne_zero.mpr (positive_n hu).ne')]

theorem gap_eq (hu : u ∈ region) : delta u = p u*n u*gap u := by
  rw [delta,←first_eq hu,←last_eq hu,gap]
  ring

theorem first_s (hu : u ∈ region) : ContDiffAt ℝ ω first u :=
  ((launched hu).Ys.div (launched hu).vs (positive_p hu).ne').comp _ (out_s hu)

namespace Valid
variable (h : Valid a)
include h

theorem shifted : Y (visit a)-first a.2*v (visit a) = delta a.2/p a.2*m a := by
  have hn := h.2.1
  have hp := (positive_p h.1).ne'
  rw [m,←first_eq h.1]
  field_simp

theorem curve_s : ContDiffAt ℝ ω curve a := by
  have hg := (first_s h.1).comp a contDiffAt_snd
  exact (((h.2.2.Zs.comp _ h.smooth).sub ((contDiffAt_const.mul hg).mul
    (h.2.2.Us.comp _ h.smooth))).add ((hg.pow 2).mul (h.2.2.As.comp _ h.smooth)))

theorem curveD_s : ContDiffAt ℝ ω curveD a := by
  have hj : ContDiffAt ℝ ω jerk (visit a) := by
    have hv := h.2.2.vs
    have hx := h.2.2.xs
    have ha := h.2.2.As
    unfold jerk slope
    fun_prop
  have hg := (first_s h.1).comp a contDiffAt_snd
  have hN := δ_smooth h.2.2.Us e₀
  have hB := δ_smooth h.2.2.As e₀
  exact ((hN.comp _ h.smooth).sub ((contDiffAt_const.mul hg).mul
    (hB.comp _ h.smooth))).add ((hg.pow 2).mul (hj.comp _ h.smooth))

theorem H_s (hp : a.2.2.2 ≠ 0) : ContDiffAt ℝ ω Hs a := by
  have hd := (d_smooth h.1).comp a contDiffAt_snd
  have hl := (p_s h.1).comp a contDiffAt_snd
  have he := (delta_smooth h.1).comp a contDiffAt_snd
  exact ((((hd.mul (hl.pow 2)).div (contDiffAt_snd.snd.snd.mul (he.pow 2))
    (mul_ne_zero hp (pow_ne_zero 2 h.2.1))).neg.mul contDiffAt_fst.exp).mul
    ((h.l_s.mul h.curveD_s).sub (h.ld_s.mul h.curve_s)))

theorem curve_x : HasDerivAt (eval curve a.2) (curveD a) a.1 :=
  ((shift h.2.2.Zd).sub ((shift h.2.2.Ud).const_mul (2*first a.2))).add
    ((shift h.2.2.Ad).const_mul (first a.2^2))

theorem curve_v :
    HasDerivAt (eval curveD a.2) (-curveD a-point a*curve a-a.2.2.2*(delta a.2/p a.2*m a)^2) a.1 := by
  rw [←h.shifted]
  convert! ((shift h.2.2.Nd).sub ((shift h.2.2.Bd).const_mul (2*first a.2))).add
    ((shift h.2.2.jd).const_mul (first a.2^2)) using 1
  unfold curveD curve point visit
  ring

theorem H_rate (hp : a.2.2.2 ≠ 0) : HasDerivAt (eval Hs a.2) (g a*m a) a.1 := by
  have hn := h.2.1
  have hl := (positive_p h.1).ne'
  have hh := (Real.hasDerivAt_exp a.1).const_mul (-(d a.2*p a.2^2/(a.2.2.2*delta a.2^2)))
  convert! hh.mul ((h.lx.mul h.curve_v).sub (h.lv.mul h.curve_x)) using 1
  simp only [Pi.sub_apply,Pi.mul_apply,Prod.mk.eta,eval,g]
  field_simp
  ring

end Valid

def k (u : Data) := 1/(r u*d u)
def j (u : Data) := r u*Real.exp (-u.1)/d u

theorem inv_exp (u : Data) : Real.exp (-u.1) = 1/E u^2 := by
  rw [E,pow_two,←Real.exp_add,add_halves,Real.exp_neg,one_div]

namespace Good

variable (h : Good u)
include h

theorem gap_pos : 0 < gap u := by
  have he := delta_pos h.1
  rw [gap_eq h.1.1] at he
  exact pos_of_mul_pos_right he (mul_pos (positive_p h.1.1) (positive_n h.1.1)).le

theorem sum_id : Quarter.N (r u) (f u)/T u = k u+j u := by
  have hr := h.rpos.ne'
  have hd := h.dpos.ne'
  have hl := (sub_pos.mpr (show 1 < r u^2 by nlinarith only [Dirichlet.hr h.1.1])).ne'
  have hp : 0 < E u := Real.exp_pos _
  rw [T_eq h.1.1,Quarter.N,←r_eq h.1.1,k,j,inv_exp]
  field_simp
  ring

theorem outD : D (out u) = curve (0,u)/p u-u.2.1*Dirichlet.first u-(Dirichlet.first u)^2/2 := by
  have hp := (positive_p h.1.1).ne'
  rw [D,numerator,curve,start_visit,start_vel,←first_eq h.1.1]
  change ((Z _-u.2.1*_)*_ - _ + _) / _ = _
  field_simp
  ring

theorem backD : D (Parabolic.back u) = -curve (u.1,u)/n u - u.2.1*Dirichlet.last u-(Dirichlet.last u)^2/2 -
    gap u^2*(md (u.1,u)-j u) := by
  have hp := (positive_p h.1.1).ne'
  have hn := (positive_n h.1.1).ne'
  have hδ := (delta_pos h.1).ne'
  have hg := h.gap_pos.ne'
  have he : j u = -r u*ld (u.1,u) := by rw [j,h.dl]; ring
  rw [he,D,numerator,curve,md,ld,end_visit,end_vel,←first_eq h.1.1,←last_eq h.1.1,r]
  change ((Z _-u.2.1*_)*_ - _ + _) / _ = _
  rw [gap_eq h.1.1]
  field_simp
  unfold gap
  ring

theorem launch_det : det (out u) = delta u/d u := by
  have hh := (launched h.1.1).det_eq
  change det (out u) = force u.2 0 * Real.exp (-center u) at hh
  rw [hh,show force u.2 0 = 1 by simp [force],one_mul,d,Real.exp_neg]
  have hv := (delta_pos h.1).ne'
  field_simp

theorem launch_linear : U (out u)-Dirichlet.first u*acc (out u) = delta u/(d u*p u) := by
  have he := h.launch_det
  rw [det,start_vel,←first_eq h.1.1] at he
  have hp := (positive_p h.1.1).ne'
  have hd := h.dpos.ne'
  field_simp at he ⊢
  linarith only [he]

theorem launch_quad :
    p u*curveD (0,u) - acc (out u)*curve (0,u) = (u.2.1+Dirichlet.first u)*delta u/d u -
      (delta u/(d u*p u))^2 := by
  have hi := launched h.1.1
  have he := hi.det_column
  have hl : Real.exp (-(out u).1) = det (out u) := by
    rw [hi.det_eq,show force (out u).2.2 (out u).2.1 = 1 by change force u.2 0 = 1; simp [force],one_mul]
  rw [hl,show slope (out u).2.2 (out u).2.1=u.2.1 by change slope u.2 0 = _; simp [slope],
    start_vel,hi.B_eq,←first_eq h.1.1] at he
  rw [←h.launch_linear,mul_div_assoc,←h.launch_det,curveD,curve,start_visit,jerk,hi.B_eq,
    start_vel,←first_eq h.1.1]
  have hd : det (out u) = p u * (U (out u) - Dirichlet.first u*acc (out u)) := by
    rw [det,start_vel,←first_eq h.1.1]
    ring
  rw [hd] at he ⊢
  linear_combination he

theorem launch_acc : acc (out u) = p u*ld (0,u)-n u/d u := by
  have hh := h.first.accel
  rw [fall_eq,start_visit,h.dm,P,N] at hh
  apply mul_left_cancel₀ h.2.2.ne'
  rw [hh]
  ring

theorem launch_rate :
    d u*(curveD (0,u) - ld (0,u)*curve (0,u))/n u =
      (u.2.1+Dirichlet.first u)*gap u-gap u^2*k u-curve (0,u)/p u := by
  have he := h.launch_quad
  rw [h.launch_acc,gap_eq h.1.1] at he
  have hn := (positive_n h.1.1).ne'
  have hp := (positive_p h.1.1).ne'
  have hd := h.dpos.ne'
  rw [k,r]
  field_simp at he ⊢
  linear_combination he

theorem H_id : N u*H u*gap u^2 =
    (u.2.1+Dirichlet.first u)*gap u-gap u^2*k u-curve (0,u)/p u-curve (u.1,u)/n u := by
  rw [←h.launch_rate,H,Hs,Hs,h.left1,h.left0,h.dl,Real.exp_zero,Real.exp_neg,N,gap_eq h.1.1]
  have hn := (positive_n h.1.1).ne'
  have hp := (positive_p h.1.1).ne'
  have hd := h.dpos.ne'
  have he := h.2.2.ne'
  have hg := h.gap_pos.ne'
  field_simp
  ring

theorem right_id : X u = d₀ u - N u*H u := by
  have hQ : Q u ≠ 0 := by
    have hv := T_pos h.1
    intro he
    rw [T,he,zero_mul] at hv
    exact hv.false
  have hg := h.gap_pos.ne'
  rw [X,h.sum_id,G,show T u = Q u*gap u from rfl,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ hQ),
    h.outD,h.backD,d₀]
  have he := h.H_id
  have hn := (positive_n h.1.1).ne'
  have hp := (positive_p h.1.1).ne'
  field_simp at he ⊢
  unfold gap at he ⊢
  linear_combination 2 * he

end Good
def potential (a : Phase) := d a.2 * Real.exp a.1 *
  ((1/4-point a)*l a*m a - (ld a+l a/2)*(md a+m a/2))

def Ks (a : Phase) := (N a.2 * Hs a - potential a)/P a.2
def K (u : Data) := Ks (u.1,u)-Ks (0,u)

theorem Valid.potential_s (h : Valid a) : ContDiffAt ℝ ω potential a := by
  have he := (d_smooth h.1).comp a contDiffAt_snd
  have h₁ := h.l_s
  have h₂ := h.ld_s
  have h₃ := h.m_s
  have h₄ := h.md_s
  have h₅ := h.pos_s
  unfold potential
  fun_prop

theorem Valid.potential_d (h : Valid a) : HasDerivAt (eval potential a.2) (-g a * speed a) a.1 := by
  have hl := h.lv.add (h.lx.div_const 2)
  have hr := h.mv.add (h.mx.div_const 2)
  have hc := (((h.px.const_sub (1/4)).mul h.lx).mul h.mx).sub (hl.mul hr)
  convert! ((Real.hasDerivAt_exp _).const_mul (d a.2)).mul hc using 1
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Prod.mk.eta,g]
  ring

theorem Valid.K_s (h : Valid a) (hp : 0 < a.2.2.2) : ContDiffAt ℝ ω Ks a :=
  ((((N_s h.1).comp a contDiffAt_snd).mul (h.H_s hp.ne')).sub h.potential_s).div
    ((P_s h.1).comp a contDiffAt_snd) (mul_pos hp (positive_p h.1)).ne'

theorem Valid.K_rate (h : Valid a) (hp : 0 < a.2.2.2) : HasDerivAt (eval Ks a.2) (g a*l a) a.1 := by
  convert! (((h.H_rate hp.ne').const_mul (N a.2)).sub h.potential_d).div_const (P a.2) using 1
  have he : P a.2 ≠ 0 := (mul_pos hp (positive_p h.1)).ne'
  rw [h.decomp]
  field_simp
  ring

namespace Good
variable (h : Good u)
include h

theorem p_left : potential (0,u) = c₀ u := by
  rw [potential,h.right0,h.left0,h.dm,c₀,Real.exp_zero]
  have hn := h.dpos.ne'
  field_simp
  ring

theorem p_right : potential (u.1,u) = d₀ u := by
  rw [potential,h.right1,h.left1,h.dl,d₀,Real.exp_neg]
  have hn := h.dpos.ne'
  field_simp
  ring

theorem p_pos (hs : s ∈ Ioo 0 u.1) : 0 < potential (s,u) := by
  have ha := Ioo_subset_Icc_self hs
  exact mul_pos (mul_pos h.dpos (Real.exp_pos _))
    (sub_pos.mpr ((mul_neg_of_neg_of_pos (h.down ha) (h.up ha)).trans
      (mul_pos (mul_pos (h.qpos ha) (h.pair hs).1) (h.pair hs).2)))

theorem potential_gap (s : ℝ) : potential (s,u)-X u =
    N u*(Hs (s,u)-Hs (0,u)) + P u*(Ks (u.1,u)-Ks (s,u)) := by
  rw [h.right_id,H,Ks,Ks,h.p_right]
  have hn := h.Ppos.ne'
  field_simp
  ring

theorem left_id : X u = c₀ u-P u*K u := by
  have hh := h.potential_gap 0
  rw [h.p_left,sub_self,mul_zero,zero_add] at hh
  unfold K
  linarith only [hh]

theorem Hrate (hs : s ∈ Icc 0 u.1) : HasDerivAt (eval Hs u) (g (s,u)*m (s,u)) s :=
  (h.yes hs).H_rate h.2.2.ne'
theorem Krate (hs : s ∈ Icc 0 u.1) : HasDerivAt (eval Ks u) (g (s,u)*l (s,u)) s :=
  (h.yes hs).K_rate h.2.2

theorem H_mono : StrictMonoOn (eval Hs u) (Icc 0 u.1) :=
  rising (fun _ hs => (h.Hrate hs).continuousAt.continuousWithinAt) fun _ hs =>
    (h.Hrate (Ioo_subset_Icc_self hs)).deriv.symm ▸ mul_pos (h.gpos hs) (h.pair hs).2
theorem K_mono : StrictMonoOn (eval Ks u) (Icc 0 u.1) :=
  rising (fun _ hs => (h.Krate hs).continuousAt.continuousWithinAt) fun _ hs =>
    (h.Krate (Ioo_subset_Icc_self hs)).deriv.symm ▸ mul_pos (h.gpos hs) (h.pair hs).1
theorem H_pos : 0 < H u :=
  sub_pos.mpr (h.H_mono (left_mem_Icc.mpr h.Tpos.le) (right_mem_Icc.mpr h.Tpos.le) h.Tpos)
theorem K_pos : 0 < K u :=
  sub_pos.mpr (h.K_mono (left_mem_Icc.mpr h.Tpos.le) (right_mem_Icc.mpr h.Tpos.le) h.Tpos)

end Good
end Dirichlet

end
end FourCycles.Quarter.Parabolic
