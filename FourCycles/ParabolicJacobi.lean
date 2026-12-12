module

public import FourCycles.ParabolicCompact

@[expose] public section

/-!
# Dirichlet columns of the quadratic flight

Elapsed time starts at the outgoing section. The unit
curvature position is the sampled slope of the original
force. Both Dirichlet columns are formed from the velocity
and the stationary-start variation.
-/

namespace FourCycles.Quarter.Parabolic

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Dirichlet

abbrev Fun := Phase → ℝ

def visit (a : Phase) : Phase := (center a.2 + a.1,0,a.2.2)
def b (u : Data) := u.2.2-u.2.1^2/2
def point (a : Phase) := slope a.2.2 (x (visit a))
def speed (a : Phase) := a.2.2.2 * v (visit a)
def fall (a : Phase) := -speed a-b a.2-point a^2/2
def P (u : Data) := u.2.2*p u
def N (u : Data) := u.2.2*n u
def delta (u : Data) := p u * Y (back u)+n u*Y (out u)
def d (u : Data) := Real.exp (center u)*delta u
def E (u : Data) := Real.exp (u.1/2)
def r (u : Data) := p u / n u
def f (u : Data) := E u/r u
def A (u : Data) := Quarter.A (r u) (f u)
def X (u : Data) := G u/T u^2 + Quarter.N (r u) (f u)/T u

def l (a : Phase) := (n a.2*Y (visit a) + Y (back a.2)*v (visit a))/delta a.2
def ld (a : Phase) := (n a.2*U (visit a) + Y (back a.2)*acc (visit a))/delta a.2
def m (a : Phase) := (p a.2*Y (visit a) - Y (out a.2)*v (visit a))/delta a.2
def md (a : Phase) := (p a.2*U (visit a) - Y (out a.2)*acc (visit a))/delta a.2
def c₀ (u : Data) := -ld (0,u)-1/2
def d₀ (u : Data) := md (u.1,u)+1/2
def g (a : Phase) := d a.2 * Real.exp a.1 * l a * m a

variable {u : Data} {a : Phase} {s : ℝ}

@[simp] theorem start_visit (u : Data) : visit (0,u) = out u := by simp [visit,out,fstCut,lift]
@[simp] theorem end_visit (u : Data) : visit (u.1,u) = back u := rfl
@[simp] theorem turn_visit (u : Data) : visit (-center u,u) = (0,0,u.2) := by simp [visit]

theorem fall_eq (a : Phase) : fall a = a.2.2.2 * acc (visit a) := by
  simp only [fall,point,b,slope,acc,speed,force,visit]
  ring

theorem rQ (h : u ∈ region) : r u = (1+z u)/(1-z u) := by
  rw [(halves h).1,(halves h).2,r]
  have hp := (positive_n h).ne'
  have hv := (total h).ne'
  field_simp

theorem hr (h : u ∈ region) : 1 < r u := (one_lt_div (positive_n h)).mpr (loss h)

theorem r_eq (h : u ∈ region) : E u = f u*r u :=
  (div_mul_cancel₀ _ (zero_lt_one.trans (hr h)).ne').symm

theorem asymmetry (h : u ∈ region) : z u = Quarter.z (r u) := by
  rw [Quarter.z,eq_div_iff (by linarith only [hr h] : r u+1 ≠ 0)]
  unfold r z
  have hp := (positive_n h).ne'
  have hv := (total h).ne'
  field_simp
  unfold V
  ring

theorem weight (u : Data) : W u = E u * Real.exp (center u) := by
  rw [W,E,other,←Real.exp_add]
  congr 1
  ring

theorem T_eq (h : u ∈ region) : T u = E u*d u*(r u - 1/r u) := by
  rw [T,Q,L,L,start_vel,end_vel,weight,d,delta,r]
  have hp := (positive_p h).ne'
  have hn := (positive_n h).ne'
  field_simp
  ring

theorem quarter (h : u ∈ family.domain) : r u ≤ rStar u.1 ∧ TStar u.1 ≤ T u := by
  rw [rQ h.1]
  exact family.quarter h

theorem hf (h : u ∈ family.domain) : 1 < f u :=
  (one_lt_div (zero_lt_one.trans (hr h.1))).mpr ((quarter h).1.trans_lt (rStar_lt (cuts h.1).time))

theorem T_pos (h : u ∈ family.domain) : 0 < T u :=
  ((lowerT_pos (hr h.1) (hf h)).trans (TStar_lower (cuts h.1).time (hr h.1)
    (quarter h).1 (r_eq h.1))).trans_le (quarter h).2

theorem d_pos (h : u ∈ family.domain) : 0 < d u := by
  have hh := T_pos h
  rw [T_eq h.1] at hh
  have hp := hr h.1
  have hv : 0 ≤ r u - 1/r u := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hp)).mpr hp.le |>.trans hp.le)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left hh hv) (Real.exp_pos _).le

theorem delta_pos (h : u ∈ family.domain) : 0 < delta u :=
  pos_of_mul_pos_right (d_pos h) (Real.exp_pos _).le

def Good (u : Data) := u ∈ family.domain ∩ strict
def Valid (a : Phase) := a.2 ∈ region ∧ delta a.2 ≠ 0 ∧ ExistsAt (visit a)

theorem valid (hu : u ∈ family.domain) (hs : s ∈ Icc 0 u.1) : Valid (s,u) :=
  ⟨hu.1,(delta_pos hu).ne',(Bounds.segment hu ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩).1⟩

theorem point_le (hu : u ∈ family.domain) (hs : s ∈ Icc 0 u.1) : point (s,u) ≤ u.2.1 := by
  have hh := (Bounds.segment hu ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩).2.2
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.2.2 hh)

theorem delta_smooth (hu : u ∈ region) : ContDiffAt ℝ ω delta u :=
  ((p_s hu).mul ((returned hu).Ys.comp u (back_s hu))).add
    ((n_s hu).mul ((launched hu).Ys.comp u (out_s hu)))

theorem d_smooth (hu : u ∈ region) : ContDiffAt ℝ ω d u :=
  (positive_center hu).exp.mul (delta_smooth hu)

namespace Valid
variable (h : Valid a)
include h

theorem smooth : ContDiffAt ℝ ω visit a :=
  (((positive_center h.1).comp _ contDiffAt_snd).add contDiffAt_fst).prodMk
    (contDiffAt_const.prodMk contDiffAt_snd.snd)

theorem near : ∀ᶠ p in 𝓝 a, Valid p :=
  (continuousAt_snd.eventually (Parabolic.smooth h.1).2).and
    ((continuousAt_snd.eventually ((delta_smooth h.1).continuousAt.eventually_ne h.2.1)).and
      (h.smooth.continuousAt.eventually h.2.2.near))

theorem pos_s : ContDiffAt ℝ ω point a := contDiffAt_snd.snd.fst.add
  (contDiffAt_snd.snd.snd.mul (h.2.2.xs.comp a h.smooth))

theorem vel_s : ContDiffAt ℝ ω speed a :=
  contDiffAt_snd.snd.snd.mul (h.2.2.vs.comp a h.smooth)

theorem fall_s : ContDiffAt ℝ ω fall a := by
  rw [show fall = fun a => a.2.2.2 * acc (visit a) from funext fall_eq]
  exact contDiffAt_snd.snd.snd.mul (h.2.2.As.comp a h.smooth)

theorem left_s (y v : Fun) (hy : ContDiffAt ℝ ω y (visit a)) (hv : ContDiffAt ℝ ω v (visit a)) :
    ContDiffAt ℝ ω (fun a => (n a.2*y (visit a) + Y (back a.2)*v (visit a))/delta a.2) a := by
  have hc := ((returned h.1).Ys.comp a.2 (back_s h.1)).comp a contDiffAt_snd
  exact ((((n_s h.1).comp a contDiffAt_snd).mul (hy.comp a h.smooth)).add (hc.mul (hv.comp a h.smooth))).div
    ((delta_smooth h.1).comp a contDiffAt_snd) h.2.1

theorem right_s (y v : Fun) (hy : ContDiffAt ℝ ω y (visit a)) (hv : ContDiffAt ℝ ω v (visit a)) :
    ContDiffAt ℝ ω (fun a => (p a.2*y (visit a) - Y (out a.2)*v (visit a))/delta a.2) a := by
  have hc := ((launched h.1).Ys.comp a.2 (out_s h.1)).comp a contDiffAt_snd
  exact ((((p_s h.1).comp a contDiffAt_snd).mul (hy.comp a h.smooth)).sub (hc.mul (hv.comp a h.smooth))).div
    ((delta_smooth h.1).comp a contDiffAt_snd) h.2.1

theorem l_s : ContDiffAt ℝ ω l a := h.left_s _ _ h.2.2.Ys h.2.2.vs
theorem ld_s : ContDiffAt ℝ ω ld a := h.left_s _ _ h.2.2.Us h.2.2.As
theorem m_s : ContDiffAt ℝ ω m a := h.right_s _ _ h.2.2.Ys h.2.2.vs
theorem md_s : ContDiffAt ℝ ω md a := h.right_s _ _ h.2.2.Us h.2.2.As
theorem g_s : ContDiffAt ℝ ω g a :=
  ((((d_smooth h.1).comp _ contDiffAt_snd).mul contDiffAt_fst.exp).mul h.l_s).mul h.m_s

omit h in
theorem shift {f : Fun} {d : ℝ}
    (hd : HasDerivAt (fun t => f (t,(visit a).2)) d (visit a).1) :
    HasDerivAt (fun s => f (visit (s,a.2))) d a.1 := by
  have hs := hd.comp_of_eq a.1 ((hasDerivAt_id' a.1).const_add (center a.2)) rfl
  rw [mul_one] at hs
  exact hs

theorem px : HasDerivAt (fun t => point (t,a.2)) (speed a) a.1 :=
  ((shift h.2.2.xd).const_mul a.2.2.2).const_add a.2.2.1

theorem pv : HasDerivAt (fun t => speed (t,a.2)) (fall a) a.1 := by
  rw [fall_eq]
  exact (shift h.2.2.vd).const_mul a.2.2.2

theorem lx : HasDerivAt (fun t => l (t,a.2)) (ld a) a.1 :=
  (((shift h.2.2.Yd).const_mul (n a.2)).add ((shift h.2.2.vd).const_mul (Y (back a.2)))).div_const (delta a.2)

theorem mx : HasDerivAt (fun t => m (t,a.2)) (md a) a.1 :=
  (((shift h.2.2.Yd).const_mul (p a.2)).sub ((shift h.2.2.vd).const_mul (Y (out a.2)))).div_const (delta a.2)

theorem lv : HasDerivAt (fun t => ld (t,a.2)) (-ld a - point a*l a) a.1 := by
  have he := (((shift h.2.2.Ud).const_mul (n a.2)).add ((shift h.2.2.Ad).const_mul (Y (back a.2)))).div_const
    (delta a.2)
  rw [h.2.2.B_eq] at he
  convert! he using 1
  unfold ld l point visit
  ring

theorem mv : HasDerivAt (fun t => md (t,a.2)) (-md a - point a*m a) a.1 := by
  have he := (((shift h.2.2.Ud).const_mul (p a.2)).sub ((shift h.2.2.Ad).const_mul (Y (out a.2)))).div_const
    (delta a.2)
  rw [h.2.2.B_eq] at he
  convert! he using 1
  unfold md m point visit
  ring

theorem decomp : speed a = P a.2*l a - N a.2*m a := by
  have hn := h.2.1
  unfold speed P N l m
  field_simp
  unfold delta
  ring

theorem accel : fall a = P a.2*ld a - N a.2*md a := by
  have hn := h.2.1
  rw [fall_eq]
  unfold P N ld md
  field_simp
  unfold delta
  ring

theorem identity : d a.2 * Real.exp a.1 * (md a*l a-ld a*m a) = 1 := by
  have hn := h.2.1
  have hw : (md a*l a-ld a*m a) = det (visit a)/delta a.2 := by
    unfold l ld m md det
    field_simp
    unfold delta
    ring
  have he := h.2.2.det_eq
  rw [show force (visit a).2.2 (visit a).2.1 = 1 by simp [force,visit]] at he
  rw [hw,he,d,one_mul,Real.exp_neg,show (visit a).1 = center a.2+a.1 from rfl,Real.exp_add]
  field_simp

end Valid

namespace Good
set_option linter.unusedSectionVars false
variable (h : Good u)
include h

theorem Tpos : 0 < u.1 := (cuts h.1.1).time
theorem beyond : ∀ᶠ w in 𝓝 u, Good w := family.interior.mem_nhds h
theorem yes (hs : s ∈ Icc 0 u.1) : Valid (s,u) := valid h.1 hs
theorem first : Valid (0,u) := h.yes ⟨le_rfl,h.Tpos.le⟩
theorem last : Valid (u.1,u) := h.yes ⟨h.Tpos.le,le_rfl⟩
theorem mid : -center u ∈ Ioo 0 u.1 := ⟨neg_pos.mpr (cuts h.1.1).before,by linarith only [(cuts h.1.1).after]⟩
theorem qpos (hs : s ∈ Icc 0 u.1) : 0 < 1/4-point (s,u) := sub_pos.mpr ((point_le h.1 hs).trans_lt h.2.1)

theorem Ppos : 0 < P u := mul_pos h.2.2 (positive_p h.1.1)
theorem Npos : 0 < N u := mul_pos h.2.2 (positive_n h.1.1)
theorem dpos : 0 < d u := d_pos h.1
theorem rpos : 0 < r u := zero_lt_one.trans (hr h.1.1)
theorem divide : P u = r u * N u := by
  unfold P N r
  have hn := (positive_n h.1.1).ne'
  field_simp

theorem left0 : l (0,u)=1 := by
  rw [l,start_visit,start_vel,div_eq_one_iff_eq (delta_pos h.1).ne',delta]
  ring
theorem right0 : m (0,u)=0 := by
  rw [m,start_visit,start_vel,mul_comm (p u),sub_self,zero_div]
theorem left1 : l (u.1,u)=0 := by
  rw [l,end_visit,end_vel,mul_neg,mul_comm (n u),add_neg_cancel,zero_div]
theorem right1 : m (u.1,u)=1 := by
  rw [m,end_visit,end_vel,div_eq_one_iff_eq (delta_pos h.1).ne',delta]
  ring

theorem dm : md (0,u) = 1/d u := by
  have he := h.first.identity
  rw [Real.exp_zero,h.left0,h.right0,mul_one,mul_one,mul_zero,sub_zero,mul_comm] at he
  exact (eq_div_iff h.dpos.ne').mpr he
theorem dl : ld (u.1,u) = -Real.exp (-u.1)/d u := by
  have he := h.last.identity
  rw [h.left1,h.right1,mul_one,mul_zero,zero_sub] at he
  have hd := h.dpos.ne'
  rw [Real.exp_neg]
  field_simp
  linarith only [he]

theorem pos0 : point (0,u) = input u := by rw [point,start_visit]; rfl
theorem pos1 : point (u.1,u) = input u := by rw [point,end_visit,end_height h.1.1]; rfl
theorem peak : point (-center u,u) = u.2.1 := by simp [point,slope]
theorem stop : speed (-center u,u) = 0 := by simp [speed]
theorem p0 : speed (0,u) = P u := by rw [speed,start_visit]; rfl
theorem n1 : speed (u.1,u) = -N u := by rw [speed,end_visit,end_vel,mul_neg]; rfl

end Good
end Dirichlet

end
end FourCycles.Quarter.Parabolic
