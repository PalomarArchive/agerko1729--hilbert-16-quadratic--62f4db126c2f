module

public import FourCycles.ParabolicEnvelope
public import FourCycles.JacobiReference

@[expose] public section

/-!
# Reversed affine flights

An ordinary flight turns before its temporal midpoint.
The time reversal of a sub-quarter affine flight therefore
turns later than the quadratic flight.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {s t : ℝ}

abbrev Ref := Jacobi.Reference

def ratio (a : Ref) (t : ℝ) := a.A t/a.B t

theorem turn_early (h : u ∈ region) : -center u < u.1/2 := by
  have hc := (continuous_flight h Germ.left positive_center).add (continuousOn_id.div_const 2)
  have hh := gain (cuts h).time hc (fun s hs => by
    have hv := shorter h (Ioo_subset_Ioc_self hs)
    have hd := (center_rate (u := (s,u.2)) hv).add ((hasDerivAt_id' s).div_const 2)
    refine lt_of_lt_of_eq ?_ hd.deriv.symm
    have ha := (div_lt_iff₀ (total hv)).mpr (show n (s,u.2)<1/2*V (s,u.2) by
      rw [V]; linarith only [loss hv])
    rw [neg_div]
    linarith only [ha])
  simp only [Pi.add_apply,id_eq,center0,zero_div,zero_add,Prod.mk.eta] at hh
  linarith only [hh]

theorem forward_speed (h : u ∈ region) (hs : s ∈ Ico 0 (-center u)) :
    0 < v (visit (s,u)) := by
  have hh : center u+s < 0 := by linarith only [hs.2]
  have ha := (cuts h).left (center u+s)
    (mem_uIcc.mpr (.inr ⟨le_add_of_nonneg_right hs.1,hh.le⟩))
  exact ha.positive hh

theorem backward_speed (h : u ∈ region) (hs : s ∈ Ioc (-center u) u.1) :
    v (visit (s,u)) < 0 := by
  have hh : 0 < center u+s := by linarith only [hs.1]
  have ha := (cuts h).right (center u+s)
    (Icc_subset_uIcc ⟨hh.le,add_le_add_right hs.2 _⟩)
  exact ha.negative hh

def straight (a : Ref) (t : ℝ) : Data := (t,a.l,0)

theorem straight_domain (a : Ref) (h : 0<t) : straight a t ∈ family.domain := by
  have hl : a.l ≤ 1/4 := sub_le_self _ (sq_nonneg _)
  exact ⟨affine _ _ h hl rfl,hl,le_rfl⟩

/-- A positive excursion with a single simple turn. Its damped
velocity satisfies the homogeneous Jacobi equation. -/
structure Exc (t D B : ℝ) where
  a : ℝ → ℝ
  v : ℝ → ℝ
  c : ℝ → ℝ
  h : ℝ
  inside : h ∈ Ioo 0 t
  end0 : a 0 = 0
  end1 : a t = 0
  x : ∀ s ∈ Icc 0 t, HasDerivAt a (v s) s
  z : ∀ s ∈ Icc 0 t, HasDerivAt v (c s) s
  law : ∀ s ∈ Icc 0 t, ∃ q ∈ Icc 0 (B^2), HasDerivAt c ((q-D^2)*v s-2*D*c s) s
  turn : v h = 0
  rise : ∀ s ∈ Ico 0 h, 0 < v s
  drop : ∀ s ∈ Ioc h t, v s < 0
  Bpos : 0 ≤ B

def Good.flight (h : Good u) {B : ℝ} (hb : 0≤B) (hq : deficit u ≤ B^2) :
    Exc u.1 (1/2) B where
  a := eval y u
  v := eval speed u
  c := eval fall u
  h := -center u
  inside := h.mid
  end0 := h.y_zero.1
  end1 := h.y_zero.2
  x := h.height_law.x
  z := fun s hs => (h.yes hs).pv
  law := by
    intro s hs
    have hv := h.yes hs
    refine ⟨1/4-point (s,u),⟨(h.qpos hs).le,(h.qle hs).trans hq⟩,?_⟩
    convert! ((hv.pv.neg.sub_const (b u)).sub ((hv.px.pow 2).div_const 2)) using 1
    simp only [eval]
    ring
  turn := h.stop
  rise := fun s hs => mul_pos h.2.2 (forward_speed h.1.1 hs)
  drop := fun s hs => mul_neg_of_pos_of_neg h.2.2 (backward_speed h.1.1 hs)
  Bpos := hb

def retY (u : Data) (s : ℝ) := x (visit (u.1-s,u))-height u
def retV (u : Data) (s : ℝ) := -v (visit (u.1-s,u))
def retA (u : Data) (s : ℝ) := acc (visit (u.1-s,u))

theorem ret_id (h : u.2.2=0) (s : ℝ) :
    retA u s = retV u s - force u.2 (height u) - u.2.1*retY u s := by
  unfold retY retV retA acc force visit
  simp only [h,zero_mul,zero_div,add_zero]
  ring

theorem rev_mem (hs : s ∈ Icc 0 t) : t-s ∈ Icc 0 t :=
  ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩

theorem ret_rates (h : u ∈ family.domain) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (retY u) (retV u s) s ∧ HasDerivAt (retV u) (retA u s) s := by
  have he := (valid h (rev_mem hs)).2.2
  have hr := (hasDerivAt_id' s).const_sub u.1
  have ha := ((Valid.shift (a := (u.1-s,u)) he.xd).comp s hr).sub_const (height u)
  have hv := ((Valid.shift (a := (u.1-s,u)) he.vd).comp s hr).neg
  simp only [mul_neg_one,neg_neg] at ha hv
  exact ⟨ha,hv⟩

theorem ret_ends (u : Data) : retV u 0=n u ∧ retV u u.1= -p u := by
  simp only [retV,sub_zero,sub_self,end_visit,start_visit,end_vel,start_vel,neg_neg,and_self]

theorem affine_order (a : Ref) (h : u ∈ family.domain) (he : u.2.2=0) :
    (u.2.1 ≤ a.l → r u ≤ ratio a u.1) ∧ (a.l ≤ u.2.1 → ratio a u.1 ≤ r u) := by
  have ht := (cuts h.1).time
  have hv : (u.1+1,u.2) ∈ region := affine _ _ (by linarith only [ht]) h.2.1 he
  let c := (profile hv).toVarying.toCurve
  let d := a.response (u.1+1)
  have hq (s : ℝ) : c.input s = u.2.1 := by
    change input (s,u.2)=_
    simp [input,slope,he]
  have hb : u.1 ∈ Ioo 0 (u.1+1) := ⟨ht,by linarith⟩
  have hc : c.z u.1=(p u-n u)/(p u+n u) := rfl
  have hd : d.z u.1=(a.A u.1-a.B u.1)/(a.A u.1+a.B u.1) := rfl
  have hp := positive_n h.1
  have hf := a.bpos ht
  have hg := add_pos (a.apos ht) hf
  have hh := add_pos (positive_p h.1) hp
  constructor
  · intro ha
    have hi := (c.forward d le_rfl hb (by simp) (fun t _ => (hq t).trans_le ha)).1
    rw [hc,hd,div_le_div_iff₀ hh hg] at hi
    rw [r,ratio,div_le_div_iff₀ hp hf]
    nlinarith only [hi]
  · intro ha
    have hi := (d.forward c le_rfl hb (by simp) (fun t _ => ha.trans_eq (hq t).symm)).1
    rw [hc,hd,div_le_div_iff₀ hg hh] at hi
    rw [r,ratio,div_le_div_iff₀ hf hp]
    nlinarith only [hi]

theorem straight_ratio (a : Ref) (ht : 0<t) : r (straight a t) = ratio a t := by
  have hh := affine_order a (straight_domain a ht) rfl
  exact le_antisymm (hh.1 le_rfl) (hh.2 le_rfl)

def reverse (a : Ref) (ht : 0<t) : Exc t (-1/2) a.k := by
  let u := straight a t
  have h := straight_domain a ht
  have hc := cuts h.1
  refine ⟨retY u,retV u,retA u,other u,⟨hc.after,?_⟩,?_,?_,
    fun s hs => (ret_rates h hs).1,fun s hs => (ret_rates h hs).2,?_,?_,?_,?_,a.nonneg⟩
  · exact add_lt_of_neg_left _ hc.before
  · rw [retY,sub_zero,end_visit,end_height h.1,sub_self]
  · change retY u u.1=0
    rw [retY,sub_self,start_visit,←show height u=x (out u) from rfl,sub_self]
  · intro s hs
    have hd := ret_rates h hs
    refine ⟨a.k^2,⟨sq_nonneg _,le_rfl⟩,?_⟩
    rw [show retA u=(fun s => retV u s-force u.2 (height u)-u.2.1*retY u s)
      from funext (ret_id rfl)]
    convert! (hd.2.sub_const (force u.2 (height u))).sub (hd.1.const_mul u.2.1) using 1
    rw [ret_id (u := u) rfl]
    change _ = _ - (1/4-a.k^2)*_
    ring
  · rw [retV,show u.1-other u = -center u by unfold other; ring,turn_visit]
    simp
  · intro s hs
    apply neg_pos.mpr
    apply backward_speed h.1
    change -center u < u.1-s ∧ u.1-s ≤ u.1
    change 0≤s ∧ s<center u+u.1 at hs
    constructor <;> linarith only [hs.1,hs.2]
  · intro s hs
    apply neg_neg_of_pos
    apply forward_speed h.1
    change 0 ≤ u.1-s ∧ u.1-s < -center u
    change center u+u.1<s ∧ s≤u.1 at hs
    constructor <;> linarith only [hs.1,hs.2]

theorem late (a : Ref) (ht : 0<t) : t/2 < (reverse a ht).h := by
  have hh := turn_early (straight_domain a ht).1
  change -center (straight a t) < t/2 at hh
  change t/2 < center (straight a t)+t
  linarith only [hh]

end
end FourCycles.Quarter.Parabolic.Dirichlet
