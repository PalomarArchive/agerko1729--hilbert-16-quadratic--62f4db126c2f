module

public import FourCycles.ResponseTerminal
public import FourCycles.AfterCrossing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Dilation at a regular section (Lemma 3.13(a))

Recover the two one-way clocks from partial duration and speed ratio.
This constructs an ordinary flight between an arbitrary regular
section and its turn, in height and speed units scaled by the same
positive factor.
-/

namespace FourCycles.Response.Order
open Set Filter
open scoped Topology
noncomputable section

/-- The two speeds and height at partial duration `t`. -/
structure Wave (r : ℝ) extends Curve r where
  U : ℝ → ℝ
  p : ℝ → ℝ
  n : ℝ → ℝ
  W : ℝ → ℝ
  S : ℝ → ℝ
  Uc : ContinuousOn U (Icc 0 r)
  pc : ContinuousOn p (Icc 0 r)
  nc : ContinuousOn n (Icc 0 r)
  zc : ContinuousOn z (Icc 0 r)
  zero : U r = 0
  p0 : p 0 = 0
  n0 : n 0 = 0
  speeds : ∀ t ∈ Ioc 0 r, 0 < n t ∧ n t < p t
  ratio : ∀ t ∈ Ioc 0 r, z t = (p t-n t)/(p t+n t)
  companion : ∀ t ∈ Ioo 0 r, σ t = W (U t)*(p t+n t)/(4*(p t*n t))
  value : ∀ t ∈ Ioo 0 r, input t = S (U t)
  slope : ∀ x ∈ Ioc 0 (U 0), HasDerivAt W (S x) x
  Ud : ∀ t ∈ Ioo 0 r, HasDerivAt U (-p t*n t/(p t+n t)) t
  pd : ∀ t ∈ Ioo 0 r, HasDerivAt p ((W (U t)+p t)*n t/(p t+n t)) t
  nd : ∀ t ∈ Ioo 0 r, HasDerivAt n ((W (U t)-n t)*p t/(p t+n t)) t

namespace Wave
variable {r t x : ℝ} (v : Wave r)

theorem ppos (ht : t ∈ Ioc 0 r) : 0 < v.p t :=
  (v.speeds t ht).1.trans (v.speeds t ht).2

theorem falling : StrictAntiOn v.U (Icc 0 r) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) v.Uc
  rw [interior_Icc]
  intro t ht
  rw [(v.Ud t ht).deriv]
  have hp := v.ppos (Ioo_subset_Ioc_self ht)
  have hn := (v.speeds t (Ioo_subset_Ioc_self ht)).1
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hn) (add_pos hp hn)

theorem Umem (ht : t ∈ Ioo 0 r) : v.U t ∈ Ioo 0 (v.U 0) := by
  have hb := (ht.1.trans ht.2).le
  exact ⟨v.zero ▸ v.falling (Ioo_subset_Icc_self ht) ⟨hb,le_rfl⟩ ht.2,
    v.falling ⟨le_rfl,hb⟩ (Ioo_subset_Icc_self ht) ht.1⟩

def time := Function.invFunOn v.U (Icc 0 r)

theorem tU (ht : t ∈ Icc 0 r) : v.time (v.U t) = t := v.falling.injOn.leftInvOn_invFunOn ht

variable (hr : 0 < r)
include hr

theorem onto : SurjOn v.U (Icc 0 r) (Icc 0 (v.U 0)) := by
  simpa only [v.zero] using! intermediate_value_Icc' hr.le v.Uc

theorem Ut (hx : x ∈ Icc 0 (v.U 0)) : v.U (v.time x) = x :=
  (v.onto hr).rightInvOn_invFunOn hx

theorem tmem (hx : x ∈ Icc 0 (v.U 0)) : v.time x ∈ Icc 0 r :=
  (v.onto hr).mapsTo_invFunOn hx

theorem tinner (hx : x ∈ Ioo 0 (v.U 0)) : v.time x ∈ Ioo 0 r := by
  have ht := v.tmem hr (Ioo_subset_Icc_self hx)
  have he := v.Ut hr (Ioo_subset_Icc_self hx)
  constructor
  · exact ht.1.lt_of_ne (fun h => hx.2.ne (he.symm.trans (congrArg v.U h.symm)))
  · exact ht.2.lt_of_ne (fun h => hx.1.ne' (he.symm.trans ((congrArg v.U h).trans v.zero)))

theorem tc : ContinuousOn v.time (Icc 0 (v.U 0)) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨v.U '' (Icc 0 r ∩ u),
    ((isCompact_Icc.inter_right hu).image_of_continuousOn (v.Uc.mono inter_subset_left)).isClosed,?_⟩
  ext x
  constructor
  · exact fun h => ⟨⟨v.time x,⟨v.tmem hr h.2,h.1⟩,v.Ut hr h.2⟩,h.2⟩
  · rintro ⟨⟨w,hw,rfl⟩,hx⟩
    exact ⟨show v.time (v.U w) ∈ u by rw [v.tU hw.1]; exact hw.2,hx⟩

theorem td (hx : x ∈ Ioo 0 (v.U 0)) :
    HasDerivAt v.time (-v.p (v.time x)*v.n (v.time x)/(v.p (v.time x)+v.n (v.time x)))⁻¹ x := by
  have ht := v.tinner hr hx
  have hp := v.ppos (Ioo_subset_Ioc_self ht)
  have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
  have hm := Icc_mem_nhds hx.1 hx.2
  exact HasDerivAt.of_local_left_inverse ((v.tc hr).continuousAt hm) (v.Ud _ ht)
    (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp.ne') hn.ne') (add_pos hp hn).ne')
    (Filter.mem_of_superset hm fun _ h => v.Ut hr h)

omit hr
def split (t : ℝ) := ∫ u in (0:ℝ)..t, v.z u

theorem split_c (hr : 0 < r) : ContinuousOn v.split (Icc 0 r) := by
  have hc := v.zc
  rw [←uIcc_of_le hr.le] at hc ⊢
  exact intervalIntegral.continuousOn_primitive_interval (hc.integrableOn_compact isCompact_uIcc)

theorem split_d (ht : t ∈ Ioo 0 r) : HasDerivAt v.split (v.z t) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact v.zc.mono (Icc_subset_Icc_right ht.2.le)
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (v.zc.mono Ioo_subset_Icc_self) t ht
  · exact v.zc.continuousAt (Icc_mem_nhds ht.1 ht.2)

structure Cut where
  b : ℝ
  mem : b ∈ Ioo 0 r
  ν : ℝ
  pos : 0 < ν

end Wave
namespace Wave
namespace Cut
variable {r : ℝ} {v : Wave r} (c : Cut (r := r))

def x (v : Wave r) (u : ℝ) := v.U c.b + u/c.ν
def t (v : Wave r) := v.time ∘ c.x v
def h (v : Wave r) := c.ν*(v.U 0-v.U c.b)
def force (v : Wave r) (u : ℝ) := c.ν*v.W (c.x v u)
def clock (v : Wave r) (ε u : ℝ) := (c.b-c.t v u+ε*(v.split c.b-v.split (c.t v u)))/2

include c in
theorem rpos : 0 < r := c.mem.1.trans c.mem.2
theorem hpos (v : Wave r) : 0 < c.h v := mul_pos c.pos (sub_pos.mpr (v.Umem c.mem).2)
theorem mono (v : Wave r) : StrictMono (c.x v) := fun _ _ h =>
  add_lt_add_right (div_lt_div_of_pos_right h c.pos) _
@[simp] theorem start (v : Wave r) : c.x v 0 = v.U c.b := by simp [x]
@[simp] theorem stop (v : Wave r) : c.x v (c.h v) = v.U 0 := by
  rw [x,h,mul_div_cancel_left₀ _ c.pos.ne']; ring
@[simp] theorem at_start (v : Wave r) : c.t v 0 = c.b := by
  simp [t,v.tU (Ioo_subset_Icc_self c.mem)]
@[simp] theorem at_stop (v : Wave r) : c.t v (c.h v) = 0 := by
  simp [t,v.tU (show (0:ℝ) ∈ Icc 0 r from ⟨le_rfl,c.rpos.le⟩)]

variable {u : ℝ}

theorem inside (hu : u ∈ Icc 0 (c.h v)) : c.x v u ∈ Ioc 0 (v.U 0) := by
  have h := (c.mono v).monotone
  exact ⟨(v.Umem c.mem).1.trans_le ((c.start v).symm.trans_le (h hu.1)),(h hu.2).trans_eq (c.stop v)⟩

theorem inner (hu : u ∈ Ioo 0 (c.h v)) : c.x v u ∈ Ioo 0 (v.U 0) :=
  ⟨(c.inside (Ioo_subset_Icc_self hu)).1,((c.mono v) hu.2).trans_eq (c.stop v)⟩

theorem tmem (hu : u ∈ Icc 0 (c.h v)) : c.t v u ∈ Icc 0 r :=
  v.tmem c.rpos (Ioc_subset_Icc_self (c.inside hu))

theorem tinner (hu : u ∈ Ioo 0 (c.h v)) : c.t v u ∈ Ioo 0 r := v.tinner c.rpos (c.inner hu)

theorem xd (v : Wave r) (u : ℝ) : HasDerivAt (c.x v) (1/c.ν) u :=
  ((hasDerivAt_id u).div_const _).const_add _

theorem fd (hu : u ∈ Icc 0 (c.h v)) : HasDerivAt (c.force v) (v.S (c.x v u)) u := by
  convert! ((v.slope _ (c.inside hu)).comp u (c.xd v u)).const_mul c.ν using 1
  field_simp [c.pos.ne']

theorem tc (v : Wave r) : ContinuousOn (c.t v) (Icc 0 (c.h v)) :=
  (v.tc c.rpos).comp (fun u _ => (c.xd v u).continuousAt.continuousWithinAt)
    (fun _ h => Ioc_subset_Icc_self (c.inside h))

theorem td (hu : u ∈ Ioo 0 (c.h v)) :
    HasDerivAt (c.t v) (-(v.p (c.t v u)+v.n (c.t v u))/(c.ν*v.p (c.t v u)*v.n (c.t v u))) u := by
  convert! (v.td c.rpos (c.inner hu)).comp u (c.xd v u) using 1
  simp only [t,Function.comp_apply,inv_div]
  ring

def leg (v : Wave r) (ε : ℝ) (q : ℝ → ℝ)
    (hq : ContinuousOn q (Icc 0 r))
    (hpos : ∀ t ∈ Ioo 0 r, 0 < q t)
    (hz : ∀ t ∈ Ioo 0 r, (1+ε*v.z t)*q t*(v.p t+v.n t) = 2*v.p t*v.n t)
    (hd : ∀ t ∈ Ioo 0 r, HasDerivAt q ((v.W (v.U t)-ε*q t)*v.p t*v.n t/
      (q t*(v.p t+v.n t))) t) : Excursion.Leg 0 (c.h v) ε (c.force v) where
  speed u := c.ν*q (c.t v u)
  clock := c.clock v ε
  cont := continuousOn_const.mul (hq.comp (c.tc v) (fun _ h => c.tmem h))
  ctime := ((continuousOn_const.sub (c.tc v)).add (continuousOn_const.mul
    (continuousOn_const.sub ((v.split_c c.rpos).comp (c.tc v) (fun _ h => c.tmem h))))).div_const 2
  pos _ h := mul_pos c.pos (hpos _ (c.tinner h))
  energy u hu := by
    have ht := c.tinner hu
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    have h := hpos _ ht
    have hv := c.pos
    have he : v.U (c.t v u) = c.x v u := v.Ut c.rpos (Ioo_subset_Icc_self (c.inner hu))
    convert! ((((hd _ ht).comp u (c.td hu)).const_mul c.ν).pow 2).div_const 2 using 1
    simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,force,he]
    field_simp
    ring
  time u hu := by
    have ht := c.tinner hu
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    have h := hpos _ ht
    have hv := c.pos
    have he := hz _ ht
    convert! (((c.td hu).const_sub c.b).add
      ((((v.split_d ht).comp u (c.td hu)).const_sub (v.split c.b)).const_mul ε)).div_const 2 using 1
    field_simp
    linarith only [he]

def flight (v : Wave r) : Excursion.Flight (c.force v) where
  h := c.h v
  h_pos := c.hpos v
  p := c.leg v (-1) v.p v.pc (fun _ h => v.ppos (Ioo_subset_Ioc_self h)) (by
    intro t ht
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    rw [v.ratio _ (Ioo_subset_Ioc_self ht)]
    field_simp
    ring) (by
    intro t ht
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    convert! v.pd _ ht using 1
    field_simp
    ring)
  n := c.leg v 1 v.n v.nc (fun _ h => (v.speeds _ (Ioo_subset_Ioc_self h)).1) (by
    intro t ht
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    rw [v.ratio _ (Ioo_subset_Ioc_self ht)]
    field_simp
    ring) (by
    intro t ht
    have hp := v.ppos (Ioo_subset_Ioc_self ht)
    have hn := (v.speeds _ (Ioo_subset_Ioc_self ht)).1
    convert! v.nd _ ht using 1
    field_simp)
  p_zero := by simp [leg,clock]
  n_zero := by simp [leg,clock]
  p_rest := by simp [leg,v.p0]
  n_rest := by simp [leg,v.n0]
  p_pos := by
    simp only [leg,at_start]
    exact mul_pos c.pos (v.ppos (Ioo_subset_Ioc_self c.mem))
  n_pos := by
    simp only [leg,at_start]
    exact mul_pos c.pos (v.speeds _ (Ioo_subset_Ioc_self c.mem)).1
  continuous := fun _ h => (c.fd (Ioc_subset_Icc_self h)).continuousAt.continuousWithinAt

@[simp] theorem duration (v : Wave r) : (c.flight v).duration = c.b := by
  simp only [Excursion.Flight.duration,flight,leg,clock,at_stop]; ring

@[simp] theorem p_start (v : Wave r) : (c.flight v).p.speed 0 = c.ν*v.p c.b := by
  simp only [flight,leg,at_start]

@[simp] theorem n_start (v : Wave r) : (c.flight v).n.speed 0 = c.ν*v.n c.b := by
  simp only [flight,leg,at_start]

end Cut
end Wave
end
end FourCycles.Response.Order
