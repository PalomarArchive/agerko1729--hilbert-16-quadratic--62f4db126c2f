module

public import FourCycles.KineticSwing

@[expose] public section

/-!
# Passing the turning point in the square-root coordinate

After division by the remaining distance each kinetic energy
has a positive continuous terminal value. The two quotient
functions agree at the turn.
-/

open Set Filter
open scoped Topology
namespace FourCycles.Shooting
noncomputable section

variable {a b : ℝ → ℝ} {E H x h : ℝ}

namespace Leg
variable (u : Leg a b h)

def q (x : ℝ) := if x=h then -b h else u.u x/(h-x)

theorem qpos (hb : b h < 0) (hx : x ∈ Icc 0 h) : 0 < u.q x := by
  rcases hx.2.lt_or_eq with hp | hp
  · rw [q,ite_eq_right hp.ne]
    exact div_pos (u.pos _ ⟨hx.1,hp⟩) (sub_pos.mpr hp)
  rw [q,ite_eq_left hp]; exact neg_pos.mpr hb

theorem qval (x : ℝ) : (h-x)*u.q x = u.u x := by
  rcases eq_or_ne x h with he | he
  · simp [he,u.zero]
  rw [q,ite_eq_right he,mul_div_cancel₀ _ (sub_ne_zero.mpr he.symm)]

theorem qcont (hp : 0 < h) (ha : ContinuousAt a h) (hb : ContinuousAt b h) :
    ContinuousOn u.q (Icc 0 h) := by
  intro x hx
  rcases hx.2.lt_or_eq with hl | he
  · have hd : ContinuousWithinAt (fun x => u.u x/(h-x)) (Icc 0 h) x :=
      (u.c x hx).div (continuousWithinAt_const.sub continuousWithinAt_id) (sub_pos.mpr hl).ne'
    apply hd.congr_of_eventuallyEq
    · filter_upwards [eventually_ne_nhdsWithin hl.ne] with y hy
      rw [q,ite_eq_right hy]
    rw [q,ite_eq_right hl.ne]
  subst x
  have hi : Icc 0 h ∈ 𝓝[≤] h := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds hp).filter_mono nhdsWithin_le_nhds] with y hy hpos
    exact ⟨hpos.le,hy⟩
  have ht := (u.c _ hx).mono_of_mem_nhdsWithin hi
  have hd : HasDerivWithinAt u.u (b h) (Iic h) h := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (u.rate x hx).differentiableAt.differentiableWithinAt)
      (ht.mono (fun _ h => h.2.le)) (Ioo_mem_nhdsLT hp)
    have hw : Tendsto (fun x => a x*speed (u.u x)+b x) (𝓝[<] h) (𝓝 (a h*speed (u.u h)+b h)) :=
      ((ha.continuousWithinAt.mul (speed_cont.continuousAt.comp_continuousWithinAt
        (ht.mono Iio_subset_Iic_self))).add hb.continuousWithinAt)
    rw [u.zero,speed_zero,mul_zero,zero_add] at hw
    apply hw.congr'
    filter_upwards [Ioo_mem_nhdsLT hp] with x hx
    exact (u.rate x hx).deriv.symm
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show h ∉ Iio h by simp)).mp
    (hd.mono Iio_subset_Iic_self)
  have hl : ContinuousWithinAt u.q (Iio h) h := by
    change Tendsto u.q _ (𝓝 (u.q h))
    rw [q,ite_eq_left rfl]
    apply hs.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have he : x ≠ h := ne_of_lt hx
    rw [slope_def_field,u.zero,sub_zero,q,ite_eq_right he,show h-x=-(x-h) by ring,div_neg]
  have hu := hl.insert
  exact hu.mono (fun _ hx => hx.2.eq_or_lt)

end Leg

namespace Swing
variable (v : Swing a b E H) {s : ℝ}

def L := Real.sqrt v.h
def Y (s : ℝ) := v.h-s^2
def root (s : ℝ) := if s ≤ 0 then v.u.q (v.Y s) else v.v.q (v.Y s)
def rate (s : ℝ) := speed (v.root s)
def V (s : ℝ) := -s*v.rate s

theorem length : 0 < v.L := Real.sqrt_pos.mpr v.pos
theorem sq : v.L^2 = v.h := Real.sq_sqrt v.pos.le
theorem bound (hs : s ∈ Icc (-v.L) v.L) : v.Y s ∈ Icc 0 v.h := by
  unfold Y
  exact ⟨by linarith only [v.sq,mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)],
    sub_le_self _ (sq_nonneg _)⟩

theorem inside (hs : s ∈ Ioo (-v.L) v.L) (hn : s ≠ 0) : v.Y s ∈ Ioo 0 v.h := by
  unfold Y
  exact ⟨by linarith only [v.sq,mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr hs.2)],
    sub_lt_self _ (sq_pos_of_ne_zero hn)⟩

theorem root_left (hs : s ≤ 0) : v.root s = v.u.q (v.Y s) := ite_eq_left hs

theorem root_right (hs : 0 ≤ s) : v.root s = v.v.q (v.Y s) := by
  rcases hs.eq_or_lt with rfl | ht
  · simp [root,Leg.q,Y]
  exact ite_eq_right ht.not_ge

theorem rp (hs : s ∈ Icc (-v.L) v.L) : 0 < v.root s := by
  rcases le_total s 0 with ht | ht
  · rw [v.root_left ht]; exact v.u.qpos v.turn (v.bound hs)
  rw [v.root_right ht]; exact v.v.qpos v.turn (v.bound hs)

theorem rate_pos (hs : s ∈ Icc (-v.L) v.L) : 0 < v.rate s := speed_pos (v.rp hs)

theorem yd (s : ℝ) : HasDerivAt v.Y (-2*s) s :=
  (((hasDerivAt_id' s).pow 2).const_sub v.h).congr_deriv (by ring)

theorem yc : Continuous v.Y := continuous_iff_continuousAt.mpr (fun t => (v.yd t).continuousAt)

theorem rc : ContinuousOn v.rate (Icc (-v.L) v.L) := by
  have h := right_mem_Icc.mpr v.pos.le
  have hu := v.u.qcont v.pos (v.ca _ h).neg (v.cb _ h)
  have hw := v.v.qcont v.pos (v.ca _ h) (v.cb _ h)
  have hy : MapsTo v.Y (Icc (-v.L) v.L) (Icc 0 v.h) := fun _ hx => v.bound hx
  apply speed_cont.comp_continuousOn
  rw [←Icc_union_Icc_eq_Icc (neg_nonpos.mpr v.length.le) v.length.le]
  exact (((hu.comp v.yc.continuousOn hy).mono (Icc_subset_Icc_right v.length.le)).congr
    (fun _ hs => v.root_left hs.2)).union_of_isClosed
    (((hw.comp v.yc.continuousOn hy).mono (Icc_subset_Icc_left (neg_nonpos.mpr v.length.le))).congr
      (fun _ hs => v.root_right hs.1)) isClosed_Icc isClosed_Icc

theorem vc : ContinuousOn v.V (Icc (-v.L) v.L) := continuousOn_id.neg.mul v.rc

theorem v_left (hs : s ∈ Icc (-v.L) v.L) (hl : s ≤ 0) : v.V s = speed (v.u.u (v.Y s)) := by
  have h := v.u.qval (v.Y s)
  have hv : v.rate s^2 = 2*v.u.q (v.Y s) := (speed_sq (v.rp hs).le).trans (by rw [v.root_left hl])
  apply (sq_eq_sq₀ (mul_nonneg (neg_nonneg.mpr hl) (v.rate_pos hs).le) (Real.sqrt_nonneg _)).mp
  change (-s*v.rate s)^2 = speed (v.u.u (v.Y s))^2
  rw [mul_pow,hv,speed_sq (v.u.nonneg (v.bound hs))]
  rw [show v.h-v.Y s = s^2 by unfold Y; ring] at h
  linarith only [h]

theorem v_right (hs : s ∈ Icc (-v.L) v.L) (hl : 0 ≤ s) : v.V s = -speed (v.v.u (v.Y s)) := by
  have h := v.v.qval (v.Y s)
  have hv : v.rate s^2 = 2*v.v.q (v.Y s) := (speed_sq (v.rp hs).le).trans (by rw [v.root_right hl])
  rw [V,neg_mul,neg_inj]
  apply (sq_eq_sq₀ (mul_nonneg hl (v.rate_pos hs).le) (Real.sqrt_nonneg _)).mp
  change (s*v.rate s)^2 = speed (v.v.u (v.Y s))^2
  rw [mul_pow,hv,speed_sq (v.v.nonneg (v.bound hs))]
  rw [show v.h-v.Y s = s^2 by unfold Y; ring] at h
  linarith only [h]

theorem vd (hs : s ∈ Ioo (-v.L) v.L) :
    HasDerivAt v.V ((b (v.Y s)-a (v.Y s)*v.V s)*2 / v.rate s) s := by
  have hp := v.rate_pos (Ioo_subset_Icc_self hs)
  rcases lt_trichotomy s 0 with hl | he | hl
  · have hx := v.inside hs hl.ne
    have hd := (v.u.velocity hx).comp s (v.yd s)
    have hu : v.V =ᶠ[𝓝 s] (speed ∘ v.u.u) ∘ v.Y := by
      filter_upwards [isOpen_Ioo.mem_nhds hs,eventually_lt_nhds hl] with x hx hl
      exact v.v_left (Ioo_subset_Icc_self hx) hl.le
    refine (hd.congr_of_eventuallyEq hu).congr_deriv ?_
    rw [←v.v_left (Ioo_subset_Icc_self hs) hl.le,Pi.neg_apply]
    unfold V
    field_simp [hl.ne]
    ring
  · subst s
    have hv : HasDerivAt v.V (-v.rate 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hc := v.rc.continuousAt (Icc_mem_nhds hs.1 hs.2)
      apply (hc.neg.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : x ≠ 0 := hx
      rw [slope_def_field]
      dsimp [V]
      field_simp; ring
    refine hv.congr_deriv ?_
    have he : v.rate 0^2 = 2*(-b v.h) := (speed_sq (v.rp (Ioo_subset_Icc_self hs)).le).trans (by
      simp [root,Y,Leg.q])
    simp only [Y,V,zero_pow (by decide : 2 ≠ 0),sub_zero,neg_zero,zero_mul,mul_zero]
    apply (eq_div_iff hp.ne').mpr
    linarith only [he]
  · have hx := v.inside hs hl.ne'
    have hd := ((v.v.velocity hx).comp s (v.yd s)).neg
    have hu : v.V =ᶠ[𝓝 s] -((speed ∘ v.v.u) ∘ v.Y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs,eventually_gt_nhds hl] with x hx hl
      exact v.v_right (Ioo_subset_Icc_self hx) hl.le
    refine (hd.congr_of_eventuallyEq hu).congr_deriv ?_
    rw [show speed (v.v.u (v.Y s)) = -v.V s from (neg_eq_iff_eq_neg.mpr
      (v.v_right (Ioo_subset_Icc_self hs) hl.le)).symm]
    unfold V
    field_simp; ring

def clockRate (s : ℝ) := 2/v.rate (projIcc (-v.L) v.L (neg_le_self v.length.le) s)
def clock (s : ℝ) := ∫ t in -v.L..s, v.clockRate t

theorem clockRate_pos (s : ℝ) : 0 < v.clockRate s := div_pos zero_lt_two
  (v.rate_pos (projIcc (-v.L) v.L (neg_le_self v.length.le) s).property)

theorem clockRate_c : Continuous v.clockRate := by
  have h : Continuous (fun s => v.rate (projIcc (-v.L) v.L (neg_le_self v.length.le) s)) :=
    v.rc.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun s => (projIcc _ _ _ s).property)
  exact continuous_const.div h (fun s => (v.rate_pos (projIcc _ _ _ s).property).ne')

theorem clock_d (s : ℝ) : HasDerivAt v.clock (v.clockRate s) s :=
  (v.clockRate_c.integral_hasStrictDerivAt _ _).hasDerivAt

theorem clock_c : Continuous v.clock := continuous_iff_continuousAt.mpr (fun s => (v.clock_d s).continuousAt)
theorem clock_inc : StrictMono v.clock :=
  strictMono_of_deriv_pos (fun s => (v.clock_d s).deriv.symm ▸ v.clockRate_pos s)

theorem clock₀ : v.clock (-v.L) = 0 := intervalIntegral.integral_same

def T := v.clock v.L
def peak := v.clock 0

theorem center : v.peak ∈ Ioo 0 v.T :=
  ⟨v.clock₀.symm.trans_lt (v.clock_inc (neg_neg_of_pos v.length)),v.clock_inc v.length⟩

def inv : DoubleParams.Pullback v.clock (-v.L) v.L 0 v.T :=
  Classical.choice (DoubleParams.Pullback.of_mono (neg_le_self v.length.le) v.clock_c.continuousOn
    (v.clock_inc.strictMonoOn _) v.clock₀ rfl)

def z (t : ℝ) : Plane := (v.Y (v.inv.x t),v.V (v.inv.x t))

theorem zc : ContinuousOn v.z (Icc 0 v.T) :=
  (v.yc.comp_continuousOn v.inv.cont).prodMk (v.vc.comp v.inv.cont v.inv.closed)

theorem z₀ : v.z 0 = (0,speed E) := by
  have he : v.inv.x 0 = -v.L :=
    (congrArg v.inv.x v.clock₀.symm).trans (v.inv.left _ (left_mem_Icc.mpr (neg_le_self v.length.le)))
  rw [z,he,v.v_left (left_mem_Icc.mpr (neg_le_self v.length.le)) (neg_nonpos.mpr v.length.le)]
  simp [Y,v.sq,v.first]

theorem z₁ : v.z v.T = (0,-speed H) := by
  have he : v.inv.x v.T = v.L := v.inv.left _ (right_mem_Icc.mpr (neg_le_self v.length.le))
  rw [z,he,v.v_right (right_mem_Icc.mpr (neg_le_self v.length.le)) v.length.le]
  simp [Y,v.sq,v.last]

theorem z₂ : v.z v.peak = (v.h,0) := by
  have he : v.inv.x v.peak = 0 := v.inv.left _ ⟨neg_nonpos.mpr v.length.le,v.length.le⟩
  simp [z,he,Y,V]

theorem zd {t : ℝ} (ht : t ∈ Ioo 0 v.T) :
    HasDerivAt v.z ((v.z t).2,b (v.z t).1-a (v.z t).1*(v.z t).2) t := by
  let s := v.inv.x t
  have hs := v.inv.interior ht
  have hp := v.rate_pos (Ioo_subset_Icc_self hs)
  have hd := v.inv.deriv ht (v.clock_d _) (v.clockRate_pos _).ne'
  rw [clockRate,projIcc_of_mem _ (Ioo_subset_Icc_self hs)] at hd
  have hy := (v.yd s).comp t hd
  have hv := (v.vd hs).comp t hd
  apply (hy.prodMk hv).congr_deriv
  apply Prod.ext
  · dsimp [z,V,s]
    field_simp
  dsimp [z,s]
  field_simp

theorem upward {t : ℝ} (ht : t ∈ Ico 0 v.peak) : 0 < (v.z t).2 := by
  have hh : t ∈ Icc 0 v.T := ⟨ht.1,(ht.2.trans v.center.2).le⟩
  have hu := v.inv.right _ hh
  exact mul_pos (neg_pos.mpr (v.clock_inc.lt_iff_lt.mp (hu.trans_lt ht.2))) (v.rate_pos (v.inv.closed hh))

theorem downward {t : ℝ} (ht : t ∈ Ioc v.peak v.T) : (v.z t).2 < 0 := by
  have hh : t ∈ Icc 0 v.T := ⟨(v.center.1.trans ht.1).le,ht.2⟩
  have hu := v.inv.right _ hh
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (v.clock_inc.lt_iff_lt.mp (ht.1.trans_eq hu.symm)))
    (v.rate_pos (v.inv.closed hh))

end Swing
end
end FourCycles.Shooting
