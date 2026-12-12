module

public import FourCycles.SwingRoot

@[expose] public section

/-!
# Smooth motion and kinetic graphs of a single swing
-/

namespace FourCycles.Shooting
open Set Filter DoubleParams
open scoped Topology ContDiff
noncomputable section
variable {a b : ℝ → ℝ} {E H T : ℝ}

/-- Linear extensions at the endpoints give classical derivatives
from a continuous velocity on the closed interval. -/
theorem extend_motion {z w : ℝ → Plane} (hT : 0 < T) (hc : ContinuousOn z (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (hz : ∀ t ∈ Ioo 0 T, HasDerivAt z (w t) t) :
    ∃ Z : ℝ → Plane, EqOn Z z (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt Z (w t) t := by
  let Z := fun t => if t < 0 then z 0+t • w 0 else if t ≤ T then z t else z T+(t-T) • w T
  have he : EqOn Z z (Icc 0 T) := fun _ hx => by simp [Z,hx.1.not_gt,hx.2]
  refine ⟨Z,he,?_⟩
  intro t ht
  have hd (x : ℝ) (hx : x ∈ Ioo 0 T) : HasDerivAt Z (w x) x := by
    apply (hz _ hx).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact he hy
  rcases ht.1.eq_or_lt with rfl | h₁
  · have hleft : HasDerivWithinAt Z (w 0) (Iic 0) 0 := by
      have h := (((hasDerivAt_id' (0:ℝ)).smul_const (w 0)).const_add (z 0))
      rw [one_smul] at h
      apply h.hasDerivWithinAt.congr_of_mem _ (show (0:ℝ) ∈ Iic 0 by simp)
      intro x hx
      rcases lt_or_eq_of_le (show x ≤ 0 from hx) with h | rfl
      · simp [Z,h]
      simp [Z,hT.le]
    have hright : HasDerivWithinAt Z (w 0) (Ici 0) 0 := by
      apply hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
        (((hc.congr he) _ ht).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hT)
      apply ((hw _ ht).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)).congr'
      filter_upwards [Ioo_mem_nhdsGT hT] with x hx
      exact (hd _ hx).deriv.symm
    simpa using hleft.union hright
  rcases ht.2.lt_or_eq with h₂ | h₂
  · exact hd _ ⟨h₁,h₂⟩
  subst t
  have hright : HasDerivWithinAt Z (w T) (Ici T) T := by
    have h := ((((hasDerivAt_id' T).sub_const T).smul_const (w T)).const_add (z T))
    rw [one_smul] at h
    apply h.hasDerivWithinAt.congr_of_mem _ (show T ∈ Ici T by simp)
    intro x hx
    rcases eq_or_lt_of_le (show T ≤ x from hx) with rfl | hv
    · simp [Z,hT.not_gt]
    simp [Z,(hT.trans hv).not_gt,hv.not_ge]
  have hleft : HasDerivWithinAt Z (w T) (Iic T) T := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (((hc.congr he) _ ht).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT)
    apply ((hw _ ht).mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self)).congr'
    filter_upwards [Ioo_mem_nhdsLT hT] with x hx
    exact (hd _ hx).deriv.symm
  simpa using hleft.union hright

def field (a b : ℝ → ℝ) (p : Plane) : Plane := (p.2,b p.1-a p.1*p.2)

structure Voyage (a b : ℝ → ℝ) (E H : ℝ) where
  z : ℝ → Plane
  c : ℝ
  T : ℝ
  middle : c ∈ Ioo 0 T
  positive : 0 < E ∧ 0 < H
  ode : ∀ t ∈ Icc 0 T, HasDerivAt z (field a b (z t)) t
  launch : z 0 = (0,speed E)
  back : z T = (0,-speed H)
  peak : (z c).2 = 0
  pos : ∀ t ∈ Ico 0 c, 0 < (z t).2
  neg : ∀ t ∈ Ioc c T, (z t).2 < 0
  turn : b (z c).1 < 0

theorem Swing.voyage (v : Swing a b E H) : ∃ w : Voyage a b E H, (w.z w.c).1 = v.h := by
  have h₁ := v.center.1.trans v.center.2
  have h₂ := Ioo_subset_Icc_self v.center
  have hc : ContinuousOn (field a b ∘ v.z) (Icc 0 v.T) := by
    intro t ht
    have hy : (v.z t).1 ∈ Icc 0 v.h := v.bound (v.inv.closed ht)
    have he : ContinuousAt (field a b) (v.z t) := continuousAt_snd.prodMk
      (((v.cb _ hy).comp continuousAt_fst).sub (((v.ca _ hy).comp continuousAt_fst).mul continuousAt_snd))
    exact he.comp_continuousWithinAt (v.zc t ht)
  obtain ⟨z,he,hd⟩ := extend_motion h₁ v.zc hc (fun _ h => v.zd h)
  have hz : z v.peak = (v.h,0) := (he h₂).trans v.z₂
  refine ⟨⟨z,v.peak,v.T,v.center,v.positive,?_,(he (left_mem_Icc.mpr h₁.le)).trans v.z₀,
    (he (right_mem_Icc.mpr h₁.le)).trans v.z₁,congrArg Prod.snd hz,?_,?_,by rw [hz]; exact v.turn⟩,congrArg Prod.fst hz⟩
  · intro t ht; rw [he ht]; exact hd t ht
  · intro t ht; rw [he ⟨ht.1,(ht.2.trans v.center.2).le⟩]; exact v.upward ht
  · intro t ht; rw [he ⟨(v.center.1.trans ht.1).le,ht.2⟩]; exact v.downward ht

namespace Voyage
variable (u : Voyage a b E H) {t : ℝ}

def X (t : ℝ) := (u.z t).1
def V (t : ℝ) := (u.z t).2
def h := u.X u.c

theorem length : 0 < u.T := u.middle.1.trans u.middle.2
theorem X₀ : u.X 0 = 0 := congrArg Prod.fst u.launch
theorem X₁ : u.X u.T = 0 := congrArg Prod.fst u.back
theorem xd (ht : t ∈ Icc 0 u.T) : HasDerivAt u.X (u.V t) t := (u.ode t ht).fst
theorem vd (ht : t ∈ Icc 0 u.T) : HasDerivAt u.V (b (u.X t)-a (u.X t)*u.V t) t := (u.ode t ht).snd
theorem xc : ContinuousOn u.X (Icc 0 u.T) := fun _ ht => (u.xd ht).continuousAt.continuousWithinAt
theorem vc : ContinuousOn u.V (Icc 0 u.T) := fun _ ht => (u.vd ht).continuousAt.continuousWithinAt

theorem inc : StrictMonoOn u.X (Icc 0 u.c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (u.xc.mono (Icc_subset_Icc_right u.middle.2.le))
  rw [interior_Icc]
  intro x hx
  rw [(u.xd ⟨hx.1.le,(hx.2.trans u.middle.2).le⟩).deriv]
  exact u.pos _ (Ioo_subset_Ico_self hx)

theorem dec : StrictAntiOn u.X (Icc u.c u.T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (u.xc.mono (Icc_subset_Icc_left u.middle.1.le))
  rw [interior_Icc]
  intro x hx
  rw [(u.xd ⟨(u.middle.1.trans hx.1).le,hx.2.le⟩).deriv]
  exact u.neg _ (Ioo_subset_Ioc_self hx)

theorem region (ht : t ∈ Icc 0 u.T) : u.X t ∈ Icc 0 u.h := by
  rcases le_total t u.c with h | h
  · exact ⟨u.X₀.symm.trans_le (u.inc.monotoneOn (left_mem_Icc.mpr u.middle.1.le) ⟨ht.1,h⟩ ht.1),
      u.inc.monotoneOn ⟨ht.1,h⟩ (right_mem_Icc.mpr u.middle.1.le) h⟩
  exact ⟨u.X₁.symm.trans_le (u.dec.antitoneOn ⟨h,ht.2⟩ (right_mem_Icc.mpr u.middle.2.le) ht.2),
    u.dec.antitoneOn (left_mem_Icc.mpr u.middle.2.le) ⟨h,ht.2⟩ h⟩

theorem height : 0 < u.h := u.X₀.symm.trans_lt
  (u.inc (left_mem_Icc.mpr u.middle.1.le) (right_mem_Icc.mpr u.middle.1.le) u.middle.1)

def A : Pullback u.X 0 u.c 0 u.h := Classical.choice (Pullback.of_mono u.middle.1.le
  (u.xc.mono (Icc_subset_Icc_right u.middle.2.le)) u.inc u.X₀ rfl)
def B : Pullback u.X u.c u.T 0 u.h := Classical.choice (Pullback.of_anti u.middle.2.le
  (u.xc.mono (Icc_subset_Icc_left u.middle.1.le)) u.dec rfl u.X₁)

theorem A₀ : u.A.x 0 = 0 := (congrArg u.A.x u.X₀.symm).trans (u.A.left _ (left_mem_Icc.mpr u.middle.1.le))
theorem B₀ : u.B.x 0 = u.T := (congrArg u.B.x u.X₁.symm).trans (u.B.left _ (right_mem_Icc.mpr u.middle.2.le))
theorem A₁ : u.A.x u.h = u.c := u.A.left _ (right_mem_Icc.mpr u.middle.1.le)
theorem B₁ : u.B.x u.h = u.c := u.B.left _ (left_mem_Icc.mpr u.middle.2.le)

theorem A_pos {x : ℝ} (hx : x ∈ Ico 0 u.h) : 0 < u.V (u.A.x x) := by
  rcases hx.1.eq_or_lt with rfl | h
  · rw [u.A₀]; exact u.pos _ ⟨le_rfl,u.middle.1⟩
  exact u.pos _ (Ioo_subset_Ico_self (u.A.interior ⟨h,hx.2⟩))

theorem B_neg {x : ℝ} (hx : x ∈ Ico 0 u.h) : u.V (u.B.x x) < 0 := by
  rcases hx.1.eq_or_lt with rfl | h
  · rw [u.B₀]; exact u.neg _ ⟨u.middle.2,le_rfl⟩
  exact u.neg _ (Ioo_subset_Ioc_self (u.B.interior ⟨h,hx.2⟩))

def leg {l r : ℝ} (w : Pullback u.X l r 0 u.h) (hs : Icc l r ⊆ Icc 0 u.T)
    (ht : w.x u.h = u.c) {f : ℝ → ℝ} (hn : ∀ x ∈ Ico 0 u.h, u.V (w.x x) ≠ 0)
    (hf : ∀ x ∈ Ioo 0 u.h, f x*|u.V (w.x x)| = -a x*u.V (w.x x)) : Leg f b u.h where
  u x := u.V (w.x x)^2/2
  c := (((u.vc.mono hs).comp w.cont w.closed).pow 2).div_const _
  pos x hx := div_pos (sq_pos_of_ne_zero (hn _ hx)) zero_lt_two
  zero := by rw [ht,V,u.peak]; norm_num
  rate x hx := by
    have hg := hs (w.closed (Ioo_subset_Icc_self hx))
    have hv := hn _ (Ioo_subset_Ico_self hx)
    have he : speed (u.V (w.x x)^2/2) = |u.V (w.x x)| := by
      rw [speed,mul_div_cancel₀ _ two_ne_zero,Real.sqrt_sq_eq_abs]
    have hd := w.deriv hx (u.xd hg) hv
    refine (((((u.vd hg).pow 2).div_const 2).comp x hd)).congr_deriv ?_
    rw [he,hf x hx,w.right _ (Ioo_subset_Icc_self hx)]
    field_simp
    ring

def swing (ha : ∀ x ∈ Icc 0 u.h, ContinuousAt a x) (hb : ∀ x ∈ Icc 0 u.h, ContinuousAt b x) : Swing a b E H where
  h := u.h
  pos := u.height
  ca := ha
  cb := hb
  turn := u.turn
  u := u.leg u.A (Icc_subset_Icc_right u.middle.2.le) u.A₁ (fun _ hx => (u.A_pos hx).ne')
    (fun _ hx => by rw [abs_of_pos (u.A_pos (Ioo_subset_Ico_self hx)),Pi.neg_apply])
  v := u.leg u.B (Icc_subset_Icc_left u.middle.1.le) u.B₁ (fun _ hx => (u.B_neg hx).ne)
    (fun _ hx => by rw [abs_of_neg (u.B_neg (Ioo_subset_Ico_self hx))]; ring)
  first := by
    change u.V (u.A.x 0)^2/2 = E
    rw [u.A₀,V,u.launch]
    dsimp only
    nlinarith only [speed_sq u.positive.1.le]
  last := by
    change u.V (u.B.x 0)^2/2 = H
    rw [u.B₀,V,u.back]
    dsimp only
    nlinarith only [speed_sq u.positive.2.le]

end Voyage
end
end FourCycles.Shooting
