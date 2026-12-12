module

public import FourCycles.SwingClocks

@[expose] public section

/-! # Variation through a transverse join in the signed clock -/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Shooting.Splice
noncomputable section
open Response Response.Order DoubleParams
variable {a b c M N : ℝ → ℝ} {E l L h x t r : ℝ} (w : Splice a b c M N E l L h)

/-- Distinguish the elapsed-time cut from the equal-speed cut. -/
structure Active (r : ℝ) where
  j : ℝ
  k : ℝ
  start : w.t 0 = r
  middle : j ∈ Ioc 0 L
  cut : k ∈ Icc j L
  time : w.t j = 0
  loss : w.loss k = 0

theorem active (he : w.t 0 = r) (hr : 0 < r) : Nonempty (Active w r) := by
  obtain ⟨j,hj,k,hk,ht,hl⟩ := w.levels (hr.trans_eq he.symm)
  exact ⟨⟨j,k,he,hj,hk,ht,hl⟩⟩

namespace Active
variable {w} (v : Active w r)

theorem kp : 0 < v.k := v.middle.1.trans_le v.cut.1
theorem inside : v.k ≤ h := v.cut.2.trans w.edge.2
theorem edge : v.j ≤ h := v.middle.2.trans w.edge.2

include v in
theorem pos : 0 < r := by
  have h := w.falling (left_mem_Icc.mpr w.knot.le) (Ioc_subset_Icc_self v.middle) v.middle.1
  rwa [v.time,v.start] at h

def X : Pullback w.t 0 v.j 0 r :=
  (Pullback.of_anti v.middle.1.le (w.cont.mono (Icc_subset_Icc_right v.edge))
    (w.falling.mono (Icc_subset_Icc_right v.middle.2)) v.start v.time).some

theorem launch : v.X.x r = 0 := (congrArg v.X.x v.start.symm).trans (v.X.left _ (left_mem_Icc.mpr v.middle.1.le))
theorem reg (ht : t ∈ Ioc 0 r) : v.X.x t ∈ Ico 0 v.j := by
  rcases ht.2.lt_or_eq with h | rfl
  · exact Ioo_subset_Ico_self (v.X.interior ⟨ht.1,h⟩)
  rw [v.launch]; exact left_mem_Ico.mpr v.middle.1

theorem order (hx : x ∈ Ico 0 v.k) : 0 < w.loss x :=
  v.loss.symm.trans_lt (w.descending ⟨hx.1,hx.2.le.trans v.cut.2⟩ ⟨v.kp.le,v.cut.2⟩ hx.2)

theorem speeds (hx : x ∈ Ico 0 v.k) : 0 < speed (w.v.y x) ∧ speed (w.v.y x) < speed (w.u.y x) := by
  have h := w.v.pos (Ico_subset_Ico_right v.inside hx)
  exact ⟨speed_pos h,speed_lt h.le (sub_pos.mp (v.order hx))⟩

def ratio := w.z ∘ v.X.x
def var := w.T ∘ v.X.x

theorem bound (ht : t ∈ Ioc 0 r) : v.ratio t ∈ Ioo 0 1 := by
  obtain ⟨hp,hn⟩ := v.speeds (Ico_subset_Ico_right v.cut.1 (v.reg ht))
  exact Response.z_bounds hp hn

theorem cont : ContinuousOn v.var (Ioc 0 r) := by
  intro t ht
  have hx := v.reg ht
  have he := w.T_rate (Ico_subset_Ico_right v.edge hx) (v.order (Ico_subset_Ico_right v.cut.1 hx))
  exact he.continuousAt.comp_continuousWithinAt ((v.X.cont.mono Ioc_subset_Icc_self) t ht)

theorem derivative (ht : t ∈ Ioo 0 r) :
    HasDerivAt v.var (velocity t (v.var t) (v.ratio t)) t := by
  have hx := v.X.interior ht
  have he := Ioo_subset_Ico_self (Ioo_subset_Ioo_right v.edge hx)
  have hneg := (w.rate_neg (Ioo_subset_Ioo_right v.middle.2 hx)).ne
  have hd := v.X.deriv ht (w.clock he) hneg
  have hp := w.T_rate he (v.order (Ico_subset_Ico_right v.cut.1 (Ioo_subset_Ico_self hx)))
  exact (hp.comp t hd).congr_deriv (by rw [v.X.right _ (Ioo_subset_Icc_self ht),mul_inv_cancel_right₀ hneg]; rfl)

private def crop {r b : ℝ} (p : Varying r) (h : b ≤ r) : Varying b where
  z := p.z
  σ := p.σ
  input := p.input
  zmem _ ht := p.zmem _ (Ioc_subset_Ioc_right h ht)
  zcont := p.zcont.mono (Ioc_subset_Ioc_right h)
  zd _ ht := p.zd _ (Ioo_subset_Ioo_right h ht)
  σd _ ht := p.σd _ (Ioo_subset_Ioo_right h ht)
  zlim := p.zlim
  σlim := p.σlim
  T := p.T
  Tcont := p.Tcont.mono (Ioc_subset_Ioc_right h)
  Td _ ht := p.Td _ (Ioo_subset_Ioo_right h ht)
  Tlim := p.Tlim
  zexp := by
    obtain ⟨q,hc,he⟩ := p.zexp
    exact ⟨q,hc.mono (Icc_subset_Icc_right h),fun _ ht => he _ (Ioc_subset_Ioc_right h ht)⟩

theorem initial (p : Varying r) (hi : p.Upward) (h₀ : w.Initial)
    (hz : ∀ t ∈ Ioo 0 r, p.z t < v.ratio t) : ∃ t ∈ Ioo 0 r, v.var t < p.T t := by
  rcases h₀ with h₀ | ⟨hh,b,q,hb,he⟩
  · have ht := p.Tlim.eventually (eventually_gt_nhds (show (-1:ℝ)<0 by norm_num))
    obtain ⟨t,ht,hu⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min v.pos (show (0:ℝ)<1/2 by norm_num))) ht).exists
    have hv : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩
    have hp : 0 < p.T t := by
      rw [lt_div_iff₀ (pow_pos ht.1 3)] at hu
      nlinarith only [hu,sq_pos_of_pos ht.1,mul_lt_mul_of_pos_right (ht.2.trans_le (min_le_right _ _)) (sq_pos_of_pos ht.1)]
    refine ⟨t,hv,lt_trans ?_ hp⟩
    have hx := v.reg (Ioo_subset_Ioc_self hv)
    have ht' := Ico_subset_Ico_right v.edge hx
    rw [var,Function.comp_apply,w.T_norm ht',normalize]
    exact mul_neg_of_neg_of_pos (w.diff_inc h₀ (Ico_subset_Ico_right v.middle.2 hx))
      (div_pos (mul_pos (Real.exp_pos _) (mul_pos zero_lt_two (v.order (Ico_subset_Ico_right v.cut.1 hx))))
        (w.u.dp (Ico_subset_Icc_self ht')))
  have hj : v.j = h := by
    have heq : w.t v.j = w.t h := v.time.trans w.finish.symm
    exact w.falling.injOn (Ioc_subset_Icc_self v.middle) ⟨w.pos.le,hh.ge⟩ heq
  have hl : l ∈ Icc 0 L := ⟨w.u.mid.1.le,w.edge.1.le⟩
  have hp : 0 < w.t l := v.time.symm.trans_lt (w.falling hl (Ioc_subset_Icc_self v.middle)
    (w.u.mid.2.trans_eq hj.symm))
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min v.pos (lt_min hb hp))
  have hur := hu'.trans_le (min_le_left _ _)
  have hub := hu'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hut := hu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have eq (t : ℝ) (ht : t ∈ Ioc 0 u) : q.z t = v.ratio t ∧ q.T t = v.var t := by
    have hr : t ∈ Ioo 0 r := ⟨ht.1,ht.2.trans_lt hur⟩
    have hx := v.X.interior hr
    have hxt := v.X.right _ (Ioo_subset_Icc_self hr)
    have hs := (w.falling.lt_iff_gt ⟨hx.1.le,hx.2.le.trans v.middle.2⟩ hl).mp
      (hxt.trans_lt (ht.2.trans_lt hut))
    have hg := he _ ⟨hs.le,hx.2.trans_le v.edge⟩
    rwa [hxt] at hg
  have he' : (crop p hur.le).Upward := fun x y hx hxy hy => hi x y hx hxy (hy.trans hur)
  have hlt (t : ℝ) (ht : t ∈ Ioo 0 u) : (crop p hur.le).z t < (crop q hub.le).z t :=
    (hz _ ⟨ht.1,ht.2.trans hur⟩).trans_eq (eq _ (Ioo_subset_Ioc_self ht)).1.symm
  obtain ⟨t,ht⟩ := exists_between hu
  have hw := ((crop p hur.le).first_variation (crop q hub.le) he' (right_mem_Ioc.mpr hu)
    (fun _ h => (hlt _ h).le)).2 ⟨t,ht,hlt t ht⟩
  exact ⟨u,⟨hu,hur⟩,(eq _ (right_mem_Ioc.mpr hu)).2.symm.trans_lt hw⟩

theorem first_variation (p : Varying r) (hi : p.Upward) (h₀ : w.Initial)
    (hz : ∀ t ∈ Ioo 0 r, p.z t < v.ratio t) : v.var r < p.T r := by
  obtain ⟨u,hu,h₀⟩ := v.initial p hi h₀ hz
  let D := p.T-v.var
  have hp : 0 < D u := sub_pos.mpr h₀
  have hbar := hi.barrier p
  have hd (t : ℝ) (ht : t ∈ Ioo 0 r) : HasDerivAt D
      (velocity t (p.T t) (p.z t)-velocity t (v.var t) (v.ratio t)) t :=
    (p.Td t ht).sub (v.derivative ht)
  have grow (t : ℝ) (ht : t ∈ Ioo 0 r) (hv : 0 < D t) : 0 < deriv D t := by
    have he := (hz t ht).le
    have hs := p.zmem t (Ioo_subset_Ioc_self ht)
    have ht' := v.bound (Ioo_subset_Ioc_self ht)
    have hanti := (hbar t ht).antitoneOn ⟨le_rfl,hs.2⟩ ⟨he,ht'.2⟩ he
    have hpos : velocity t (v.var t) (v.ratio t) < velocity t (p.T t) (v.ratio t) :=
      sub_lt_sub_right (div_lt_div_of_pos_right (sub_pos.mp hv) (mul_pos zero_lt_two ht'.1)) _
    rw [(hd t ht).deriv]
    exact sub_pos.mpr (hpos.trans_le hanti)
  have hbound (v : ℝ) (hv : v ∈ Ioo u r) : D u ≤ D v := by
    have hsub : Icc u v ⊆ Ioo 0 r := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
    have hh (s : ℝ) (hs : s ∈ Icc u v) := (hd s (hsub hs)).differentiableAt.hasDerivAt.sub_const (D u)
    have h := Excursion.upcross hv.1 (fun s hs => (hh s hs).differentiableAt)
      (fun s hs he => by rw [(hh s hs).deriv]; exact grow _ (hsub hs) (hp.trans_eq (sub_eq_zero.mp he).symm))
      (sub_nonneg.mpr le_rfl)
    exact (sub_pos.mp h).le
  have hs : closure (Ioo u r) ⊆ Ioc 0 r := by
    rw [closure_Ioo hu.2.ne]; exact fun _ h => ⟨hu.1.trans_le h.1,h.2⟩
  have hcont : ContinuousOn D (closure (Ioo u r)) := (p.Tcont.sub v.cont).mono hs
  have hem : r ∈ closure (Ioo u r) := by rw [closure_Ioo hu.2.ne]; exact ⟨hu.2.le,le_rfl⟩
  exact sub_pos.mp (hp.trans_le (le_on_closure hbound continuousOn_const hcont hem))

end Active
end
end FourCycles.Shooting.Splice
