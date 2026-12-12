module

public import FourCycles.SignedSegment
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

/-!
# A turn at a simple damping zero

Use the outgoing speed P as the scale at the turning row. The
signed clock and energy difference have orders three and five in
P respectively. The resulting comparison ratios are 3/10 and 1/3.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Response.Trial
noncomputable section
variable {M τ : ℝ → ℝ} {E l x : ℝ} (w : Trial M τ E)

def P (x : ℝ) := speed w.f (E,x)
def N (x : ℝ) := speed w.g (E,x)
def df (x : ℝ) := -w.a x * P w x + w.b x
def dg (x : ℝ) := w.a x * N w x + w.b x

theorem dP (hx : x ∈ Ico 0 w.h) : HasDerivAt w.P (w.df x/w.P x) x := by
  have h := (w.left hx).1
  apply ((h.kinetic.const_mul 2).sqrt (mul_ne_zero two_ne_zero h.pos.ne')).congr_deriv
  change 2*w.df x/(2*w.P x) = _
  ring

theorem df_eq (hx : x ∈ Ico 0 w.h) : HasDerivAt (fun x => w.f (E,x)) (w.df x) x :=
  (w.left hx).1.kinetic

theorem dg_eq (hx : x ∈ Ico 0 w.h) : HasDerivAt (fun x => w.g (E,x)) (w.dg x) x :=
  (w.right hx).1.kinetic

private theorem left_limit {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 b)) :
    Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
  (hc _ (right_mem_Icc.mpr hb.le)).mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hb))

theorem f_lim : Tendsto (fun x => w.f (E,x)) (𝓝[<] w.h) (𝓝 0) := by
  simpa only [rest_f] using left_limit w.pos w.energies.1

theorem g_lim : Tendsto (fun x => w.g (E,x)) (𝓝[<] w.h) (𝓝 0) := by
  simpa only [rest_g] using left_limit w.pos w.energies.2

theorem P_lim : Tendsto w.P (𝓝[<] w.h) (𝓝 0) := by
  simpa only [P,speed,mul_zero,Real.sqrt_zero] using! (w.f_lim.const_mul 2).sqrt

theorem N_lim : Tendsto w.N (𝓝[<] w.h) (𝓝 0) := by
  simpa only [N,speed,mul_zero,Real.sqrt_zero] using! (w.g_lim.const_mul 2).sqrt

theorem a_lim : Tendsto w.a (𝓝[<] w.h) (𝓝 (w.a w.h)) :=
  (w.ca _ (right_mem_Icc.mpr w.pos.le)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem b_lim : Tendsto w.b (𝓝[<] w.h) (𝓝 (w.b w.h)) :=
  (w.cb _ (right_mem_Icc.mpr w.pos.le)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem df_lim : Tendsto w.df (𝓝[<] w.h) (𝓝 (w.b w.h)) := by
  simpa only [df,mul_zero,zero_add] using! (w.a_lim.neg.mul w.P_lim).add w.b_lim

theorem dg_lim : Tendsto w.dg (𝓝[<] w.h) (𝓝 (w.b w.h)) := by
  simpa only [dg,mul_zero,zero_add] using! (w.a_lim.mul w.N_lim).add w.b_lim

theorem energy_ratio (hb : w.b w.h ≠ 0) : Tendsto (fun x => w.g (E,x)/w.f (E,x)) (𝓝[<] w.h) (𝓝 1) := by
  apply HasDerivAt.lhopital_zero_nhdsLT (f' := w.dg) (g' := w.df)
  · exact Filter.Eventually.mono (Ico_mem_nhdsLT w.pos) fun _ hx => w.dg_eq hx
  · exact Filter.Eventually.mono (Ico_mem_nhdsLT w.pos) fun _ hx => w.df_eq hx
  · exact w.df_lim.eventually (eventually_ne_nhds hb)
  · exact w.g_lim
  · exact w.f_lim
  · simpa only [div_self hb] using! w.dg_lim.div w.df_lim hb

theorem speed_ratio (hb : w.b w.h ≠ 0) : Tendsto (fun x => w.N x/w.P x) (𝓝[<] w.h) (𝓝 1) := by
  have ht := (w.energy_ratio hb).sqrt
  rw [Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards [Ico_mem_nhdsLT w.pos] with x hx
  have he : w.g (E,x) / w.f (E,x) = (2*w.g (E,x))/(2*w.f (E,x)) := by ring
  rw [he,Real.sqrt_div (mul_pos zero_lt_two (w.right hx).1.pos).le]
  rfl

def thrust := deriv w.a w.h / (2*w.b w.h)
def pace := -2*w.thrust / w.b w.h

namespace Fold
variable {w} (q : Fold w w.h)
include q

theorem b_neg : w.b w.h < 0 := q.force _ (right_mem_Icc.mpr w.pos.le)

theorem thrust_pos : 0 < w.thrust :=
  div_pos_of_neg_of_neg q.simple_root (mul_neg_of_pos_of_neg zero_lt_two q.b_neg)

theorem pace_pos : 0 < w.pace :=
  div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) q.thrust_pos) q.b_neg

theorem drag_ratio : Tendsto (fun x => w.a x/w.P x^2) (𝓝[<] w.h) (𝓝 w.thrust) := by
  have hd := w.ca _ (right_mem_Icc.mpr w.pos.le)
  have hb : 2*w.b w.h ≠ 0 := mul_ne_zero two_ne_zero q.b_neg.ne
  have hf : Tendsto (fun x => w.a x/(2*w.f (E,x))) (𝓝[<] w.h) (𝓝 w.thrust) := by
    apply HasDerivAt.lhopital_zero_nhdsLT (f' := deriv w.a) (g' := fun x => 2*w.df x)
    · filter_upwards [Ico_mem_nhdsLT w.pos] with x hx
      exact ((w.ca _ (Ico_subset_Icc_self hx)).differentiableAt (by simp)).hasDerivAt
    · exact Filter.Eventually.mono (Ico_mem_nhdsLT w.pos) fun _ hx => (w.df_eq hx).const_mul 2
    · exact (w.df_lim.const_mul 2).eventually (eventually_ne_nhds hb)
    · simpa only [q.root] using w.a_lim
    · simpa only [mul_zero] using w.f_lim.const_mul 2
    · have h : ContinuousAt (deriv w.a) w.h := (hd.derivWithin (m := 0) (by simp)).continuousAt
      exact (h.tendsto.mono_left nhdsWithin_le_nhds).div (w.df_lim.const_mul 2) hb
  apply hf.congr'
  filter_upwards [Ico_mem_nhdsLT w.pos] with x hx
  rw [P,(w.left hx).1.square]

theorem clock_ratio :
    Tendsto (fun x => w.t x/w.P x^3) (𝓝[<] w.h) (𝓝 (w.pace/3)) := by
  have hi : ∀ᶠ x in 𝓝[<] w.h, x ∈ Ioo 0 w.h := Ioo_mem_nhdsLT w.pos
  have hj := w.df_lim.eventually (eventually_ne_nhds q.b_neg.ne)
  let g := fun x => 3*w.P x^1*w.df x
  let f := w.rate
  apply HasDerivAt.lhopital_zero_nhdsLT (f' := f) (g' := g)
  · exact hi.mono fun _ hx => w.clock hx
  · filter_upwards [hi] with x hx
    have hp : w.P x ≠ 0 := (w.left (Ioo_subset_Ico_self hx)).1.positive.ne'
    apply ((w.dP (Ioo_subset_Ico_self hx)).pow 3).congr_deriv
    dsimp [g]
    field_simp
  · filter_upwards [hi,hj] with x hx he
    have hp : 0 < w.P x := (w.left (Ioo_subset_Ico_self hx)).1.positive
    exact mul_ne_zero (by positivity) he
  · simpa only [finish] using left_limit w.pos q.cont
  · simpa only [zero_pow (by decide : 3 ≠ 0)] using w.P_lim.pow 3
  · have hr := w.speed_ratio q.b_neg.ne
    have hr' : Tendsto (fun x => w.P x/w.N x) (𝓝[<] w.h) (𝓝 1) := by
      simpa only [inv_div,inv_one] using hr.inv₀ one_ne_zero
    have hd := (q.drag_ratio.neg.mul (hr'.const_add 1)).div (w.df_lim.const_mul 3)
      (mul_ne_zero (by norm_num) q.b_neg.ne)
    have he : -w.thrust*(1+1)/(3*w.b w.h) = w.pace/3 := by unfold pace; ring
    rw [he] at hd
    apply hd.congr'
    filter_upwards [hi,hj] with x hx hc
    have hp : w.P x ≠ 0 := (w.left (Ioo_subset_Ico_self hx)).1.positive.ne'
    have hn : w.N x ≠ 0 := (w.right (Ioo_subset_Ico_self hx)).1.positive.ne'
    change _ = -w.a x*(1/w.P x+1/w.N x) / (3*w.P x^1*w.df x)
    simp only [Pi.div_apply]
    field_simp

theorem gap_ratio :
    Tendsto (fun x => w.gap x/w.P x^5) (𝓝[<] w.h) (𝓝 (w.pace/5)) := by
  have hi : ∀ᶠ x in 𝓝[<] w.h, x ∈ Ioo 0 w.h := Ioo_mem_nhdsLT w.pos
  have hj := w.df_lim.eventually (eventually_ne_nhds q.b_neg.ne)
  let g := fun x => 5*w.P x^3*w.df x
  let f := fun x => -w.a x*(w.P x+w.N x)
  apply HasDerivAt.lhopital_zero_nhdsLT (f' := f) (g' := g)
  · exact hi.mono fun _ hx => w.gap_eq (Ioo_subset_Ico_self hx)
  · filter_upwards [hi] with x hx
    have hp : w.P x ≠ 0 := (w.left (Ioo_subset_Ico_self hx)).1.positive.ne'
    apply ((w.dP (Ioo_subset_Ico_self hx)).pow 5).congr_deriv
    dsimp [g]
    field_simp
  · filter_upwards [hi,hj] with x hx he
    have hp : 0 < w.P x := (w.left (Ioo_subset_Ico_self hx)).1.positive
    exact mul_ne_zero (by positivity) he
  · simpa only [sub_self] using! w.f_lim.sub w.g_lim
  · simpa only [zero_pow (by decide : 5 ≠ 0)] using w.P_lim.pow 5
  · have hr := w.speed_ratio q.b_neg.ne
    have hr' := hr
    have hd := (q.drag_ratio.neg.mul (hr'.const_add 1)).div (w.df_lim.const_mul 5)
      (mul_ne_zero (by norm_num) q.b_neg.ne)
    have he : -w.thrust*(1+1)/(5*w.b w.h) = w.pace/5 := by unfold pace; ring
    rw [he] at hd
    apply hd.congr'
    filter_upwards [hi,hj] with x hx hc
    have hp : w.P x ≠ 0 := (w.left (Ioo_subset_Ico_self hx)).1.positive.ne'
    have hn : w.N x ≠ 0 := (w.right (Ioo_subset_Ico_self hx)).1.positive.ne'
    change _ = (-w.a x*(w.P x+w.N x)) / (5*w.P x^3*w.df x)
    simp only [Pi.div_apply]
    field_simp


theorem ratio_limit :
    Tendsto (fun x => z (w.P x) (w.N x)/w.t x) (𝓝[<] w.h) (𝓝 (3/10)) := by
  have hp := q.pace_pos
  have hv := ((q.gap_ratio.const_mul 2).div ((w.speed_ratio q.b_neg.ne).const_add 1 |>.pow 2)
    (by norm_num)).div q.clock_ratio (by positivity)
  have he : 2*(w.pace/5)/(1+1)^2/(w.pace/3) = 3/10 := by field_simp; ring
  rw [he] at hv
  apply hv.congr'
  filter_upwards [Ioo_mem_nhdsLT w.pos] with x hx
  have hh := Ioo_subset_Ico_self hx
  have ht := q.falling (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr w.pos.le) hx.2
  rw [finish] at ht
  have hu : 0 < w.P x := (w.left hh).1.positive
  have hn : 0 < w.N x := (w.right hh).1.positive
  have hd : 2*w.gap x = w.P x^2-w.N x^2 := by
    rw [P,N,(w.left hh).1.square,(w.right hh).1.square,gap,mul_sub]
  simp only [Pi.div_apply]
  unfold z
  rw [← mul_div_assoc,hd]
  field_simp
  ring

theorem sigma_limit :
    Tendsto (fun x => w.t x * (-w.b x/w.a x * (w.P x+w.N x)/(4*(w.P x*w.N x))))
      (𝓝[<] w.h) (𝓝 (1/3)) := by
  have hu := q.thrust_pos
  have hb := q.b_neg.ne
  have hr : Tendsto (fun x => w.P x/w.N x) (𝓝[<] w.h) (𝓝 1) := by
    simpa only [inv_div,inv_one] using (w.speed_ratio hb).inv₀ one_ne_zero
  have hd := (((q.clock_ratio.mul w.b_lim.neg).div q.drag_ratio hu.ne').mul (hr.const_add 1)).div_const 4
  have he : w.pace/3*(-w.b w.h)/w.thrust*(1+1)/4 = 1/3 := by unfold pace; field_simp; ring
  rw [he] at hd
  apply hd.congr'
  filter_upwards [Ioo_mem_nhdsLT w.pos] with x hx
  have hh := Ioo_subset_Ico_self hx
  have ha := (q.before _ hx).ne'
  have hp : 0 < w.P x := (w.left hh).1.positive
  have hn : 0 < w.N x := (w.right hh).1.positive
  simp only [Pi.div_apply]
  field_simp
  ring

end Fold

namespace Segment
variable {w} (v : Segment w l)
include v

theorem initial : ∀ᶠ t in 𝓝[>] 0, t/4 < v.z t ∧ v.σ t < 1/(2*t) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t in 𝓝[>] 0, t/4 < v.z t ∧ t*v.σ t < 1/2 := by
    rcases v.edge with hh | ⟨hl,hp⟩
    · have he : l = w.h := le_antisymm v.fold.end_le (hh ▸ v.bound.2)
      have q : Fold w w.h := he ▸ v.fold
      have hi : Tendsto v.X (𝓝[>] 0) (𝓝[<] w.h) := hh ▸ v.X_lim
      have hz := (q.ratio_limit.comp hi).eventually (eventually_gt_nhds (show (1:ℝ)/4 < 3/10 by norm_num))
      have hs := (q.sigma_limit.comp hi).eventually (eventually_lt_nhds (show (1:ℝ)/3 < 1/2 by norm_num))
      filter_upwards [Ioo_mem_nhdsGT v.duration_pos,hz,hs] with t ht htz hts
      change 1/4 < v.z t / w.t (v.X t) at htz
      change w.t (v.X t)*v.σ t < 1/2 at hts
      rw [v.TX (Ioo_subset_Icc_self ht)] at htz hts
      exact ⟨by linarith only [(lt_div_iff₀ ht.1).mp htz],hts⟩
    have hc := v.X_lim.mono_right nhdsWithin_le_nhds
    have hx : v.h ∈ Ico 0 w.h := ⟨v.pos.le,hl.trans_le v.fold.end_le⟩
    have b : Branches w.f w.g w.a w.b (E,v.h) :=
      ⟨(w.left hx).1,(w.right hx).1,(w.variations hx).1,(w.variations hx).2,sub_pos.mp hp⟩
    have hd := v.fold.before _ ⟨v.pos,hl⟩
    have f : ContinuousAt v.force v.h :=
      ((w.cb _ (Ico_subset_Icc_self hx)).continuousAt.neg).div
        (w.ca _ (Ico_subset_Icc_self hx)).continuousAt hd.ne'
    have hP := (w.dP hx).continuousAt.tendsto.comp hc
    have hN : Tendsto v.n (𝓝[>] 0) (𝓝 (w.N v.h)) :=
      ((continuousAt_const.mul b.right.kinetic.continuousAt).sqrt.tendsto).comp hc
    have hr : 0 < w.P v.h := b.left.positive
    have hk : 0 < w.N v.h := b.right.positive
    have hsum := hP.add hN
    have hz : Tendsto v.z (𝓝[>] 0) (𝓝 (Response.z (w.P v.h) (w.N v.h))) :=
      (hP.sub hN).div hsum (add_pos hr hk).ne'
    have hs := ((f.tendsto.comp hc).mul hsum).div ((hP.mul hN).const_mul 4) (by positivity)
    have ht : Tendsto (fun t => t*v.σ t) (𝓝[>] 0) (𝓝 0) := by
      have hu := h₀.mul hs
      rw [zero_mul] at hu
      exact hu
    have ho : 0/4 < Response.z (w.P v.h) (w.N v.h) := by
      rw [zero_div]
      exact (Response.z_bounds b.speeds.1 b.speeds.2).1
    exact ((h₀.div_const 4).eventually_lt hz ho).and (ht.eventually (eventually_lt_nhds (by norm_num)))
  filter_upwards [self_mem_nhdsWithin,h₁] with t ht hp
  exact ⟨hp.1,(lt_div_iff₀ (mul_pos zero_lt_two ht)).mpr (by linarith only [hp.2])⟩

def curve : Order.Signed (τ E) := v.signed v.initial

end Segment
end
end FourCycles.Response.Trial
