module

public import FourCycles.JoinedVariation

@[expose] public section

/-!
# Sampling a joined interior in the regular height

The section at which forces join may occur before or after the
zero of signed remaining time. Both legs continue through the
whole interval to the equal-speed cut.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.DoubleParams.Below
noncomputable section
open Shooting
variable {p : DoubleParams} {A B E l L h x y r : ℝ} {M N f g : ℝ → ℝ} {bad : Set ℝ}
  {w : Splice (right p).a (right p).b g M N E l L h} {u : w.Active r}

structure View (z : Landscape p A B f (paste l g (right p).b) bad) (v : w.Active r) : Prop where
  end_le : h ≤ B
  middle : L ≤ p.K-1

namespace View
variable {z : Landscape p A B f (paste l g (right p).b) bad} (q : View z u)

def H (p : DoubleParams) (x : ℝ) := height p (1+x)

theorem H_zero : H p 0 = 0 := by simp [H,height]

include q

omit q in
theorem Hd (hp : p.regular) (hx : 0 ≤ x) : HasDerivAt (H p) ((right p).a x) x := by
  rw [right,BelowData.wing_a hp hx]
  have he := ((p.F_deriv hp (show 0 < 1+x by linarith only [hx])).const_sub (p.F 1)).comp x
    ((hasDerivAt_id' x).const_add 1)
  exact he.congr_deriv (mul_one _)

omit q in
theorem cont (hp : p.regular) : ContinuousOn (H p) (Icc 0 u.k) := fun _ h => (Hd hp h.1).continuousAt.continuousWithinAt

theorem drag (hx : x ∈ Ioo 0 u.k) : 0 < (right p).a x := by
  have hh : 1+x ∈ Ioo 1 p.K := by constructor <;> linarith only [hx.1,hx.2,u.cut.2,q.middle]
  rw [right,BelowData.wing_a z.range.hp hx.1.le]
  exact neg_pos.mpr (p.Fd_neg (zero_lt_one.trans hh.1) (p.A_middle hh))

theorem inc : StrictMonoOn (H p) (Icc 0 u.k) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cont z.range.hp)
  rw [interior_Icc]
  exact fun x hx => (Hd z.range.hp hx.1.le).deriv.symm ▸ q.drag hx

theorem pos : 0 < H p u.k := H_zero.symm.trans_lt (q.inc (left_mem_Icc.mpr u.kp.le) (right_mem_Icc.mpr u.kp.le) u.kp)

def X : Pullback (H p) 0 u.k 0 (H p u.k) :=
  (Pullback.of_mono u.kp.le (cont z.range.hp) q.inc H_zero rfl).some

theorem X₀ : q.X.x 0 = 0 := (congrArg q.X.x H_zero.symm).trans (q.X.left _ (left_mem_Icc.mpr u.kp.le))
theorem X₁ : q.X.x (H p u.k) = u.k := q.X.left _ (right_mem_Icc.mpr u.kp.le)

theorem Xd (hx : x ∈ Ioo 0 (H p u.k)) : HasDerivAt q.X.x ((right p).a (q.X.x x))⁻¹ x :=
  q.X.deriv hx (Hd z.range.hp (q.X.interior hx).1.le) (q.drag (q.X.interior hx)).ne'

def row (x : ℝ) := 1+q.X.x x

theorem rp (hx : x ∈ Ioo 0 (H p u.k)) : q.row x ∈ Ioo 1 p.K := by
  have he := q.X.interior hx
  unfold row
  exact ⟨lt_add_of_pos_right _ he.1,by linarith only [he.2,u.cut.2,q.middle]⟩

theorem rd (hx : x ∈ Ioo 0 (H p u.k)) : HasDerivAt q.row (-1/p.Fd (q.row x)) x := by
  apply ((q.Xd hx).const_add 1).congr_deriv
  rw [show (right p).a (q.X.x x) = -p.Fd (q.row x) from BelowData.wing_a z.range.hp (q.X.interior hx).1.le,
    inv_neg,neg_div,one_div]

def W := z.i.W ∘ q.row

theorem force (hx : x ∈ Ioo 0 (H p u.k)) :
    -(paste l g (right p).b (q.X.x x)) = q.W x*(right p).a (q.X.x x) := by
  have hp := q.X.interior hx
  have he := z.interior _ (Ioo_subset_Ioo_right (u.inside.trans q.end_le) hp)
    (hp.2.trans_le (u.cut.2.trans q.middle))
  rw [show (right p).y (q.X.x x) = 1+q.X.x x from BelowData.wing_y _ _] at he
  exact he

theorem restoring (hx : x ∈ Ioo 0 (H p u.k)) : 0 < q.W x := by
  have hp := q.X.interior hx
  apply pos_of_mul_pos_left _ (q.drag hp).le
  rw [←q.force hx]
  exact neg_pos.mpr (w.force _ ⟨hp.1.le,hp.2.le.trans u.inside⟩)

def leg {a U T : ℝ → ℝ} {F : Flight.Family}
    (v : Join a (right p).b g U T F E l h) (ε : ℝ) (he : ε^2 = 1) (hd : ∀ x, a x = ε*(right p).a x) :
    Excursion.Leg 0 (H p u.k) ε q.W where
  speed x := speed (v.y (q.X.x x))
  clock x := ε*(Real.log (v.d (q.X.x x))-Real.log (v.d 0))
  cont := speed_cont.comp_continuousOn ((v.cont.1.mono (Icc_subset_Icc_right u.inside)).comp q.X.cont q.X.closed)
  ctime := continuousOn_const.mul ((((v.cont.2.log (fun _ hx => (v.dp hx).ne')).mono
    (Icc_subset_Icc_right u.inside)).comp q.X.cont q.X.closed).sub continuousOn_const)
  pos _ hx := speed_pos (v.pos (Ioo_subset_Ico_self (Ioo_subset_Ioo_right u.inside (q.X.interior hx))))
  energy x hx := by
    have hy := Ioo_subset_Ico_self (Ioo_subset_Ioo_right u.inside (q.X.interior hx))
    have hd' := (v.yd hy).comp x (q.Xd hx)
    have he' : (fun t => speed (v.y (q.X.x t))^2/2) =ᶠ[𝓝 x] v.y ∘ q.X.x := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [speed_sq (v.pos (Ioo_subset_Ico_self (Ioo_subset_Ioo_right u.inside (q.X.interior ht)))).le,
        Function.comp_apply]
      ring
    refine (hd'.congr_of_eventuallyEq he').congr_deriv ?_
    have hp := q.drag (q.X.interior hx)
    rw [hd]
    field_simp
    linarith only [q.force hx]
  time x hx := by
    have hy := Ioo_subset_Ico_self (Ioo_subset_Ioo_right u.inside (q.X.interior hx))
    have hp := v.dp (Ico_subset_Icc_self hy)
    have hspeed := speed_pos (v.pos hy)
    have ha := q.drag (q.X.interior hx)
    have hh := ((v.dd hy).log hp.ne').comp x (q.Xd hx)
    refine ((hh.sub_const (Real.log (v.d 0))).const_mul ε).congr_deriv ?_
    rw [hd]
    field_simp
    exact he

def flight : Excursion.CutFlight q.W where
  h := H p u.k
  h_pos := q.pos
  p := q.leg w.u (-1) (by norm_num) (by simp)
  n := q.leg w.v 1 (by norm_num) (by simp)
  p_zero := by simp [leg,q.X₀]
  n_zero := by simp [leg,q.X₀]

theorem elapsed (hx : x ∈ Icc 0 u.k) : q.flight.elapsed (H p x) = r-w.t x := by
  have h₀ := left_mem_Icc.mpr w.pos.le
  have h₁ := Icc_subset_Icc_right u.inside hx
  simp only [Excursion.CutFlight.elapsed,flight,leg,q.X.left _ hx,←u.start,Splice.t,
    Real.log_div (w.u.dp h₁).ne' (w.v.dp h₁).ne',Real.log_div (w.u.dp h₀).ne' (w.v.dp h₀).ne']
  ring

theorem cut : q.flight.loss q.flight.h = 0 := by
  simp only [Excursion.CutFlight.loss,flight,leg,q.X₁,sub_eq_zero.mp u.loss,sub_self]

theorem p_eq (hx : x ∈ Icc 0 u.k) : q.flight.p.speed (H p x) = speed (w.u.y x) := by
  simp only [flight,leg,q.X.left _ hx]
theorem n_eq (hx : x ∈ Icc 0 u.k) : q.flight.n.speed (H p x) = speed (w.v.y x) := by
  simp only [flight,leg,q.X.left _ hx]

omit q in
theorem atTime (ht : y ∈ Ioc 0 r) : u.X.x y ∈ Icc 0 u.k :=
  Ico_subset_Icc_self (Ico_subset_Ico_right u.cut.1 (u.reg ht))

def timed : Excursion.TimedFlight r where
  W := q.W
  v := q.flight
  x := H p ∘ u.X.x
  inside t ht := by
    have hx := Ioo_subset_Ioo_right u.cut.1 (u.X.interior ht)
    have hv := Ioo_subset_Icc_self hx
    exact ⟨H_zero.symm.trans_lt (q.inc (left_mem_Icc.mpr u.kp.le) hv hx.1),
      q.inc hv (right_mem_Icc.mpr u.kp.le) hx.2⟩
  endpoint := by rw [Function.comp_apply,u.launch,H_zero]
  cont := (cont z.range.hp).comp (u.X.cont.mono Ioc_subset_Icc_self) (fun _ h => atTime h)
  time t ht := by
    rw [Function.comp_apply,q.elapsed (atTime ht),u.X.right _ (Ioc_subset_Icc_self ht)]
  gain t ht := by
    rw [Function.comp_apply,q.n_eq (atTime ht),q.p_eq (atTime ht)]
    exact u.speeds (Ico_subset_Ico_right u.cut.1 (u.reg ht))
  cut := q.cut
  span := by
    change r ≤ q.flight.elapsed (H p u.k)
    rw [q.elapsed (right_mem_Icc.mpr u.kp.le)]
    have hm := w.falling.antitoneOn (Ioc_subset_Icc_self u.middle) ⟨u.kp.le,u.cut.2⟩ u.cut.1
    linarith only [hm,u.time]

theorem ratio (ht : y ∈ Ioc 0 r) : q.timed.z y = u.ratio y := by
  simp only [Excursion.TimedFlight.z,Excursion.TimedFlight.sum,Excursion.TimedFlight.p,
    Excursion.TimedFlight.n,timed,Function.comp_apply,q.p_eq (atTime ht),q.n_eq (atTime ht),
    Splice.Active.ratio,Splice.z,Response.z]

theorem launch : q.timed.p r = speed (M E) ∧ q.timed.n r = speed (N E) := by
  have hx := left_mem_Icc.mpr u.kp.le
  simp only [Excursion.TimedFlight.p,Excursion.TimedFlight.n,timed,Function.comp_apply,
    u.launch,q.p_eq hx,q.n_eq hx,w.u.first,w.v.first,and_self]

def sample : z.i.Sample p r := by
  have hn (x : ℝ) (hx : x ∈ Ioo 0 (H p u.k)) : p.Fd (q.row x) ≠ 0 :=
    (p.Fd_neg (zero_lt_one.trans (q.rp hx).1) (p.A_middle (q.rp hx))).ne
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (H p u.k)) : HasDerivAt q.W (z.i.P (q.row x)) x :=
    ((z.iv.d _ (q.rp hx)).comp x (q.rd hx)).congr_deriv (by field_simp [hn x hx])
  have he (x : ℝ) (hx : x ∈ Ioo 0 (H p u.k)) : deriv q.W =ᶠ[𝓝 x] z.i.P ∘ q.row := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hd t ht).deriv
  refine ⟨q.timed,q.row,by rw [row,q.X₀,add_zero],continuousOn_const.add q.X.cont,
    fun _ hx => q.X.right _ (Ioo_subset_Icc_self hx),fun _ hx => q.rd hx,fun _ _ => rfl,hd,?_,?_⟩
  · intro x hx
    exact ((z.iv.pc _ (q.rp hx)).comp (q.rd hx).continuousAt).congr_of_eventuallyEq (he x hx)
  intro x hx hbad
  have hw := (z.iv.ddAway _ (q.rp hx) hbad).comp x (q.rd hx)
  exact (hw.congr_of_eventuallyEq (he x hx)).congr_deriv (by field_simp [hn x hx])

end View
end
end FourCycles.DoubleParams.Below
