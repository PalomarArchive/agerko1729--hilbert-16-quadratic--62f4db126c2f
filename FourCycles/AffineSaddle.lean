module

public import FourCycles.AffineClock
public import FourCycles.Trapping

@[expose] public section

/-!
# The linear saddle at the endpoint of the exterior slide

In the coordinates y and xy the system is linear. Its two
flights reach the section y=1 and have constant folded slope.
Their total duration in the damping clock tends to infinity
as the turning ordinate decreases to zero.
-/
namespace FourCycles.Slide.LinearSaddle
open Set Cubic.Ordinary
noncomputable section

def chart (A B : ℝ) : Perko.Chart := ⟨-1,0,0,A,0,B,0⟩
abbrev side (A B : ℝ) := Response.lowerSide (chart A B) 1
def μ (A B : ℝ) := -B/A^2
def force (A B x : ℝ) := B/A+μ A B*x

variable {A B x a t k : ℝ}

theorem row (A B x : ℝ) : (side A B).y x=1-x := by
  change 1+(-1)*x=_
  ring

theorem restoring (A B y : ℝ) : (chart A B).R y=B := by
  simp [Perko.Chart.R,chart,Perko.Chart.field,Poly.eval]

theorem weight (A B : ℝ) {y : ℝ} (hy : 0 < y) : (side A B).weight y=y := by
  simp [Response.Side.weight,side,Response.lowerSide,chart,Real.exp_log hy]

theorem drag (A B : ℝ) (hx : x < 1) : (side A B).a x=A := by
  have hy := sub_pos.mpr hx
  rw [Response.Side.a,row,weight A B hy]
  have hd : (chart A B).damping (1-x)=A := by simp [Perko.Chart.damping,chart]
  rw [hd,show (side A B).e= -1 from rfl,neg_neg,one_mul,mul_div_cancel_left₀ _ hy.ne']

theorem push (A B : ℝ) (hx : x < 1) : (side A B).b x= -B*(1-x) := by
  have hy := sub_pos.mpr hx
  rw [Response.Side.b,row,weight A B hy,restoring,show (side A B).e= -1 from rfl]
  field_simp

theorem active (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ioo 0 1) : Active (side A B) a := by
  have hs (x : ℝ) : (side A B).e*(chart A B).R ((side A B).y x)<0 := by
    rw [restoring,show (side A B).e= -1 from rfl,neg_one_mul]
    exact neg_neg_of_pos hB
  have h : Returning (side A B) a :=
    ⟨ha.1,zero_lt_one,by rw [row]; exact sub_pos.mpr ha.2,hs a⟩
  exact ⟨h,rfl,h.passage (fun _ _ => hs _),fun x hx => by rwa [drag A B (hx.2.trans_lt ha.2)]⟩

def fold (hA : 0 < A) (ha : a < 1) (v : Active (side A B) a) : v.datum.v.Folding where
  H := fun x => A*x
  W := force A B
  S := fun _ => μ A B
  origin := mul_zero _
  height x hx := by
    rw [v.datum.drag,drag A B (hx.2.trans_lt (v.datum.height.trans_lt ha))]
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul A
  folded x hx := by
    have hx' := hx.2.trans (v.datum.height.trans_lt ha)
    rw [Response.Traversal.force,v.datum.force,v.datum.drag,push A B hx',drag A B hx']
    unfold force μ
    field_simp; ring
  slope x _ := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul (μ A B)).const_add (B/A)

def sample (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ioo 0 1) (hr : t=(graph (side A B)).duration a) :=
  let v := active hA hB ha
  v.sample (fold hA ha.2 v) hr

theorem line (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ioo 0 1) (hr : t=(graph (side A B)).duration a) :
    Line (sample hA hB ha hr).wave (μ A B) := by
  have hi : μ A B < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hB) (sq_pos_of_pos hA)
  exact ⟨hi.trans (by norm_num),fun _ ht => (sample hA hB ha hr).wave.value _ ht⟩

theorem eval (A B : ℝ) (z : Plane) :
    (chart A B).field.eval z = (-z.1^2+A*z.1+B,z.1*z.2) := by
  apply Prod.ext <;> dsimp [Field.eval,chart,Perko.Chart.field,Poly.eval] <;> ring

theorem divergence (A B : ℝ) (z : Plane) :
    (chart A B).field.trace z = A-z.1 := by
  dsimp [Field.trace,chart,Perko.Chart.field,Poly.dx,Poly.dy]; ring

theorem log_d (v : sideShot (side A B) k a) (hk : k^2=1) (ha : a ∈ Ioo 0 1)
    (ht : t ∈ Icc 0 v.d) : HasDerivAt (fun u => Real.log (v.z u).2) (k*(v.z t).1) t := by
  have hv := sideShot.row v ha.1 ht
  simp only [row,show (side A B).m=1 from rfl,uIcc_of_le (sub_le_self _ ha.1.le)] at hv
  have hy := (sub_pos.mpr ha.2).trans_le hv.1
  have h : HasDerivAt (fun u => (v.z u).2) ((oriented (chart A B).field k).eval (v.z t)).2 t :=
    (v.ode t ht).snd
  rw [orient_eval hk,eval] at h
  apply (h.log hy.ne').congr_deriv
  change k*((v.z t).1*(v.z t).2)/(v.z t).2=_
  rw [←mul_assoc,mul_div_cancel_right₀ _ hy.ne']

theorem trace (v : sideShot (side A B) k a) (hk : k^2=1) (ha : a ∈ Ioo 0 1) :
    v.trace=k*A*v.d+Real.log (1-a) := by
  let f := fun t => k*A*t-Real.log (v.z t).2
  let g := fun t => (oriented (chart A B).field k).trace (v.z t)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 v.d) : HasDerivAt f (g t) t := by
    rw [uIcc_of_le v.pos.le] at ht
    apply (((hasDerivAt_id' t).const_mul (k*A)).sub (log_d v hk ha ht)).congr_deriv
    unfold g
    rw [orient_trace hk,divergence]
    ring
  have hc : ContinuousOn g (uIcc 0 v.d) := by
    rw [uIcc_of_le v.pos.le]
    intro t ht
    have hv := (v.ode _ ht).continuousAt
    unfold g Field.trace Poly.dx Poly.dy
    fun_prop
  change (∫ t in 0..v.d, g t)=_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold f
  rw [v.endrow,v.start]
  change (k*A*v.d-Real.log 1)-(_-Real.log ((side A B).y a))=_
  simp only [row,Real.log_one]; ring

theorem duration (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ioo 0 1)
    (v : Passage (side A B) a) :
    (graph (side A B)).duration a=A*(v.launch.d+v.ret.d) := by
  rw [v.trace (active hA hB ha).toReturning,trace v.launch (Passage.rev_unit _) ha,
      trace v.ret (side A B).unit ha]
  change -(-1)*A*_+_-((-1)*A*_+_)=_
  ring

theorem speed_bound (hA : 0 < A) (hB : 0 < B) (v : sideShot (side A B) k a) (hk : k=1)
    (ht : t ∈ Ioc 0 v.d) : (v.z t).1<1+A+B := by
  subst k
  let f := fun t => (v.z t).1
  let g := fun t => -(f t)^2+A*f t+B
  have hd (x : ℝ) (hx : x ∈ Icc 0 v.d) : HasDerivAt f (g x) x := by
    have hi : HasDerivAt f ((oriented (chart A B).field 1).eval (v.z x)).1 x := (v.ode _ hx).fst
    rwa [orient_eval (show (1:ℝ)^2=1 by norm_num),one_smul,eval] at hi
  have hi : f 0 ≤ 1+A+B := by unfold f; rw [v.start]; simp [turn,chart]; linarith
  apply Barriers.fence hd hi _ t ht
  intro u _ he
  unfold g
  rw [he]
  nlinarith only [hA,hB,mul_pos hA hB,sq_nonneg B]

theorem time_bound (hA : 0 < A) (hB : 0 < B) (ha : a ∈ Ioo 0 1) (v : sideShot (side A B) k a)
    (hk : k=1) : -Real.log (1-a) < (1+A+B)*v.d := by
  let f := fun x => (1+A+B)*x-Real.log (v.z x).2
  have hd (x : ℝ) (hx : x ∈ Icc 0 v.d) : HasDerivAt f ((1+A+B)*1-k*(v.z x).1) x :=
    ((hasDerivAt_id' x).const_mul _).sub (log_d v (by rw [hk]; norm_num) ha hx)
  have hi : StrictMonoOn f (Icc 0 v.d) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(hd x (Ioo_subset_Icc_self hx)).deriv]
    have hv := speed_bound hA hB v hk (Ioo_subset_Ioc_self hx)
    simp only [hk,mul_one,one_mul,sub_pos]; exact hv
  have hh := hi ⟨le_rfl,v.pos.le⟩ ⟨v.pos.le,le_rfl⟩ v.pos
  unfold f at hh
  rw [v.start,v.endrow] at hh
  change _-Real.log ((side A B).y a)<_-Real.log 1 at hh
  simpa only [row,Real.log_one,sub_zero,mul_zero,zero_sub] using hh

theorem long (hA : 0 < A) (hB : 0 < B) (t : ℝ) (ht : 0 < t) :
    ∃ x ∈ Ioo 0 1, t < (graph (side A B)).duration x := by
  let C := 1+A+B
  have hc : 0 < C := by unfold C; positivity
  let u := C*(t/A)
  let x := 1-Real.exp (-u)
  have hu : 0 < u := mul_pos hc (div_pos ht hA)
  have hx : x ∈ Ioo 0 1 :=
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)),sub_lt_self _ (Real.exp_pos _)⟩
  let v := (active hA hB hx).shots.some
  have he : -(side A B).e=1 := neg_neg _
  have hi := time_bound hA hB hx v.launch he
  rw [show 1-x=Real.exp (-u) by unfold x; ring,Real.log_exp,neg_neg] at hi
  have hp : t/A < v.launch.d := lt_of_mul_lt_mul_left hi hc.le
  refine ⟨x,hx,?_⟩
  rw [duration hA hB hx v]
  linarith only [(div_lt_iff₀ hA).mp hp,mul_pos hA v.ret.pos]

theorem face (hA : 0 < A) (hB : 0 < B) : Face (graph (side A B)).path 1 := by
  have hr : (side A B).e*(chart A B).R (side A B).m<0 := by
    rw [restoring,show (side A B).e= -1 from rfl,neg_one_mul]
    exact neg_neg_of_pos hB
  have forward (x : ℝ) (hx : x ∈ Ioo 0 1) := (sample hA hB hx rfl).forward
    (fun t ht => ((line hA hB hx rfl).fixed _ ht).trans_lt (line hA hB hx rfl).cap)
  exact ⟨fun _ hx => (sample hA hB hx rfl).motion.self_of_nhds,fun _ hx => (active hA hB hx).pos_time,
    fun x hx => (forward x hx).1,fun x hx => (forward x hx).2,
    short_side zero_lt_one hr (fun _ hx => active hA hB hx),long hA hB⟩

end
end FourCycles.Slide.LinearSaddle
