module

public import FourCycles.SwingJoin

@[expose] public section

/-!
# The signed clock of a joined passage

Both branches use the same original label. Their ratio of
variations determines remaining signed time on either side
of the join, even if the damping changes sign past it.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Shooting
noncomputable section
open Response
variable {a b c M N : ℝ → ℝ} {E l L h x : ℝ}

structure Splice (a b c M N : ℝ → ℝ) (E l L h : ℝ) where
  f : Flight.Family
  g : Flight.Family
  U : ℝ → ℝ
  R : ℝ → ℝ
  u : Join (-a) b c U M f E l h
  v : Join a b c R N g E l h
  turn : U h = R h
  force : ∀ x ∈ Icc 0 h, paste l c b x < 0
  edge : L ∈ Ioc l h
  before : ∀ x ∈ Ioo 0 L, 0 < a x
  after : ∀ x ∈ Ioo L h, a x < 0

namespace Splice
variable (w : Splice a b c M N E l L h)

include w in
theorem pos : 0 < h := w.u.mid.1.trans w.u.mid.2
include w in
theorem knot : 0 < L := w.u.mid.1.trans w.edge.1

def t (x : ℝ) := Real.log (w.u.d x/w.v.d x)
def loss (x : ℝ) := w.u.y x-w.v.y x
def weighted (x : ℝ) := w.u.y x/(w.u.d x)^2-w.v.y x/(w.v.d x)^2
def rate (x : ℝ) := -a x*(1/speed (w.u.y x)+1/speed (w.v.y x))

theorem start : w.t 0 = Real.log (deriv M E / deriv N E) := by rw [t,w.u.jets.1,w.v.jets.1]
theorem finish : w.t h = 0 := by rw [t,(w.u.right w.u.mid.2.le).2.1,(w.v.right w.u.mid.2.le).2.1,w.turn]; simp

theorem exp (hx : x ∈ Icc 0 h) : Real.exp (w.t x) = w.u.d x/w.v.d x :=
  Real.exp_log (div_pos (w.u.dp hx) (w.v.dp hx))

theorem cont : ContinuousOn w.t (Icc 0 h) :=
  (w.u.cont.2.div w.v.cont.2 (fun _ hx => (w.v.dp hx).ne')).log
    (fun _ hx => (div_pos (w.u.dp hx) (w.v.dp hx)).ne')

theorem clock (hx : x ∈ Ico 0 h) : HasDerivAt w.t (w.rate x) x := by
  have h₁ := w.u.dp (Ico_subset_Icc_self hx)
  have h₂ := w.v.dp (Ico_subset_Icc_self hx)
  have hp := speed_pos (w.u.pos hx)
  have hn := speed_pos (w.v.pos hx)
  apply (((w.u.dd hx).fun_div (w.v.dd hx) h₂.ne').log (div_pos h₁ h₂).ne').congr_deriv
  simp only [Pi.neg_apply,rate]
  field_simp
  ring

theorem rate_neg (hx : x ∈ Ioo 0 L) : w.rate x < 0 := by
  have hy : x ∈ Ico 0 h := ⟨hx.1.le,hx.2.trans_le w.edge.2⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (w.before _ hx))
    (add_pos (one_div_pos.mpr (speed_pos (w.u.pos hy))) (one_div_pos.mpr (speed_pos (w.v.pos hy))))

theorem falling : StrictAntiOn w.t (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (w.cont.mono (Icc_subset_Icc_right w.edge.2))
  rw [interior_Icc]
  intro x hx
  rw [(w.clock ⟨hx.1.le,hx.2.trans_le w.edge.2⟩).deriv]
  exact w.rate_neg hx

theorem rising : StrictMonoOn w.t (Icc L h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (w.cont.mono (Icc_subset_Icc_left w.knot.le))
  rw [interior_Icc]
  intro x hx
  have hy : x ∈ Ico 0 h := ⟨(w.knot.trans hx.1).le,hx.2⟩
  rw [(w.clock hy).deriv]
  exact mul_pos (neg_pos.mpr (w.after _ hx))
    (add_pos (one_div_pos.mpr (speed_pos (w.u.pos hy))) (one_div_pos.mpr (speed_pos (w.v.pos hy))))

theorem ldc : ContinuousOn w.loss (Icc 0 h) := w.u.cont.1.sub w.v.cont.1

theorem ldd (hx : x ∈ Ico 0 h) : HasDerivAt w.loss (-a x*(speed (w.u.y x)+speed (w.v.y x))) x :=
  ((w.u.yd hx).sub (w.v.yd hx)).congr_deriv (by rw [Pi.neg_apply]; ring)

theorem descending : StrictAntiOn w.loss (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (w.ldc.mono (Icc_subset_Icc_right w.edge.2))
  rw [interior_Icc]
  intro x hx
  have hy : x ∈ Ico 0 h := ⟨hx.1.le,hx.2.trans_le w.edge.2⟩
  rw [(w.ldd hy).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (w.before _ hx))
    (add_pos (speed_pos (w.u.pos hy)) (speed_pos (w.v.pos hy)))

theorem ascending : StrictMonoOn w.loss (Icc L h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (w.ldc.mono (Icc_subset_Icc_left w.knot.le))
  rw [interior_Icc]
  intro x hx
  have hy : x ∈ Ico 0 h := ⟨(w.knot.trans hx.1).le,hx.2⟩
  rw [(w.ldd hy).deriv]
  exact mul_pos (neg_pos.mpr (w.after _ hx)) (add_pos (speed_pos (w.u.pos hy)) (speed_pos (w.v.pos hy)))

theorem loss_end : w.loss h = 0 := by rw [loss,w.u.last,w.v.last,sub_zero]

private theorem single {U : ℝ → ℝ} {f : Flight.Family} (v : Join a b c U M f E l h)
    (hx : x ∈ Ico 0 h) : HasDerivAt (fun t => v.y t/v.d t^2) (paste l c b x/v.d x^2) x := by
  have hd := v.dp (Ico_subset_Icc_self hx)
  have hp := speed_pos (v.pos hx)
  apply ((v.yd hx).fun_div ((v.dd hx).pow 2) (pow_ne_zero _ hd.ne')).congr_deriv
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  linear_combination a x * speed_sq (v.pos hx).le

theorem weight (hx : x ∈ Ico 0 h) : HasDerivAt w.weighted
    (paste l c b x*(1/(w.u.d x)^2-1/(w.v.d x)^2)) x :=
  ((single w.u hx).sub (single w.v hx)).congr_deriv (by ring)

theorem balance (hx : x ∈ Icc 0 L) (hz : w.t x = 0) (ht : x < h) : 0 < w.loss x := by
  have hc : ContinuousOn w.weighted (Icc 0 h) :=
    (w.u.cont.1.div (w.u.cont.2.pow 2) (fun _ hx => pow_ne_zero _ (w.u.dp hx).ne')).sub
      (w.v.cont.1.div (w.v.cont.2.pow 2) (fun _ hx => pow_ne_zero _ (w.v.dp hx).ne'))
  have hd : StrictAntiOn w.weighted (Icc x h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hx.1))
    rw [interior_Icc]
    intro t ht
    have hy : t ∈ Icc 0 h := ⟨hx.1.trans ht.1.le,ht.2.le⟩
    have hp := w.u.dp hy
    have hn := w.v.dp hy
    have hh : w.t t < 0 := by
      rcases le_total t L with he | he
      · exact (w.falling hx ⟨hy.1,he⟩ ht.1).trans_eq hz
      exact (w.rising ⟨he,ht.2.le⟩ (right_mem_Icc.mpr w.edge.2) ht.2).trans_eq w.finish
    have hv := Real.exp_lt_exp.mpr hh
    rw [w.exp hy,Real.exp_zero,div_lt_one hn] at hv
    rw [(w.weight ⟨hy.1,ht.2⟩).deriv]
    exact mul_neg_of_neg_of_pos (w.force _ hy) (sub_pos.mpr
      (one_div_lt_one_div_of_lt (sq_pos_of_pos hp) (by nlinarith only [hp,hn,hv])))
  have hx' : x ∈ Icc 0 h := ⟨hx.1,ht.le⟩
  have he := congrArg Real.exp hz
  rw [w.exp hx',Real.exp_zero,div_eq_one_iff_eq (w.v.dp hx').ne'] at he
  have hy := hd (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  rw [weighted,weighted,w.u.last,w.v.last,zero_div,zero_div,sub_self,he,←sub_div] at hy
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos (w.v.dp hx'))).mp hy

theorem levels (hp : 0 < w.t 0) :
    ∃ x ∈ Ioc 0 L, ∃ c ∈ Icc x L, w.t x = 0 ∧ w.loss c = 0 := by
  rcases w.edge.2.lt_or_eq with ht | he
  swap
  · exact ⟨h,⟨w.pos,he.ge⟩,h,⟨le_rfl,he.ge⟩,w.finish,w.loss_end⟩
  have hz := (w.rising (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht).trans_eq w.finish
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' w.knot.le (w.cont.mono (Icc_subset_Icc_right ht.le)) ⟨hz.le,hp.le⟩
  have hl := hx.1.lt_of_ne (fun h => hp.ne' (h ▸ he))
  have hs := w.balance hx he (hx.2.trans_lt ht)
  have hv := (w.ascending (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht).trans_eq w.loss_end
  obtain ⟨y,hy,hf⟩ := intermediate_value_Icc' hx.2 (w.ldc.mono (Icc_subset_Icc hx.1 ht.le)) ⟨hv.le,hs.le⟩
  exact ⟨x,⟨hl,hx.2⟩,y,hy,he,hf⟩

include w in
theorem equal_speeds (he : M E = N E) : deriv M E < deriv N E := by
  have ht : w.t 0 < 0 := by
    by_contra! hn
    have hz : w.loss 0 = 0 := by rw [loss,w.u.first,w.v.first,he,sub_self]
    rcases hn.eq_or_lt with h₀ | hp
    · exact (w.balance (left_mem_Icc.mpr w.knot.le) h₀.symm w.pos).ne' hz
    obtain ⟨x,hx,y,hy,_,he⟩ := w.levels hp
    have h := hx.1.trans_le hy.1
    have hf := w.descending (left_mem_Icc.mpr w.knot.le) ⟨h.le,hy.2⟩ h
    rw [he,hz] at hf
    exact hf.false
  have hm := Real.exp_lt_exp.mpr ht
  have h := left_mem_Icc.mpr w.pos.le
  rw [w.exp h,Real.exp_zero,div_lt_one (w.v.dp h),w.u.jets.1,w.v.jets.1] at hm
  exact hm

def z (x : ℝ) := Response.z (speed (w.u.y x)) (speed (w.v.y x))
def diff (x : ℝ) := w.u.k x-w.v.k x
def T := paste l (fun x => one w.u.g w.v.g (E,x)) (fun x => one w.f w.g (E,x))
def normalize (x : ℝ) := w.diff x*(Real.exp (w.t x/2)*(2*w.loss x)/w.u.d x)

theorem tail_time (hx : x ∈ Ico l h) : w.t x = remaining w.f w.g (E,x) := by
  have hh : x ∈ Ico 0 h := ⟨(w.u.mid.1.trans_le hx.1).le,hx.2⟩
  rw [t,remaining,(w.u.tail _ hh).2,(w.v.tail _ hh).2,(w.u.right hx.1).2.1,(w.v.right hx.1).2.1]

theorem head_time (hx : x ≤ l) : w.t x = remaining w.u.g w.v.g (E,x) := by
  rw [t,remaining,(w.u.left hx).2.1,(w.v.left hx).2.1]

theorem tailT (hx : x ∈ Ico l h) : one w.f w.g (E,x) = w.normalize x := by
  have hh : x ∈ Ico 0 h := ⟨(w.u.mid.1.trans_le hx.1).le,hx.2⟩
  rw [normalize,diff,loss,one,scale,w.tail_time hx,
    (w.u.right hx.1).1,(w.v.right hx.1).1,(w.u.right hx.1).2.2,(w.v.right hx.1).2.2,
    (w.u.right hx.1).2.1,(w.u.tail _ hh).2]

theorem headT (hx : x ≤ l) : one w.u.g w.v.g (E,x) = w.normalize x := by
  rw [normalize,diff,loss,one,scale,w.head_time hx,
    (w.u.left hx).1,(w.v.left hx).1,(w.u.left hx).2.2,(w.v.left hx).2.2,(w.u.left hx).2.1]

theorem T_join : one w.u.g w.v.g (E,l) = one w.f w.g (E,l) :=
  (w.headT le_rfl).trans (w.tailT ⟨le_rfl,w.u.mid.2⟩).symm

theorem T_norm (hx : x ∈ Ico 0 h) : w.T x = w.normalize x := by
  rcases le_total x l with hp | hp
  · exact (paste.left hp w.T_join).trans (w.headT hp)
  exact (paste.right hp).trans (w.tailT ⟨hp,hx.2⟩)

theorem T_rate (hx : x ∈ Ico 0 h) (hl : 0 < w.loss x) :
    HasDerivAt w.T ((w.T x/(2*w.z x)-Response.B (w.t x) (w.z x))*w.rate x) x := by
  have hh : w.v.y x < w.u.y x := sub_pos.mp hl
  apply paste.deriv w.T_join
  · intro hy
    have ht := w.u.front _ ⟨hx.1,hy⟩
    have hu := w.v.front _ ⟨hx.1,hy⟩
    rw [(w.u.left hy).1,(w.v.left hy).1] at hh
    have hs : Branches w.u.g w.v.g a c (E,x) := ⟨ht.1,hu.1,ht.2,hu.2,hh⟩
    rw [T,paste.left hy w.T_join,w.head_time hy,z,rate,(w.u.left hy).1,(w.v.left hy).1]
    exact hs.first
  intro hy
  have ht := w.u.tail _ hx
  have hu := w.v.tail _ hx
  rw [(w.u.right hy).1,(w.v.right hy).1] at hh
  have hs : Branches w.f w.g a b (E,x) := ⟨ht.1,hu.1,ht.2.symm ▸ w.u.positive _ (Ico_subset_Icc_self hx),
    hu.2.symm ▸ w.v.positive _ (Ico_subset_Icc_self hx),hh⟩
  rw [T,paste.right hy,w.tail_time ⟨hy,hx.2⟩,z,rate,(w.u.right hy).1,(w.v.right hy).1]
  exact hs.first

theorem diff_inc (hy : ∀ x ∈ Ico l L, A w.f (E,x)-A w.g (E,x) < 0) (hx : x ∈ Ico 0 L) :
    w.diff x < 0 := by
  have ht (x : ℝ) (hx : x ∈ Ico l L) : w.diff x < 0 := by
    rw [diff,(w.u.right hx.1).2.2,(w.v.right hx.1).2.2]
    exact hy _ hx
  rcases le_or_gt l x with he | he
  · exact ht x ⟨he,hx.2⟩
  apply lt_trans _ (ht _ (left_mem_Ico.mpr w.edge.1))
  have hd (t : ℝ) (ht : t ∈ Icc x l) :=
    (w.u.kd ⟨hx.1.trans ht.1,ht.2.trans_lt w.u.mid.2⟩).sub (w.v.kd ⟨hx.1.trans ht.1,ht.2.trans_lt w.u.mid.2⟩)
  apply Excursion.rises he (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  have hs : t ∈ Ico 0 h := ⟨hx.1.trans ht.1.le,ht.2.trans w.u.mid.2⟩
  have ha := w.before _ ⟨hx.1.trans_lt ht.1,ht.2.trans w.edge.1⟩
  have h₁ := w.u.dp (Ico_subset_Icc_self hs)
  have h₂ := w.v.dp (Ico_subset_Icc_self hs)
  have h₃ := speed_pos (w.u.pos hs)
  have h₄ := speed_pos (w.v.pos hs)
  change 0 < deriv (w.u.k-w.v.k) t
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv,Pi.neg_apply,neg_neg,neg_mul,neg_div,sub_neg_eq_add]
  positivity

theorem diff_start : w.diff 0 = iteratedDeriv 2 M E/deriv M E-iteratedDeriv 2 N E/deriv N E := by
  rw [diff,w.u.jets.2,w.v.jets.2]

/-- Signed passages have negative variation up to the damping
zero. Ordinary passages inherit the unmodified regular turn. -/
def Initial : Prop :=
  (∀ x ∈ Ico l L, A w.f (E,x)-A w.g (E,x) < 0) ∨
  (L = h ∧ ∃ (r : ℝ) (q : Order.Varying r), 0 < r ∧
    ∀ x ∈ Ico l h, q.z (w.t x) = w.z x ∧ q.T (w.t x) = w.T x)

end Splice
end
end FourCycles.Shooting
