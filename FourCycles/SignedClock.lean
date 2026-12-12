module

public import FourCycles.SlopeDuration

@[expose] public section

/-!
# The zero of signed partial duration

When an interior excursion crosses a second damping root, the two
energy variations compare in reverse order on the segment of negative
remaining time. Dividing each energy by its own squared variation
cancels the damping term in the differential equation. This gives
strict velocity order at zero remaining time without moving the cut.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section

abbrev Trial (M τ : ℝ → ℝ) (E : ℝ) := Traversal M τ E (fun _ => True)

variable {M τ : ℝ → ℝ} {E x l : ℝ}

namespace Trial
variable (v : Trial M τ E)

structure Fold (l : ℝ) : Prop where
  pos : 0 < l
  end_le : l ≤ v.h
  root : v.a l = 0
  simple_root : deriv v.a l < 0
  before : ∀ x ∈ Ioo 0 l, 0 < v.a x
  after : ∀ x ∈ Ioo l v.h, v.a x < 0
  slope : ∀ x ∈ Ioo l v.h, discriminant v.a v.b x < 0
  force : ∀ x ∈ Icc 0 v.h, v.b x < 0
  stop : DX v.Y (E,v.out v.h) = 0
  simple : DX v.V (E,v.out v.h) ≠ 0

theorem finish : v.t v.h = 0 := by simp [Traversal.t, Traversal.U, Traversal.R, v.turn]

theorem t_eq (hx : x ∈ Ico 0 v.h) : v.t x = remaining v.f v.g (E,x) := by
  rw [Traversal.t, remaining, (v.left hx).2, (v.right hx).2]

theorem start : v.t 0 = τ E := by
  have hz := left_mem_Ico.mpr v.pos
  rw [t_eq v hz,remaining,(jets (v.left hz).1.smooth v.initial).1,
    (jets (v.right hz).1.smooth v.final).1,deriv_id,v.multiplier.eq_of_nhds]
  simp [Real.exp_neg]

def rate (x : ℝ) := -v.a x*(1/speed v.f (E,x)+1/speed v.g (E,x))

theorem clock (hx : x ∈ Ioo 0 v.h) : HasDerivAt v.t (rate v x) x := by
  have hw := Ioo_subset_Ico_self hx
  have h₁ := (v.left hw).1
  have h₂ := (v.right hw).1
  obtain ⟨h₃,h₄⟩ := v.variations hw
  have hp := h₁.positive.ne'
  have hn := h₂.positive.ne'
  have he : HasDerivAt (fun y => remaining v.f v.g (E,y)) (rate v x) x := by
    apply ((h₁.label.fun_div h₂.label h₄.ne').log (div_ne_zero h₃.ne' h₄.ne')).congr_deriv
    simp only [Pi.neg_apply,rate]
    field_simp
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact t_eq v (Ioo_subset_Ico_self hy)

def gap (x : ℝ) := v.f (E,x)-v.g (E,x)
def weighted (x : ℝ) := v.f (E,x)/v.U x^2-v.g (E,x)/v.R x^2

theorem gap_eq (hx : x ∈ Ico 0 v.h) :
    HasDerivAt (gap v) (-v.a x*(speed v.f (E,x)+speed v.g (E,x))) x := by
  apply ((v.left hx).1.kinetic.sub (v.right hx).1.kinetic).congr_deriv
  simp only [Pi.neg_apply]; ring

theorem rest_f : v.f (E,v.h) = 0 := by
  rw [v.energy_f (right_mem_Icc.mpr v.pos.le),energy,v.rest]; norm_num

theorem rest_g : v.g (E,v.h) = 0 := by
  rw [v.energy_g (right_mem_Icc.mpr v.pos.le),← v.turn,energy,v.rest]; norm_num

private theorem normalized {f : Flight.Family} {a b : ℝ → ℝ} (h : Law f a b (E,x)) (hd : 0 < D f (E,x)) :
    HasDerivAt (fun y => f (E,y)/D f (E,y)^2) (b x/D f (E,x)^2) x := by
  have hp := h.positive.ne'
  apply (h.kinetic.fun_div (h.label.pow 2) (pow_ne_zero _ hd.ne')).congr_deriv
  simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  field_simp
  linear_combination a x * h.square

theorem weighted_eq (hx : x ∈ Ioo 0 v.h) :
    HasDerivAt (weighted v) (v.b x*(1/v.U x^2-1/v.R x^2)) x := by
  have hw := Ioo_subset_Ico_self hx
  have hd := (normalized (v.left hw).1 (v.variations hw).1).sub
    (normalized (v.right hw).1 (v.variations hw).2)
  have he : weighted v =ᶠ[𝓝 x]
      (fun y => v.f (E,y)/D v.f (E,y)^2) - (fun y => v.g (E,y)/D v.g (E,y)^2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [weighted,Pi.sub_apply,(v.left (Ioo_subset_Ico_self hy)).2,(v.right (Ioo_subset_Ico_self hy)).2]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [(v.left hw).2,(v.right hw).2]
  ring

namespace Fold
variable {v} (w : Fold v l)
include w

theorem labels (hx : x ∈ Icc 0 v.h) : 0 < v.U x ∧ 0 < v.R x := by
  rcases hx.2.lt_or_eq with hh | rfl
  · have hw : x ∈ Ico 0 v.h := ⟨hx.1,hh⟩
    rw [← (v.left hw).2,← (v.right hw).2]
    exact v.variations hw
  rcases w.end_le.lt_or_eq with h | rfl
  · exact v.turn_label w.pos.le h (.inr w.after)
  exact v.turn_label le_rfl v.pos (.inl w.before)

theorem cont : ContinuousOn v.t (Icc 0 v.h) :=
  (v.continuous_U.div v.continuous_R (fun _ hx => (w.labels hx).2.ne')).log
    (fun _ hx => (div_pos (w.labels hx).1 (w.labels hx).2).ne')

theorem falling : StrictAntiOn v.t (Icc 0 l) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (w.cont.mono (Icc_subset_Icc_right w.end_le))
  rw [interior_Icc]
  intro x hx
  have hh : x ∈ Ioo 0 v.h := ⟨hx.1,hx.2.trans_le w.end_le⟩
  rw [(clock v hh).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (w.before _ hx))
    (add_pos (one_div_pos.mpr (v.left (Ioo_subset_Ico_self hh)).1.positive)
      (one_div_pos.mpr (v.right (Ioo_subset_Ico_self hh)).1.positive))

theorem rising : StrictMonoOn v.t (Icc l v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (w.cont.mono (Icc_subset_Icc_left w.pos.le))
  rw [interior_Icc]
  intro x hx
  have hh : x ∈ Ioo 0 v.h := ⟨w.pos.trans hx.1,hx.2⟩
  rw [(clock v hh).deriv]
  exact mul_pos (neg_pos.mpr (w.after _ hx))
    (add_pos (one_div_pos.mpr (v.left (Ioo_subset_Ico_self hh)).1.positive)
      (one_div_pos.mpr (v.right (Ioo_subset_Ico_self hh)).1.positive))

theorem descending : StrictAntiOn (gap v) (Icc 0 l) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((v.energies.1.sub v.energies.2).mono (Icc_subset_Icc_right w.end_le))
  rw [interior_Icc]
  intro x hx
  have hh : x ∈ Ico 0 v.h := ⟨hx.1.le,hx.2.trans_le w.end_le⟩
  change deriv (gap v) x < 0
  rw [(gap_eq v hh).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (w.before _ hx))
    (add_pos (v.left hh).1.positive (v.right hh).1.positive)

theorem negative (hx : x ∈ Ico 0 l) : v.variation x < 0 := by
  rcases w.end_le.lt_or_eq with h | rfl
  swap
  · exact v.variation_touching w.before w.root w.stop w.simple _ hx
  have he := v.final_test (ε := -1) w.pos.le h w.root (w.force _ ⟨w.pos.le,h.le⟩)
    (w.force _ (right_mem_Icc.mpr v.pos.le))
    (by simpa only [neg_one_mul,neg_pos] using w.after) (by simpa only [neg_one_mul,neg_pos] using w.slope)
  have hr : v.variation x < v.variation l := by
    apply Excursion.rises hx.2
      (fun y hy => (v.variation_cont ⟨hx.1.trans hy.1,hy.2.trans_lt h⟩).continuousWithinAt)
    exact fun y hy => v.variation_rises ⟨hx.1.trans_lt hy.1,hy.2.trans h⟩ (w.before y ⟨hx.1.trans_lt hy.1,hy.2⟩)
  linarith only [he,hr]

theorem negative_time {s : ℝ} (hs : s ∈ Ioc 0 l) (hz : v.t s = 0) (hx : x ∈ Ioo s v.h) :
    v.t x < 0 := by
  rcases le_total x l with h | h
  · exact (w.falling (Ioc_subset_Icc_self hs) ⟨(hs.1.trans hx.1).le,h⟩ hx.1).trans_eq hz
  exact (w.rising ⟨h,hx.2.le⟩ (right_mem_Icc.mpr w.end_le) hx.2).trans_eq (finish v)

theorem speed_order {s : ℝ} (hs : s ∈ Ioc 0 l) (hz : v.t s = 0) (hh : s < v.h) :
    0 < gap v s := by
  have hc : ContinuousOn (weighted v) (Icc 0 v.h) :=
    (v.energies.1.div (v.continuous_U.pow 2) (fun _ hx => pow_ne_zero _ (w.labels hx).1.ne')).sub
      (v.energies.2.div (v.continuous_R.pow 2) (fun _ hx => pow_ne_zero _ (w.labels hx).2.ne'))
  have hd : StrictAntiOn (weighted v) (Icc s v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hs.1.le))
    rw [interior_Icc]
    intro t ht
    have h : t ∈ Ioo 0 v.h := ⟨hs.1.trans ht.1,ht.2⟩
    obtain ⟨hp,hn⟩ := w.labels (Ioo_subset_Icc_self h)
    have hlt := Real.exp_lt_exp.mpr (w.negative_time hs hz ht)
    rw [Traversal.t,Real.exp_log (div_pos hp hn),Real.exp_zero,div_lt_one hn] at hlt
    rw [(weighted_eq v h).deriv]
    exact mul_neg_of_neg_of_pos (w.force _ (Ioo_subset_Icc_self h)) (sub_pos.mpr
      (one_div_lt_one_div_of_lt (sq_pos_of_pos hp) (by nlinarith only [hp,hn,hlt])))
  obtain ⟨hp,hn⟩ := w.labels ⟨hs.1.le,hh.le⟩
  have he := congrArg Real.exp hz
  rw [Traversal.t,Real.exp_log (div_pos hp hn),Real.exp_zero,div_eq_one_iff_eq hn.ne'] at he
  have hy := hd (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh
  rw [weighted,weighted,rest_f,rest_g,zero_div,zero_div,sub_self,he,← sub_div] at hy
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hn)).mp hy

theorem middle (hd : 0 < τ E) :
    ∃ s ∈ Ioc 0 l, v.t s = 0 ∧ (s = v.h ∨ (s < l ∧ 0 < gap v s)) := by
  rcases w.end_le.lt_or_eq with h | rfl
  swap
  · exact ⟨v.h,⟨v.pos,le_rfl⟩,finish v,.inl rfl⟩
  have hz : v.t l < 0 :=
    (w.rising (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h).trans_eq (finish v)
  have hp : 0 < v.t 0 := (start v).symm ▸ hd
  obtain ⟨s,hs,ht⟩ := intermediate_value_Icc' w.pos.le
    (w.cont.mono (Icc_subset_Icc_right w.end_le)) ⟨hz.le,hp.le⟩
  have hk : 0 < s := lt_of_le_of_ne hs.1 (fun he => hp.ne' (he ▸ ht))
  have hl : s < l := lt_of_le_of_ne hs.2 (fun he => hz.ne (he ▸ ht))
  exact ⟨s,⟨hk,hl.le⟩,ht,.inr ⟨hl,w.speed_order ⟨hk,hl.le⟩ ht (hl.trans h)⟩⟩

end Fold
end Trial
end
end FourCycles.Response
