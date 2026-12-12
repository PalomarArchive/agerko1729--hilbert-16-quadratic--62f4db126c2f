module

public import FourCycles.ParabolicJacobi

@[expose] public section

/-!
# Maximum principle and Green identities

The interior parameter domain gives a strictly positive
potential after conjugation. The differential identities
are applied on the full closed elapsed-time interval.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff Interval

noncomputable section

abbrev eval (f : Fun) (u : Data) (s : ℝ) := f (s,u)

variable {u : Data} {a : Phase} {t s : ℝ}

structure Law (u : Data) (a b c : ℝ → ℝ) : Prop where
  x : ∀ s ∈ Icc 0 u.1, HasDerivAt a (b s) s
  v : ∀ s ∈ Icc 0 u.1, HasDerivAt b (-b s-point (s,u)*a s-c s) s

theorem Good.left (h : Good u) : Law u (eval l u) (eval ld u) 0 :=
  ⟨fun _ hs => (h.yes hs).lx,fun s hs => by simpa only [Pi.zero_apply,sub_zero] using (h.yes hs).lv⟩
theorem Good.right (h : Good u) : Law u (eval m u) (eval md u) 0 :=
  ⟨fun _ hs => (h.yes hs).mx,fun s hs => by simpa only [Pi.zero_apply,sub_zero] using (h.yes hs).mv⟩

def turn (a : ℝ → ℝ) (s : ℝ) := Real.exp (s/2)*a s
def turnD (a b : ℝ → ℝ) (s : ℝ) := Real.exp (s/2)*(b s+a s/2)
def bracket (a b y z : ℝ → ℝ) (s : ℝ) := Real.exp s*(a s*z s-b s*y s)

theorem min_rate {a b : ℝ → ℝ} {c : ℝ} (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (b s) s)
    (hs : s ∈ Ioo 0 t) (hv : HasDerivAt b c s) (hm : IsMinOn a (Icc 0 t) s) : 0 ≤ c := by
  by_contra! hn
  have hd := (hm.isLocalMin (Icc_mem_nhds hs.1 hs.2)).hasDerivAt_eq_zero (ha _ (Ioo_subset_Icc_self hs))
  have hi := eventually_nhdsWithin_sign_eq_of_deriv_neg (hv.deriv.symm ▸ hn) hd
  have hh : ∀ᶠ x in 𝓝[>] s, b x < 0 := by
    filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x h hx
    rwa [sign_neg (sub_neg.mpr (show s < x from hx)),sign_eq_neg_one_iff] at h
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  let w := min r t
  have hw := lt_min hr hs.2
  have hp := min_le_right r t
  have he : StrictAntiOn a (Icc s w) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ h => (ha _ ⟨hs.1.le.trans h.1,h.2.trans hp⟩).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro x hx
    rw [(ha x ⟨(hs.1.trans hx.1).le,hx.2.le.trans hp⟩).deriv]
    exact hh ⟨hx.1,hx.2.trans_le (min_le_left _ _)⟩
  exact (he ⟨le_rfl,hw.le⟩ ⟨hw.le,le_rfl⟩ hw).not_ge (hm ⟨(hs.1.trans hw).le,hp⟩)

namespace Law

variable {a b c y z f : ℝ → ℝ}
variable (p : Law u a b c)
include p

theorem cont : ContinuousOn a (Icc 0 u.1) := fun s hs => (p.x s hs).continuousAt.continuousWithinAt
theorem contD : ContinuousOn b (Icc 0 u.1) := fun s hs => (p.v s hs).continuousAt.continuousWithinAt

theorem first (s : ℝ) (hs : s ∈ Icc 0 u.1) : HasDerivAt (turn a) (turnD a b s) s := by
  convert! (((hasDerivAt_id' s).div_const 2).exp).mul (p.x s hs) using 1
  unfold turnD
  ring

theorem second (s : ℝ) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (turnD a b) ((1/4-point (s,u))*turn a s - turn c s) s := by
  convert! (((hasDerivAt_id' s).div_const 2).exp).mul ((p.v s hs).add ((p.x s hs).div_const 2)) using 1
  simp only [turn,Pi.add_apply]
  ring

theorem green (q : Law u y z f) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (bracket a b y z) (Real.exp s*(c s*y s-a s*f s)) s := by
  convert! (Real.hasDerivAt_exp s).mul (((p.x _ hs).mul (q.v _ hs)).sub ((p.v _ hs).mul (q.x _ hs))) using 1
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

theorem nonneg (h : Good u) (hl : 0 ≤ a 0) (hr : 0 ≤ a u.1) (hf : ∀ s ∈ Ioo 0 u.1, 0 ≤ c s)
    (hs : s ∈ Icc 0 u.1) : 0 ≤ a s := by
  by_contra! hn
  have hc : ContinuousOn (turn a) (Icc 0 u.1) := fun t ht => (p.first _ ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨_,hs⟩ hc
  have hp : turn a t < 0 := (hm hs).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hn)
  have hi : t ∈ Ioo 0 u.1 := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · intro he; rw [←he] at hp; exact hp.not_ge (mul_nonneg (Real.exp_pos _).le hl)
    · intro he; rw [he] at hp; exact hp.not_ge (mul_nonneg (Real.exp_pos _).le hr)
  have he := min_rate p.first hi (p.second t ht) hm
  exact (sub_neg.mpr ((mul_neg_of_pos_of_neg (h.qpos ht) hp).trans_le
    (mul_nonneg (Real.exp_pos _).le (hf _ hi)))).not_ge he

theorem pos (h : Good u) (hl : 0 ≤ a 0) (hr : 0 ≤ a u.1) (hf : ∀ s ∈ Ioo 0 u.1, 0 < c s)
    (hs : s ∈ Ioo 0 u.1) : 0 < a s := by
  have hh := fun t ht => p.nonneg h hl hr (fun _ h => (hf _ h).le) (s := t) ht
  have ht := Ioo_subset_Icc_self hs
  refine lt_of_le_of_ne (hh s ht) ?_
  intro he
  have hm : IsMinOn a (Icc 0 u.1) s := fun _ hx => he.symm.trans_le (hh _ hx)
  have hb := (hm.isLocalMin (Icc_mem_nhds hs.1 hs.2)).hasDerivAt_eq_zero (p.x _ ht)
  have hd := min_rate p.x hs (p.v _ ht) hm
  rw [←he,hb,mul_zero] at hd
  linarith only [hd,hf _ hs]

theorem difference (q : Law u y z f) : Law u (a-y) (b-z) (c-f) := by
  refine ⟨fun s hs => (p.x s hs).sub (q.x s hs),?_⟩
  intro s hs
  convert! (p.v s hs).sub (q.v s hs) using 1
  simp only [Pi.sub_apply]
  ring

theorem scale (K : ℝ) : Law u (fun s => K*a s) (fun s => K*b s) (fun s => K*c s) := by
  refine ⟨fun _ h => (p.x _ h).const_mul K,?_⟩
  intro s h
  convert! (p.v s h).const_mul K using 1
  ring

theorem equal (q : Law u y z f) (h : Good u) (hl : a 0 = y 0) (hr : a u.1 = y u.1)
    (he : EqOn c f (Ioo 0 u.1)) (hs : s ∈ Icc 0 u.1) : a s = y s := by
  have ha := (p.difference q).nonneg h (by simp [hl]) (by simp [hr]) (fun t ht => by simp [he ht]) hs
  have hb := (q.difference p).nonneg h (by simp [hl]) (by simp [hr]) (fun t ht => by simp [he ht]) hs
  exact le_antisymm (sub_nonneg.mp hb) (sub_nonneg.mp ha)

end Law

theorem rising {t : ℝ} {y : ℝ → ℝ} (hc : ContinuousOn y (Icc 0 t))
    (h : ∀ s ∈ Ioo 0 t, 0 < deriv y s) : StrictMonoOn y (Icc 0 t) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by rwa [interior_Icc])

theorem rising' {t : ℝ} {y z : ℝ → ℝ} (hd : ∀ s ∈ Icc 0 t, HasDerivAt y (z s) s)
    (hz : ∀ s ∈ Ioo 0 t, 0 ≤ z s) : MonotoneOn y (Icc 0 t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro s hs
  rw [(hd s (Ioo_subset_Icc_self hs)).deriv]
  exact hz s hs

theorem Law.up {a b : ℝ → ℝ} (p : Law u a b 0) (h : Good u) (hl : 0 ≤ a 0) (hr : 0 ≤ a u.1) :
    MonotoneOn (turnD a b) (Icc 0 u.1) := by
  apply rising' p.second
  intro s hs
  have ht := Ioo_subset_Icc_self hs
  have he := p.nonneg h hl hr (fun _ _ => le_rfl) ht
  simpa [turn] using mul_nonneg (h.qpos ht).le (mul_nonneg (Real.exp_pos (s/2)).le he)

namespace Good
variable (h : Good u)
include h

theorem down (hs : s ∈ Icc 0 u.1) : ld (s,u)+l (s,u)/2 < 0 := by
  have hm := h.left.up h (by rw [eval,h.left0]; norm_num) (by rw [eval,h.left1])
  have he := hm hs (right_mem_Icc.mpr h.Tpos.le) hs.2
  have hp : turnD (eval l u) (eval ld u) u.1 < 0 := by
    rw [turnD,eval,eval,h.left1,h.dl,zero_div,add_zero]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) h.dpos)
  exact neg_of_mul_neg_right (he.trans_lt hp) (Real.exp_pos _).le

theorem up (hs : s ∈ Icc 0 u.1) : 0 < md (s,u)+m (s,u)/2 := by
  have hm := h.right.up h (by rw [eval,h.right0]) (by rw [eval,h.right1]; norm_num)
  have he := hm (left_mem_Icc.mpr h.Tpos.le) hs hs.1
  have hp : 0 < turnD (eval m u) (eval md u) 0 := by
    rw [turnD,eval,eval,h.right0,h.dm,zero_div,add_zero]
    exact mul_pos (Real.exp_pos _) (one_div_pos.mpr h.dpos)
  exact pos_of_mul_pos_right (hp.trans_le he) (Real.exp_pos _).le

theorem left_pos (hs : s ∈ Ico 0 u.1) : 0 < l (s,u) := by
  have hd := h.left.first
  have hm : StrictAntiOn (turn (eval l u)) (Icc 0 u.1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (h.down (interior_subset ht))
  have hp := hm (Ico_subset_Icc_self hs) (right_mem_Icc.mpr h.Tpos.le) hs.2
  simp only [turn,eval,h.left1,mul_zero] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem right_pos (hs : s ∈ Ioc 0 u.1) : 0 < m (s,u) := by
  have hd := h.right.first
  have hm : StrictMonoOn (turn (eval m u)) (Icc 0 u.1) := by
    apply rising (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact mul_pos (Real.exp_pos _) (h.up (Ioo_subset_Icc_self ht))
  have hp := hm (left_mem_Icc.mpr h.Tpos.le) (Ioc_subset_Icc_self hs) hs.1
  simp only [turn,eval,h.right0,mul_zero] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem pair (hs : s ∈ Ioo 0 u.1) : 0 < l (s,u) ∧ 0 < m (s,u) :=
  ⟨h.left_pos ⟨hs.1.le,hs.2⟩,h.right_pos ⟨hs.1,hs.2.le⟩⟩

theorem gpos (hs : s ∈ Ioo 0 u.1) : 0 < g (s,u) :=
  mul_pos (mul_pos (mul_pos h.dpos (Real.exp_pos _)) (h.pair hs).1) (h.pair hs).2

end Good

end
end FourCycles.Quarter.Parabolic.Dirichlet
