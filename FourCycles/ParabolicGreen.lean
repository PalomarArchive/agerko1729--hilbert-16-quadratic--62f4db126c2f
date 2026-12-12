module

public import FourCycles.ParabolicDiagonal

@[expose] public section

/-!
# The Green primitives and their variations

The minimum of the two positive speed columns changes branches
at the turn. The sum of their parameter variations controls a
positive multiple of its weighted primitive.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {s : ℝ}

theorem gain {s t : ℝ} {a : ℝ → ℝ} (h : s<t) (hc : ContinuousOn a (Icc s t))
    (hd : ∀ x ∈ Ioo s t, 0 < deriv a x) : a s < a t :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hc (by rwa [interior_Icc])
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h

theorem compare {s t : ℝ} {a b : ℝ → ℝ} (h : s<t)
    (ha : ∀ x ∈ Icc s t, DifferentiableAt ℝ a x) (hb : ∀ x ∈ Icc s t, DifferentiableAt ℝ b x)
    (hd : ∀ x ∈ Ioo s t, deriv a x < deriv b x) : a t-a s < b t-b s := by
  have hi := gain (a := b-a) h (fun s hs => ((hb _ hs).sub (ha _ hs)).continuousAt.continuousWithinAt)
    (fun x hx => by rw [deriv_sub (hb _ (Ioo_subset_Icc_self hx)) (ha _ (Ioo_subset_Icc_self hx))]
                    exact sub_pos.mpr (hd _ hx))
  simp only [Pi.sub_apply] at hi
  linarith only [hi]

namespace Good
variable (h : Good u)
include h

theorem speed_sign (hs : s ∈ Icc 0 u.1) :
    (s < -center u → 0 < speed (s,u)) ∧ (-center u < s → speed (s,u) < 0) := by
  have he := branch_of_existing (t := center u+s) (k := u.2) (h.yes hs).2.2 h.1.2
  exact ⟨fun hi => mul_pos h.2.2 (he.active.positive (by linarith only [hi])),
    fun hi => mul_neg_of_pos_of_neg h.2.2 (he.active.negative (by linarith only [hi]))⟩

theorem vary_primitive {F c : Fun} (hs : s ∈ Icc 0 u.1) (w : Data)
    (hf : ContDiffAt ℝ ω F (s,u)) (hc : ContDiffAt ℝ ω c (s,u))
    (hd : ∀ {a}, Valid a → 0 < a.2.2.2 → HasDerivAt (eval F a.2) (g a*c a) a.1) :
    HasDerivAt (eval (δ w F) u) (δ w g (s,u)*c (s,u)+g (s,u)*δ w c (s,u)) s := by
  have hp := h.yes hs
  have ha : ∀ᶠ p : Phase in 𝓝 (s,u), 0 < p.2.2.2 :=
    continuousAt_const.eventually_lt continuousAt_snd.snd.snd h.2.2
  have he := mixed (g := fun p => g p*c p) w hf ((hp.near.and ha).mono fun _ h => hd h.1 h.2)
  have hr := (diff (hp.g_s.mul hc) w).unique ((diff hp.g_s w).mul (diff hc w))
  simp only [move_start] at hr
  rwa [hr] at he

theorem varyH (hs : s ∈ Icc 0 u.1) (w : Data) :
    HasDerivAt (eval (δ w Hs) u) (δ w g (s,u)*m (s,u)+g (s,u)*δ w m (s,u)) s :=
  h.vary_primitive hs w ((h.yes hs).H_s h.2.2.ne') (h.yes hs).m_s fun h hp => h.H_rate hp.ne'

theorem varyK (hs : s ∈ Icc 0 u.1) (w : Data) :
    HasDerivAt (eval (δ w Ks) u) (δ w g (s,u)*l (s,u)+g (s,u)*δ w l (s,u)) s :=
  h.vary_primitive hs w ((h.yes hs).K_s h.2.2) (h.yes hs).l_s fun h hp => h.K_rate hp

theorem vary_estimate (hw : Rising u w) (hs : s ∈ Ioo 0 u.1) :
    J₀ u w s*(g (s,u)*l (s,u)) < deriv (eval (δ w Ks) u) s ∧
    (J u w-J₀ u w s)*(g (s,u)*m (s,u)) < deriv (eval (δ w Hs) u) s := by
  have he := Ioo_subset_Icc_self hs
  rw [(h.varyK he w).deriv,(h.varyH he w).deriv]
  have hl := mul_lt_mul_of_pos_left (h.left_estimate hw hs) (h.gpos hs)
  have hr := mul_lt_mul_of_pos_left (h.right_estimate hw hs) (h.gpos hs)
  have hd := h.diagonal hw hs
  constructor
  · nlinarith only [hl,mul_pos hd (h.pair hs).1]
  · nlinarith only [hr,mul_pos hd (h.pair hs).2]

theorem JK (hw : Rising u w) (hs : s ∈ Ioo 0 u.1) : 0 < J₀ u w s ∧ J₀ u w s < J u w := by
  have hm := h.J_mono hw
  have hs' := Ioo_subset_Icc_self hs
  exact ⟨(h.J₀_start hw.1).symm.trans_lt (hm (left_mem_Icc.mpr h.Tpos.le) hs' hs.1),
    hm hs' (right_mem_Icc.mpr h.Tpos.le) hs.2⟩

theorem growK (hw : Rising u w) : 0 < vary K w u := by
  rw [h.K_diff hw.1,sub_pos]
  apply gain (a := eval (δ w Ks) u) h.Tpos (fun _ hs => (h.varyK hs w).continuousAt.continuousWithinAt)
  intro s hs
  exact (mul_pos (h.JK hw hs).1 (mul_pos (h.gpos hs) (h.pair hs).1)).trans (h.vary_estimate hw hs).1

theorem growH (hw : Rising u w) : 0 < vary H w u := by
  rw [h.H_diff hw.1,sub_pos]
  apply gain (a := eval (δ w Hs) u) h.Tpos (fun _ hs => (h.varyH hs w).continuousAt.continuousWithinAt)
  intro s hs
  exact (mul_pos (sub_pos.mpr (h.JK hw hs).2) (mul_pos (h.gpos hs) (h.pair hs).2)).trans
    (h.vary_estimate hw hs).2

theorem impulse_sum (hw : Rising u w) :
    J u w*(potential (-center u,u)-X u) < P u * vary K w u + N u * vary H w u := by
  let mid := -center u
  let v := fun s => P u*δ w Ks (s,u)+N u*δ w Hs (s,u)
  have hd (s) (hs : s ∈ Icc 0 u.1) : HasDerivAt v
      (P u*deriv (eval (δ w Ks) u) s+N u*deriv (eval (δ w Hs) u) s) s :=
    ((h.varyK hs w).differentiableAt.hasDerivAt.const_mul (P u)).add
      ((h.varyH hs w).differentiableAt.hasDerivAt.const_mul (N u))
  have hi (s : ℝ) (hs : s ∈ Ioo 0 u.1) :
      J₀ u w s*(P u*g (s,u)*l (s,u))+(J u w-J₀ u w s)*(N u*g (s,u)*m (s,u)) < deriv v s := by
    rw [(hd _ (Ioo_subset_Icc_self hs)).deriv]
    obtain ⟨hl,hr⟩ := h.vary_estimate hw hs
    nlinarith only [mul_lt_mul_of_pos_left hl h.Ppos,mul_lt_mul_of_pos_left hr h.Npos]
  let a := fun s => J u w*N u*Hs (s,u)
  let b := fun s => J u w*P u*Ks (s,u)
  have hl : a mid-a 0 < v mid-v 0 := by
    have hv (s) (hs : s ∈ Icc 0 mid) : s ∈ Icc 0 u.1 := ⟨hs.1,hs.2.trans h.mid.2.le⟩
    have ha (s) (hs : s ∈ Icc 0 mid) := (h.Hrate (hv _ hs)).const_mul (J u w*N u)
    apply compare h.mid.1 (fun _ hs => (ha _ hs).differentiableAt)
      (fun _ hs => (hd _ (hv _ hs)).differentiableAt)
    intro s hs
    have ht : s ∈ Ioo 0 u.1 := ⟨hs.1,hs.2.trans h.mid.2⟩
    have he := (h.speed_sign (Ioo_subset_Icc_self ht)).1 hs.2
    rw [(h.yes (Ioo_subset_Icc_self ht)).decomp] at he
    rw [(ha _ (Ioo_subset_Icc_self hs)).deriv]
    nlinarith only [hi _ ht,mul_pos he (mul_pos (h.JK hw ht).1 (h.gpos ht))]
  have hr : b u.1-b mid < v u.1-v mid := by
    have hv (s) (hs : s ∈ Icc mid u.1) : s ∈ Icc 0 u.1 := ⟨h.mid.1.le.trans hs.1,hs.2⟩
    have ha (s) (hs : s ∈ Icc mid u.1) := (h.Krate (hv _ hs)).const_mul (J u w*P u)
    apply compare h.mid.2 (fun _ hs => (ha _ hs).differentiableAt)
      (fun _ hs => (hd _ (hv _ hs)).differentiableAt)
    intro s hs
    have ht : s ∈ Ioo 0 u.1 := ⟨h.mid.1.trans hs.1,hs.2⟩
    have he := (h.speed_sign (Ioo_subset_Icc_self ht)).2 hs.1
    rw [(h.yes (Ioo_subset_Icc_self ht)).decomp] at he
    rw [(ha _ (Ioo_subset_Icc_self hs)).deriv]
    nlinarith only [hi _ ht,mul_neg_of_neg_of_pos he (mul_pos (sub_pos.mpr (h.JK hw ht).2) (h.gpos ht))]
  rw [h.potential_gap,h.K_diff hw.1,h.H_diff hw.1]
  unfold a b v mid at *
  linarith only [hl,hr]

end Good

namespace Good
variable (h : Good u)
include h

theorem cross_sign {a b : ℝ} (ha : a ∈ Ioo 0 u.1) (hb : b ∈ Ioo 0 u.1) (hab : a < b) :
    m (a,u)*l (b,u) < m (b,u)*l (a,u) := by
  have hh (s) (hs : s ∈ Icc a b) := h.yes (s := s) ⟨ha.1.le.trans hs.1,hs.2.trans hb.2.le⟩
  have he (s) (hs : s ∈ Icc a b) := ((hh s hs).mx).div (hh s hs).lx
    (h.pair ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩).1.ne'
  apply (div_lt_div_iff₀ (h.pair ha).1 (h.pair hb).1).mp
  apply gain (a := eval m u / eval l u) hab (fun _ hs => (he _ hs).continuousAt.continuousWithinAt)
  intro s hs
  have hv := Ioo_subset_Icc_self hs
  have hi := (hh s hv).identity
  rw [(he s hv).deriv]
  have hr : 0 < d u*Real.exp s := mul_pos h.dpos (Real.exp_pos _)
  have hp : 0 < md (s,u)*l (s,u)-ld (s,u)*m (s,u) := pos_of_mul_pos_right (hi.symm ▸ zero_lt_one) hr.le
  exact div_pos (by simpa [mul_comm] using hp) (sq_pos_of_pos (h.pair ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩).1)

theorem envelope {a b c : ℝ → ℝ} (p : Law u a b c) (h₀ : a 0=0) (h₁ : a u.1=0)
    (hp : ∀ s ∈ Ioo 0 u.1, 0 < c s) (hs : s ∈ Ioo 0 u.1) :
    a s < b 0*d u*m (s,u) ∧ a s < -b u.1*d u*Real.exp u.1*l (s,u) := by
  let y := fun t => d u*(m (s,u)*bracket a b (eval l u) (eval ld u) t -
    l (s,u)*bracket a b (eval m u) (eval md u) t)
  have hd (t) (ht : t ∈ Icc 0 u.1) : HasDerivAt y
      (d u*Real.exp t*c t*(m (s,u)*l (t,u)-m (t,u)*l (s,u))) t := by
    convert! (((p.green h.left ht).const_mul (m (s,u))).sub
      ((p.green h.right ht).const_mul (l (s,u)))).const_mul (d u) using 1
    simp only [eval,Pi.zero_apply]
    ring
  have hc : ContinuousOn y (Icc 0 u.1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ha : y 0 < y s := by
    apply gain hs.1 (hc.mono (Icc_subset_Icc_right hs.2.le))
    intro t ht
    have hi : t ∈ Ioo 0 u.1 := ⟨ht.1,ht.2.trans hs.2⟩
    rw [(hd t (Ioo_subset_Icc_self hi)).deriv]
    exact mul_pos (mul_pos (mul_pos h.dpos (Real.exp_pos _)) (hp _ hi)) (sub_pos.mpr (h.cross_sign hi hs ht.2))
  have hb : y u.1 < y s := by
    have he : StrictAntiOn y (Icc s u.1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left hs.1.le))
      rw [interior_Icc]
      intro t ht
      have hi : t ∈ Ioo 0 u.1 := ⟨hs.1.trans ht.1,ht.2⟩
      rw [(hd t (Ioo_subset_Icc_self hi)).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos (mul_pos h.dpos (Real.exp_pos _)) (hp _ hi))
        (sub_neg.mpr (h.cross_sign hs hi ht.1))
    exact he (left_mem_Icc.mpr hs.2.le) (right_mem_Icc.mpr hs.2.le) hs.2
  have hval : y s = -a s := by
    unfold y bracket eval
    linear_combination -a s * (h.yes (Ioo_subset_Icc_self hs)).identity
  rw [hval] at ha hb
  simp only [y,bracket,eval,h₀,h₁,h.right0,h.right1,h.left0,h.left1,Real.exp_zero] at ha hb
  constructor <;> linarith only [ha,hb]

theorem inward {a b c : ℝ → ℝ} (p : Law u a b c) (h₀ : a 0=0) (h₁ : a u.1=0)
    (hp : ∀ s ∈ Ioo 0 u.1, 0 < c s) : 0 < b 0 ∧ b u.1 < 0 := by
  have ha := p.pos h h₀.ge h₁.ge hp h.mid
  obtain ⟨hL,hR⟩ := h.envelope p h₀ h₁ hp h.mid
  have hd := h.dpos
  obtain ⟨hl,hr⟩ := h.pair h.mid
  exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_left (ha.trans hL) hr.le) hd.le,
    neg_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left (pos_of_mul_pos_left (ha.trans hR) hl.le)
      (Real.exp_pos _).le) hd.le)⟩

end Good

end
end FourCycles.Quarter.Parabolic.Dirichlet
