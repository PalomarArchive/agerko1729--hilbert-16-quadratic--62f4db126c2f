module

public import FourCycles.CutComparison
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# The two individual branch clocks at a last equality (§6)

The incoming clocks differ by strictly less than the negative
logarithm of the common speed ratio. This comparison uses the
logarithmic derivative of the kinetic loss.
-/

namespace FourCycles.Excursion.TimedFlight
open Set Filter DoubleParams
open scoped Topology
noncomputable section
variable {r t : ℝ} (u : TimedFlight r)

def timeN := u.v.n.clock ∘ u.x

theorem contN : ContinuousOn u.timeN (Ioc 0 r) := u.v.n.ctime.comp u.cont u.closed

theorem endN : u.timeN r = 0 := by rw [timeN,Function.comp_apply,u.endpoint,u.v.n_zero]

theorem dN (ht : t ∈ Ioo 0 r) : HasDerivAt u.timeN (-(1+u.z t)/2) t := by
  refine ((u.v.n.time _ (u.inside ht)).comp t (u.xd ht)).congr_deriv ?_
  have h := Ioo_subset_Ioc_self ht
  have hn := (u.speeds h).1
  have hp := u.positive h
  change 1/u.n t*(-(u.p t*u.n t)/u.sum t) = _
  rw [(u.factors h).1]
  field_simp

def balance (t : ℝ) := Real.log (u.loss t) - 2*u.timeN t

theorem balance_c : ContinuousOn u.balance (Ioc 0 r) :=
  ((u.v.loss_cont.comp u.cont u.closed).log (fun _ ht => (u.lp ht).ne')).sub (continuousOn_const.mul u.contN)

theorem balance_d (ht : t ∈ Ioo 0 r) : HasDerivAt u.balance ((1+u.z t)^2/(2*u.z t)) t := by
  have hp := u.lp (Ioo_subset_Ioc_self ht)
  have hz := (u.bounds (Ioo_subset_Ioc_self ht)).1
  apply (((u.loss_d ht).log hp.ne').sub ((u.dN ht).const_mul 2)).congr_deriv
  field_simp
  ring

variable {e i : TimedFlight r}

theorem Last.clocks (h : Last e i t) (b : Pair e i) :
    e.timeN t < i.timeN t ∧ Real.log (e.ratio i t) < e.timeN t-i.timeN t := by
  have hc : Icc t r ⊆ Ioc 0 r := fun _ hs => ⟨h.ht.1.trans_le hs.1,hs.2⟩
  have ho : Ioo t r ⊆ Ioo 0 r := Ioo_subset_Ioo_left h.ht.1.le
  have he := rises h.ht.2 ((e.contN.sub i.contN).mono hc) (by
    intro x hx
    change 0 < deriv (e.timeN-i.timeN) x
    rw [((e.dN (ho hx)).sub (i.dN (ho hx))).deriv]
    linarith only [h.after _ hx])
  change e.timeN t-i.timeN t < e.timeN r-i.timeN r at he
  rw [e.endN,i.endN,sub_self,sub_neg] at he
  refine ⟨he,?_⟩
  have hs := rises h.ht.2 ((e.balance_c.sub i.balance_c).mono hc) (by
    intro x hx
    change 0 < deriv (e.balance-i.balance) x
    rw [((e.balance_d (ho hx)).sub (i.balance_d (ho hx))).deriv,sub_pos]
    have h₁ := e.bounds (Ioo_subset_Ioc_self (ho hx))
    have h₂ := i.bounds (Ioo_subset_Ioc_self (ho hx))
    rw [div_lt_div_iff₀ (mul_pos zero_lt_two h₂.1) (mul_pos zero_lt_two h₁.1)]
    have hv : e.z x*i.z x < 1 := (mul_lt_mul_of_pos_left h₂.2 h₁.1).trans_le (by simpa using h₁.2.le)
    linarith only [mul_pos (sub_pos.mpr (h.after x hx)) (sub_pos.mpr hv)])
  have hr : e.loss r = i.loss r := by
    change e.p r^2/2-e.n r^2/2 = i.p r^2/2-i.n r^2/2
    rw [b.p,b.n]
  change e.balance t-i.balance t < e.balance r-i.balance r at hs
  simp only [balance,e.endN,i.endN,hr,sub_self] at hs
  have hl := congrArg Real.log h.loss_normal
  rw [Real.log_div (e.lp (Ioo_subset_Ioc_self h.ht)).ne' (i.lp (Ioo_subset_Ioc_self h.ht)).ne',
    Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hs,hl]

theorem clock_inc : StrictMonoOn u.v.n.clock (Icc 0 u.v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) u.v.n.ctime
  rw [interior_Icc]
  intro x hx
  rw [(u.v.n.time _ hx).deriv]
  exact one_div_pos.mpr (u.v.n.pos _ hx)

theorem positiveN (ht : t ∈ Ioo 0 r) : 0 < u.timeN t :=
  u.v.n_zero.symm.trans_lt (u.clock_inc (left_mem_Icc.mpr u.v.h_pos.le)
    (Ioo_subset_Icc_self (u.inside ht)) (u.inside ht).1)

def branch (ht : t ∈ Ioo 0 r) : Pullback u.v.n.clock 0 (u.x t) 0 (u.timeN t) :=
  Classical.choice (Pullback.of_mono (u.inside ht).1.le
    (u.v.n.ctime.mono (Icc_subset_Icc_right (u.inside ht).2.le))
    (u.clock_inc.mono (Icc_subset_Icc_right (u.inside ht).2.le)) u.v.n_zero rfl)

variable (ht : t ∈ Ioo 0 r) {s : ℝ}

def X := (u.branch ht).x
def N := u.v.n.speed ∘ u.X ht

theorem X₀ : u.X ht 0 = 0 :=
  (congrArg (u.X ht) u.v.n_zero.symm).trans ((u.branch ht).left _ (left_mem_Icc.mpr (u.inside ht).1.le))

theorem X₁ : u.X ht (u.timeN t) = u.x t :=
  (u.branch ht).left _ (right_mem_Icc.mpr (u.inside ht).1.le)

theorem N₀ : u.N ht 0 = u.n r := by simp only [N,n,Function.comp_apply,u.endpoint,X₀]
theorem N₁ : u.N ht (u.timeN t) = u.n t := by simp only [N,n,Function.comp_apply,X₁]

theorem Xmem (hs : s ∈ Ioo 0 (u.timeN t)) : u.X ht s ∈ Ioo 0 u.v.h :=
  Ioo_subset_Ioo_right (u.inside ht).2.le ((u.branch ht).interior hs)

theorem Nc : ContinuousOn (u.N ht) (Icc 0 (u.timeN t)) :=
  u.v.n.cont.comp (u.branch ht).cont (fun _ hs =>
    Icc_subset_Icc_right (u.inside ht).2.le ((u.branch ht).closed hs))

theorem Xd (hs : s ∈ Ioo 0 (u.timeN t)) : HasDerivAt (u.X ht) (u.N ht s) s := by
  have hx := u.Xmem ht hs
  exact ((u.branch ht).deriv hs (u.v.n.time _ hx) (one_div_pos.mpr (u.v.n.pos _ hx)).ne').congr_deriv
    (by simp only [one_div,inv_inv]; rfl)

theorem Nd (hs : s ∈ Ioo 0 (u.timeN t)) : HasDerivAt (u.N ht) (u.N ht s-u.W (u.X ht s)) s := by
  have hx := u.Xmem ht hs
  refine ((u.v.n.speed_deriv hx).comp s (u.Xd ht hs)).congr_deriv ?_
  simp only [one_mul,N,Function.comp_apply,div_mul_cancel₀ _ (u.v.n.pos _ hx).ne']

theorem growth (hu : ∀ x ∈ Ioo 0 u.v.h, 0 < u.W x) (hs : s ∈ Ioo 0 (u.timeN t)) :
    Real.log (u.n t)-Real.log (u.N ht s) < u.timeN t-s := by
  have hp (x : ℝ) (hx : x ∈ Icc s (u.timeN t)) : 0 < u.N ht x := by
    rcases hx.2.lt_or_eq with hh | rfl
    · exact u.v.n.pos _ (u.Xmem ht ⟨hs.1.trans_le hx.1,hh⟩)
    rw [N₁]; exact (u.speeds (Ioo_subset_Ioc_self ht)).1
  have hh := rises hs.2 (continuousOn_id.sub (((u.Nc ht).mono (Icc_subset_Icc_left hs.1.le)).log
    (fun x hx => (hp x hx).ne'))) (by
    intro x hx
    have hv : x ∈ Ioo 0 (u.timeN t) := ⟨hs.1.trans hx.1,hx.2⟩
    have hn := hp x (Ioo_subset_Icc_self hx)
    change 0 < deriv (id-fun x => Real.log (u.N ht x)) x
    rw [((hasDerivAt_id x).sub ((u.Nd ht hv).log hn.ne')).deriv,sub_pos,div_lt_one hn]
    exact sub_lt_self _ (hu _ (u.Xmem ht hv)))
  change s-Real.log (u.N ht s) < u.timeN t-Real.log (u.N ht (u.timeN t)) at hh
  rw [u.N₁] at hh
  linarith only [hh]

theorem Pair.at_height (b : Pair e i) {x : ℝ} (hp : 0 < x) (he : x ≤ e.v.h) (hi : x ≤ i.v.h)
    (hf : ∀ y ∈ Ioo 0 x, e.W y < i.W y) :
    e.v.n.clock x < i.v.n.clock x ∧ e.v.elapsed x < i.v.elapsed x := by
  have h₁ := b.n
  have h₂ := b.p
  simp only [TimedFlight.n,TimedFlight.p,Function.comp_apply,e.endpoint,i.endpoint] at h₁ h₂
  let A := i.v.n.restrict le_rfl hi
  let B := e.v.n.restrict le_rfl he
  let U := i.v.p.restrict le_rfl hi
  let V := e.v.p.restrict le_rfl he
  have hn := A.time_longer B hp (A.compare_after B le_rfl h₁.symm hf)
  have hw := U.time_longer V hp (U.compare_after V (by norm_num) h₂.symm hf)
  change e.v.n.clock x - e.v.n.clock 0 < i.v.n.clock x - i.v.n.clock 0 at hn
  change e.v.p.clock x - e.v.p.clock 0 < i.v.p.clock x - i.v.p.clock 0 at hw
  rw [e.v.n_zero,i.v.n_zero,sub_zero,sub_zero] at hn
  rw [e.v.p_zero,i.v.p_zero,sub_zero,sub_zero] at hw
  exact ⟨hn,add_lt_add hw hn⟩

theorem elapsed_inc : StrictMonoOn u.v.elapsed (Icc 0 u.v.h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (u.v.p.ctime.add u.v.n.ctime)
  rw [interior_Icc]
  intro x hx
  rw [((u.v.p.time x hx).add (u.v.n.time x hx)).deriv]
  exact add_pos (one_div_pos.mpr (u.v.p.pos _ hx)) (one_div_pos.mpr (u.v.n.pos _ hx))

namespace Last
variable (h : Last e i t) (b : Pair e i)
include h b

theorem through {x : ℝ} (hp : 0 < x) (he : x ≤ e.x t) (hi : x ≤ i.x t)
    (hf : ∀ y ∈ Ioo 0 x, e.W y < i.W y) :
    (1-e.ratio i t)*x < e.x t-e.ratio i t*i.x t := by
  have he' := he.trans (e.inside h.ht).2.le
  have hi' := hi.trans (i.inside h.ht).2.le
  have hd := (b.at_height hp he' hi' hf).2
  have hsub : Icc t r ⊆ Ioc 0 r := fun _ hy => ⟨h.ht.1.trans_le hy.1,hy.2⟩
  obtain ⟨u,hu,hxu⟩ := intermediate_value_Icc' h.ht.2.le (i.cont.mono hsub)
    (show x ∈ Icc (i.x r) (i.x t) from ⟨i.endpoint.trans_le hp.le,hi⟩)
  have hu' := hsub hu
  rw [←hxu,i.time u hu',←e.time u hu',hxu] at hd
  have hlt := (e.elapsed_inc.lt_iff_lt ⟨hp.le,he'⟩ (e.closed hu')).mp hd
  have hw := h.height_anti.antitoneOn (left_mem_Icc.mpr h.ht.2.le) hu hu.1
  change e.x u-e.ratio i t*i.x u ≤ e.x t-e.ratio i t*i.x t at hw
  rw [hxu] at hw
  linarith only [hw,hlt]

/-- Comparing positions at equal incoming clock avoids integrating
an acceleration singularity at the section. -/
theorem branch_order (hf : ∀ x ∈ Ioo 0 (min (e.x t) (i.x t)), e.W x < i.W x)
    (hs : s ∈ Ioo 0 (e.timeN t)) : i.X h.ht s < e.X h.ht s := by
  have hs' : s ∈ Ioo 0 (i.timeN t) := ⟨hs.1,hs.2.trans (h.clocks b).1⟩
  have hu := (i.branch h.ht).interior hs'
  have hv := (e.branch h.ht).interior hs
  have ht : i.X h.ht s < e.x t := by
    by_contra! hn
    have hh := (b.at_height (e.inside h.ht).1 (e.inside h.ht).2.le
      (hn.trans (i.Xmem h.ht hs').2.le) (fun _ hx => hf _ ⟨hx.1,lt_min hx.2 (hx.2.trans_le hn |>.trans hu.2)⟩)).1
    have hle := i.clock_inc.monotoneOn ⟨(e.inside h.ht).1.le,hn.trans (i.Xmem h.ht hs').2.le⟩
      (Ioo_subset_Icc_self (i.Xmem h.ht hs')) hn
    have he : i.v.n.clock (i.X h.ht s) = s := (i.branch h.ht).right _ (Ioo_subset_Icc_self hs')
    exact hs.2.not_gt (hh.trans_le (hle.trans_eq he))
  have hd := (b.at_height hu.1 (ht.trans (e.inside h.ht).2).le
    (i.Xmem h.ht hs').2.le (fun _ hx => hf _ ⟨hx.1,hx.2.trans (lt_min ht hu.2)⟩)).1
  rw [(i.branch h.ht).right _ (Ioo_subset_Icc_self hs')] at hd
  apply (e.clock_inc.lt_iff_lt ⟨hu.1.le,(ht.trans (e.inside h.ht).2).le⟩
    (Ioo_subset_Icc_self (e.Xmem h.ht hs))).mp
  exact hd.trans_eq ((e.branch h.ht).right _ (Ioo_subset_Icc_self hs)).symm

theorem secant_impossible (hi : ∀ y ∈ Ioo 0 i.v.h, 0 < i.W y)
    (hf : ∀ x ∈ Ioo 0 (min (e.x t) (i.x t)), ∀ y ∈ Ico x (e.x t), e.W y < i.W x+(y-x)/4) :
    False := by
  have hp := e.positiveN h.ht
  have ht := h.clocks b
  have hs : Icc 0 (e.timeN t) ⊆ Icc 0 (i.timeN t) := Icc_subset_Icc_right ht.1.le
  let w := e.X h.ht-i.X h.ht
  let v := e.N h.ht-i.N h.ht
  have wc : ContinuousOn w (Icc 0 (e.timeN t)) := (e.branch h.ht).cont.sub ((i.branch h.ht).cont.mono hs)
  have vc : ContinuousOn v (Icc 0 (e.timeN t)) := (e.Nc h.ht).sub ((i.Nc h.ht).mono hs)
  have hm (x : ℝ) (hx : x ∈ Ioo 0 (min (e.x t) (i.x t))) : e.W x < i.W x := by
    simpa using hf _ hx _ ⟨le_rfl,hx.2.trans_le (min_le_left _ _)⟩
  have hw (s : ℝ) (hs : s ∈ Ioo 0 (e.timeN t)) : 0 < w s := sub_pos.mpr (h.branch_order b hm hs)
  let f := fun x => Real.exp (-x/2)*(v x-w x/2)
  have hc : ContinuousOn f (Icc 0 (e.timeN t)) :=
    ((continuous_id.neg.div_const 2).rexp.continuousOn).mul (vc.sub (wc.div_const 2))
  have hz : f 0 = 0 := by simp [f,v,w,N₀,X₀,b.n]
  have hd := rises hp hc (by
    intro x hx
    have hx' : x ∈ Ioo 0 (i.timeN t) := ⟨hx.1,hx.2.trans ht.1⟩
    have hxd := (e.Xd h.ht hx).sub (i.Xd h.ht hx')
    have hnd := (e.Nd h.ht hx).sub (i.Nd h.ht hx')
    have hg := ((((hasDerivAt_id' x).neg.div_const 2).exp).mul (hnd.sub (hxd.div_const 2)))
    have he : deriv f x = Real.exp (-x/2)*(w x/4 + i.W (i.X h.ht x)-e.W (e.X h.ht x)) := by
      refine hg.deriv.trans ?_
      dsimp [v,w]
      ring
    rw [he]
    apply mul_pos (Real.exp_pos _)
    have hi := (i.branch h.ht).interior hx'
    have he := (e.branch h.ht).interior hx
    have hy : i.X h.ht x < e.X h.ht x := sub_pos.mp (hw x hx)
    exact sub_pos.mpr (by rw [add_comm]; exact hf _ ⟨hi.1,lt_min (hy.trans he.2) hi.2⟩ _ ⟨hy.le,he.2⟩))
  rw [hz] at hd
  have hv : 0 < v (e.timeN t) := by
    have he := pos_of_mul_pos_right hd (Real.exp_pos _).le
    linarith only [he,nonneg_end hp wc hw]
  have he : i.N h.ht (e.timeN t) < e.N h.ht (e.timeN t) := sub_pos.mp hv
  rw [e.N₁,h.speeds.2] at he
  have hm : e.timeN t ∈ Ioo 0 (i.timeN t) := ⟨hp,ht.1⟩
  have hn := i.v.n.pos _ (i.Xmem h.ht hm)
  have hk := Real.log_lt_log hn he
  rw [Real.log_mul h.pos.ne' (i.speeds (Ioo_subset_Ioc_self h.ht)).1.ne'] at hk
  change Real.log (i.N h.ht (e.timeN t)) < _ at hk
  linarith only [hk,i.growth h.ht hi hm,ht.2]

end Last

/-- An earlier slope inequality occurs at equal height and still
leaves more exterior distance after scaling. -/
theorem Last.earlier (h : Last e i t) (b : Pair e i) (hi : ∀ y ∈ Ioo 0 i.v.h, 0 < i.W y)
    {F G : ℝ → ℝ} (he : ContinuousOn F (Icc 0 (e.x t))) (hc : ContinuousOn G (Icc 0 (i.x t)))
    (hd : ∀ x ∈ Ioo 0 (e.x t), DifferentiableAt ℝ F x)
    (hd' : ∀ x ∈ Ioo 0 (i.x t), DifferentiableAt ℝ G x)
    (h₀ : F 0 ≤ G 0)
    (hw : ∀ x ∈ Ioo 0 (min (e.x t) (i.x t)), F x ≤ G x →
      ∀ y ∈ Ico x (e.x t), e.W y < i.W x+(y-x)/4) :
    ∃ x ∈ Ioo 0 (min (e.x t) (i.x t)), deriv G x < deriv F x ∧
        (1-e.ratio i t)*x < e.x t-e.ratio i t*i.x t := by
  by_contra! hn
  let v := min (e.x t) (i.x t)
  let k := (e.x t-e.ratio i t*i.x t)/(1-e.ratio i t)
  have hp := sub_pos.mpr (h.small b)
  have hk : 0 < k := div_pos (sub_pos.mpr h.height) hp
  have hf (x : ℝ) (hx : x ∈ Ioo 0 v) (hu : x ≤ k) : F x ≤ G x := by
    have ha : x < e.x t := hx.2.trans_le (min_le_left _ _)
    have hb : x < i.x t := hx.2.trans_le (min_le_right _ _)
    have hv : MonotoneOn (G-F) (Icc 0 x) := by
      have H (y : ℝ) (hy : y ∈ Ioo 0 x) := (hd' _ ⟨hy.1,hy.2.trans hb⟩).hasDerivAt.sub
        (hd _ ⟨hy.1,hy.2.trans ha⟩).hasDerivAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((hc.mono (Icc_subset_Icc_right hb.le)).sub
        (he.mono (Icc_subset_Icc_right ha.le)))
      · rw [interior_Icc]
        exact fun y hy => (H y hy).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro y hy
      change 0 ≤ deriv (G-F) y
      rw [(H y hy).deriv,sub_nonneg]
      by_contra! hbad
      have he := hn y ⟨hy.1,hy.2.trans hx.2⟩ hbad
      exact (hy.2.trans_le hu).not_ge ((div_le_iff₀ hp).mpr (by rwa [mul_comm y]))
    exact sub_nonneg.mp ((sub_nonneg.mpr h₀).trans
      (hv (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1.le))
  rcases le_total k v with h₁ | h₂
  · have ha : k ≤ e.x t := h₁.trans (min_le_left _ _)
    have hb : k ≤ i.x t := h₁.trans (min_le_right _ _)
    have hh := h.through b hk ha hb (by
      intro y hy
      have hv : y ∈ Ioo 0 v := ⟨hy.1,hy.2.trans_le h₁⟩
      simpa using hw y hv (hf y hv hy.2.le) y ⟨le_rfl,hy.2.trans_le ha⟩)
    rw [show (1-e.ratio i t)*k = _ from mul_div_cancel₀ _ hp.ne'] at hh
    exact hh.false
  exact h.secant_impossible b hi (fun x hx => hw x hx (hf x hx (hx.2.le.trans h₂)))

end
end FourCycles.Excursion.TimedFlight
