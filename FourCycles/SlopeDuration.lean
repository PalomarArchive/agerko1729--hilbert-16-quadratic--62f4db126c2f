module

public import FourCycles.RowComparison
public import FourCycles.TurnRoot

@[expose] public section

/-!
# One-quarter slope test and a second zero of damping

An ordinary exterior has positive duration variation. If a marked
passage reaches a second damping zero, its signed duration variation
is strictly negative. Both conclusions use actual moving sections
and make no assumptions about the regularity of the folded force
at a damping zero.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section
open Flight

namespace Traversal
variable {M τ : ℝ → ℝ} {E x : ℝ} {test : ℝ → Prop} (v : Traversal M τ E test)

theorem posLeg : Leg v.Y v.V v.a v.b v.out E v.h 1 :=
  ⟨by norm_num, v.co, v.ca, v.cb, v.ko, v.yo,
    by simpa only [one_mul] using v.vo, fun _ hx => (v.variations hx).1, v.rest⟩

theorem negLeg : Leg v.Y v.V v.a v.b v.ret E v.h (-1) :=
  ⟨by norm_num, v.cr, v.ca, v.cb, v.kr, v.yr,
    by simpa only [neg_one_mul,neg_pos] using v.vr,
    fun _ hx => (v.variations hx).2, by rw [← v.turn, v.rest]⟩

def variation (x : ℝ) := v.posLeg.L x - v.negLeg.L x
def correctedGap (x : ℝ) := v.posLeg.W x - v.negLeg.W x

theorem variation_launch : v.variation 0 = deriv τ E := by
  have hz := left_mem_Ico.mpr v.pos
  obtain ⟨d₀,d₁,_⟩ := jets (v.left hz).1.smooth v.initial
  obtain ⟨e₀,e₁,_⟩ := jets (v.right hz).1.smooth v.final
  norm_num [iteratedDeriv_id] at d₀ d₁
  have h := (energy_derivatives v.duration v.multiplier).1
  have hd : deriv M E ≠ 0 := by rw [v.multiplier.eq_of_nhds]; exact Real.exp_ne_zero _
  change A v.f (E,0) - A v.g (E,0) = _
  rw [A,A,d₀,d₁,e₀,e₁,h]
  field_simp
  ring

theorem variation_cont (hx : x ∈ Ico 0 v.h) : ContinuousAt v.variation x :=
  (v.posLeg.lc hx).sub (v.negLeg.lc hx)

theorem variation_rises (hx : x ∈ Ioo 0 v.h) (ha : 0 < v.a x) : 0 < deriv v.variation x := by
  have h₁ := (v.posLeg.derivatives hx).2.2
  have h₂ := (v.negLeg.derivatives hx).2.2
  have hi := Ioo_subset_Ico_self hx
  have hp : 0 < v.posLeg.v x := (v.vo _ hi).1
  have hn : v.negLeg.v x < 0 := (v.vr _ hi).1
  have hn' : v.negLeg.v x ^ 3 < 0 := Odd.pow_neg (by decide) hn
  rw [show deriv v.variation x = _ from (h₁.sub h₂).deriv]
  exact sub_pos.mpr ((div_neg_of_pos_of_neg (mul_pos ha (v.negLeg.positive hi)) hn').trans
    (div_pos (mul_pos ha (v.posLeg.positive hi)) (pow_pos hp _)))

theorem meet : v.posLeg.u v.h = v.negLeg.u v.h := by simp [Leg.u,v.turn]

/-- One of the two variations increases on the final piece, so their
common value at the turn cannot vanish. -/
theorem turn_label {l : ℝ} (hl : 0 ≤ l) (hh : l < v.h)
    (hsign : (∀ x ∈ Ioo l v.h, 0 < v.a x) ∨ (∀ x ∈ Ioo l v.h, v.a x < 0)) :
    0 < v.posLeg.u v.h ∧ 0 < v.negLeg.u v.h := by
  have hi (x : ℝ) (hx : x ∈ Ioo l v.h) : x ∈ Ioo 0 v.h := ⟨hl.trans_lt hx.1,hx.2⟩
  have hj (x : ℝ) (hx : x ∈ Ioo l v.h) := Ioo_subset_Ico_self (hi x hx)
  rcases hsign with hp | hn
  · have he : v.negLeg.u l < v.negLeg.u v.h := by
      apply Excursion.rises hh (fun x hx => (v.negLeg.uc ⟨hl.trans hx.1,hx.2⟩).continuousWithinAt)
      intro x hx
      rw [(v.negLeg.derivatives (hi x hx)).2.1.deriv]
      exact div_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (neg_neg_of_pos (hp x hx)) (v.negLeg.positive (hj x hx)))
        (v.vr _ (hj x hx)).1
    have hpos := (v.negLeg.positive ⟨hl,hh⟩).trans he
    exact ⟨v.meet.symm ▸ hpos, hpos⟩
  · have he : v.posLeg.u l < v.posLeg.u v.h := by
      apply Excursion.rises hh (fun x hx => (v.posLeg.uc ⟨hl.trans hx.1,hx.2⟩).continuousWithinAt)
      intro x hx
      rw [(v.posLeg.derivatives (hi x hx)).2.1.deriv]
      exact div_pos (mul_pos (neg_pos.mpr (hn x hx)) (v.posLeg.positive (hj x hx))) (v.vo _ (hj x hx)).1
    have hpos := (v.posLeg.positive ⟨hl,hh⟩).trans he
    exact ⟨hpos, v.meet ▸ hpos⟩

theorem final_test {l ε : ℝ} (hl : 0 ≤ l) (hh : l < v.h) (hstart : v.a l = 0)
    (hleft : v.b l < 0) (hrest : v.b v.h < 0)
    (ha : ∀ x ∈ Ioo l v.h, 0 < ε * v.a x)
    (hb : ∀ x ∈ Ioo l v.h, 0 < ε * discriminant v.a v.b x) :
    0 < ε * v.variation l := by
  have he : ε ≠ 0 := by
    obtain ⟨t,ht⟩ := nonempty_Ioo.mpr hh
    exact left_ne_zero_of_mul (ha t ht).ne'
  have hsign : (∀ x ∈ Ioo l v.h, 0 < v.a x) ∨ (∀ x ∈ Ioo l v.h, v.a x < 0) := by
    rcases lt_or_gt_of_ne he with h | h
    · exact .inr (fun x hx => neg_of_mul_pos_right (ha x hx) h.le)
    · exact .inl (fun x hx => pos_of_mul_pos_right (ha x hx) h.le)
  have hd (x : ℝ) (hx : x ∈ Ioo l v.h) : 0 < v.a x * discriminant v.a v.b x := by
    apply pos_of_mul_pos_right _ (sq_nonneg ε)
    rw [show ε^2 * (v.a x * discriminant v.a v.b x) =
      (ε*v.a x) * (ε*discriminant v.a v.b x) by ring]
    exact mul_pos (ha x hx) (hb x hx)
  have h₁ := v.posLeg.barrier hl hrest hstart hleft hd
  have h₂ := v.negLeg.barrier hl hrest hstart hleft hd
  have ht := v.turn_label hl hh hsign
  have hc : ContinuousOn v.correctedGap (Icc l v.h) := by
    intro x hx
    have hi : x ∈ Icc 0 v.h := ⟨hl.trans hx.1,hx.2⟩
    have hu : 0 < v.posLeg.u x ∧ 0 < v.negLeg.u x := by
      rcases hi.2.lt_or_eq with hy | rfl
      · exact ⟨v.posLeg.positive ⟨hi.1,hy⟩,v.negLeg.positive ⟨hi.1,hy⟩⟩
      · exact ht
    exact ((v.posLeg.wc hi hu.1.ne' (h₁ x hx).ne').sub (v.negLeg.wc hi hu.2.ne' (h₂ x hx).ne')).continuousWithinAt
  have hdrop : StrictAntiOn (fun x => ε * v.correctedGap x) (Icc l v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_const.mul hc)
    rw [interior_Icc]
    intro x hx
    have hi : x ∈ Ioo 0 v.h := ⟨hl.trans_lt hx.1,hx.2⟩
    have hj := Ioo_subset_Ico_self hi
    have hL := h₁ _ (Ioo_subset_Icc_self hx)
    have hR := h₂ _ (Ioo_subset_Icc_self hx)
    have hm := (((v.posLeg.comparison hi hL.ne').sub (v.negLeg.comparison hi hR.ne')).const_mul ε).deriv
    change deriv (fun x => ε * v.correctedGap x) x = _ at hm
    change deriv (fun x => ε * v.correctedGap x) x < 0
    rw [hm]
    have hp' : 0 < v.posLeg.v x := (v.vo x hj).1
    have hn' : v.negLeg.v x < 0 := (v.vr x hj).1
    have hp := div_pos (v.posLeg.positive hj) (mul_pos hp' (sq_pos_of_pos hL))
    have hn := div_neg_of_pos_of_neg (v.negLeg.positive hj) (mul_neg_of_neg_of_pos hn' (sq_pos_of_pos hR))
    convert! neg_neg_of_pos (mul_pos (hb x hx) (sub_pos.mpr (hn.trans hp))) using 1
    ring
  have hh' := hdrop (left_mem_Icc.mpr hh.le) (right_mem_Icc.mpr hh.le) hh
  have ht' : v.correctedGap v.h = 0 := by simp [correctedGap,Leg.W,v.turn]
  have hl' : v.correctedGap l = v.variation l := by
    rw [correctedGap, v.posLeg.corrected_eq ⟨hl,hh⟩ (h₁ l ⟨le_rfl,hh.le⟩).ne',
      v.negLeg.corrected_eq ⟨hl,hh⟩ (h₂ l ⟨le_rfl,hh.le⟩).ne',hstart]
    simp [variation]
  simpa only [ht',hl',mul_zero] using hh'

/-- In physical time the damping has a zero of order at least two
at a touching turn. Velocity has a simple zero, so the apparent
pole of the moving-section variation is removable. -/
private theorem regular_ratio {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ω f x)
    (hg : ContDiffAt ℝ ω g x) (hf₀ : f x = 0) (hg₀ : g x = 0)
    (hf₁ : deriv f x = 0) (hg₁ : deriv g x ≠ 0) : ContinuousAt (fun t => f t / g t) x := by
  have factor {f : ℝ → ℝ} (hf : ContDiffAt ℝ ω f x) (h : f x = 0) :
      ∃ F : ℝ → ℝ, ContinuousAt F x ∧ F x = deriv f x ∧ ∀ᶠ y in 𝓝 x, f y = (y-x) * F y := by
    have hh : ContDiffAt ℝ ω (fun t => f (t+x)) 0 :=
      (by simpa using hf : ContDiffAt ℝ ω f (0+x)).comp 0 (contDiffAt_id.add contDiffAt_const)
    obtain ⟨F,hF,hF₀,he⟩ := Turn.first_factor hh (by simpa using h)
    have hs : ContinuousAt (fun t => t-x) x := continuousAt_id.sub continuousAt_const
    refine ⟨fun t => F (t-x), hF.continuousAt.comp_of_eq hs (sub_self x), ?_, ?_⟩
    · simp only [sub_self,hF₀]
      rw [← iteratedDeriv_one,iteratedDeriv_comp_add_const,iteratedDeriv_one]
      simp
    have ht : Tendsto (fun t => t-x) (𝓝 x) (𝓝 0) := by simpa using hs.tendsto
    simpa only [sub_add_cancel] using ht.eventually he
  obtain ⟨F,hF,hFx,hF'⟩ := factor hf hf₀
  obtain ⟨G,hG,hGx,hG'⟩ := factor hg hg₀
  apply (hF.div hG (by rwa [hGx])).congr_of_eventuallyEq
  filter_upwards [hF',hG'] with t ht ht'
  by_cases he : t = x
  · simp [he,hf₀,hFx,hf₁]
  rw [ht,ht',mul_div_mul_left _ _ (sub_ne_zero.mpr he)]
  rfl

private def regularVariation (t : ℝ) :=
  D (column v.Y v.V v.a v.b) (E,t) / column v.Y v.V v.a v.b (E,t) +
    (v.a (v.Y (E,t)) / v.V (E,t)) * D v.Y (E,t)

private theorem regular_match {s : ℝ} {u : ℝ → ℝ} (k : Leg v.Y v.V v.a v.b u E v.h s)
    (hx : x ∈ Ico 0 v.h) : v.regularVariation (u x) = k.L x := by
  have hw := Ico_subset_Icc_self hx
  have he := (k.flow _ hw).logarithmic (k.row _ hw) (k.regular _ hx).2 (k.ct _ hw)
    (k.ca _ hw) (k.cb _ hw) k.unit (k.regular _ hx).1 (k.variation _ hx).ne'
  rw [(k.law hx).2] at he
  unfold Leg.L
  rw [he,regularVariation,k.row _ hw,Leg.u]
  ring

theorem variation_touching (ha : ∀ x ∈ Ioo 0 v.h, 0 < v.a x) (h₀ : v.a v.h = 0)
    (hY : DX v.Y (E,v.out v.h) = 0) (hV : DX v.V (E,v.out v.h) ≠ 0) :
    ∀ x ∈ Ico 0 v.h, v.variation x < 0 := by
  let G := fun x => v.regularVariation (v.out x) - v.regularVariation (v.ret x)
  have hm (x : ℝ) (hx : x ∈ Ico 0 v.h) : G x = v.variation x := by
    unfold G variation; rw [v.regular_match v.posLeg hx, v.regular_match v.negLeg hx]
  have ht : G v.h = 0 := by simp only [G,v.turn,sub_self]
  have hh := right_mem_Icc.mpr v.pos.le
  have hu := (v.turn_label le_rfl v.pos (.inl ha)).1
  have hc : ContinuousAt v.regularVariation (v.out v.h) := by
    let z := fun t : ℝ => (E,t)
    have hZ : ContDiffAt ℝ ω z (v.out v.h) := contDiffAt_const.prodMk contDiffAt_id
    have hk := v.ko _ hh
    have hA : ContDiffAt ℝ ω v.a (v.Y (E,v.out v.h)) := by rw [v.yo _ hh]; exact v.ca _ hh
    have hr := regular_ratio (f := fun t => v.a (v.Y (E,t))) (g := fun t => v.V (E,t))
      ((hA.comp _ hk.position).comp _ hZ) (hk.velocity.comp _ hZ)
      (by rw [v.yo _ hh,h₀]) v.rest
      (by rw [show deriv (fun t => v.a (v.Y (E,t))) (v.out v.h) = _ from
        ((hA.differentiableAt (by simp)).hasDerivAt.comp (v.out v.h) (derivative_DX hk.position)).deriv, hY, mul_zero])
      (by rwa [(derivative_DX hk.velocity).deriv])
    have hD := v.smooth_out hh
    exact (((smooth_D hD).comp _ hZ).continuousAt.div (hD.comp _ hZ).continuousAt hu.ne').add
      (hr.mul ((smooth_D hk.position).comp _ hZ).continuousAt)
  have hcont : ContinuousOn G (Icc 0 v.h) := by
    intro x hx
    rcases hx.2.lt_or_eq with hlt | rfl
    · apply (v.variation_cont ⟨hx.1,hlt⟩).continuousWithinAt.congr_of_eventuallyEq _ (hm _ ⟨hx.1,hlt⟩)
      filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hlt).filter_mono nhdsWithin_le_nhds]
        with y hy hy'
      exact hm _ ⟨hy.1,hy'⟩
    · exact ((hc.comp (v.co _ hh)).sub (hc.comp_of_eq (v.cr _ hh) v.turn.symm)).continuousWithinAt
  have hd : StrictMonoOn G (Icc 0 v.h) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
    rw [interior_Icc]
    intro x hx
    have he : G =ᶠ[𝓝 x] v.variation := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact hm y (Ioo_subset_Ico_self hy)
    rw [he.deriv_eq]
    exact v.variation_rises hx (ha x hx)
  intro x hx
  rw [← hm x hx,← ht]
  exact hd (Ico_subset_Icc_self hx) hh hx.2

theorem touching (ha : ∀ x ∈ Ioo 0 v.h, 0 < v.a x) (h₀ : v.a v.h = 0)
    (hY : DX v.Y (E,v.out v.h) = 0) (hV : DX v.V (E,v.out v.h) ≠ 0) :
    deriv τ E < 0 := by
  rw [← v.variation_launch]
  exact v.variation_touching ha h₀ hY hV 0 (left_mem_Ico.mpr v.pos)

theorem crossing {l : ℝ} (hl : 0 < l) (hh : l < v.h) (hstart : v.a l = 0)
    (hleft : v.b l < 0) (hrest : v.b v.h < 0)
    (ha : ∀ x ∈ Ioo 0 l, 0 < v.a x) (hb : ∀ x ∈ Ioo l v.h, v.a x < 0)
    (hd : ∀ x ∈ Ioo l v.h, discriminant v.a v.b x < 0) : deriv τ E < 0 := by
  have he := v.final_test (ε := -1) hl.le hh hstart hleft hrest
    (by simpa only [neg_one_mul, neg_pos] using hb) (by simpa only [neg_one_mul,neg_pos] using hd)
  have hr : v.variation 0 < v.variation l := by
    apply Excursion.rises hl
      (fun x hx => (v.variation_cont ⟨hx.1,hx.2.trans_lt hh⟩).continuousWithinAt)
    exact fun x hx => v.variation_rises ⟨hx.1,hx.2.trans hh⟩ (ha x hx)
  rw [v.variation_launch] at hr
  linarith only [he,hr]

theorem ordinary (hstart : v.a 0 = 0) (hleft : v.b 0 < 0) (hrest : v.b v.h < 0)
    (ha : ∀ x ∈ Ioo 0 v.h, 0 < v.a x)
    (hb : ∀ x ∈ Ioo 0 v.h, 0 < discriminant v.a v.b x) : 0 < deriv τ E := by
  have he := v.final_test (ε := 1) le_rfl v.pos hstart hleft hrest
    (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb)
  simpa only [one_mul,v.variation_launch] using he

end Traversal
end
end FourCycles.Response
