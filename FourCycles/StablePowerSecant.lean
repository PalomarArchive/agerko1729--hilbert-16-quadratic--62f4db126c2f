module

public import FourCycles.StableConvex

@[expose] public section

/-! # Comparing two rates by secants at an earlier pair of heights -/

namespace FourCycles.One.Stable.Power
open Set
noncomputable section
set_option maxHeartbeats 1400000
variable {p : Params} {b c x y u v n e : ℝ}

namespace Rows
variable (w : Rows p b c e)
include w

private theorem secant (huv : u < v) (hr : ∀ t ∈ Icc u v, t ∈ Ioo 0 p.A ∨ t ∈ Ioo b c) :
    ∃ t ∈ Ioo u v, powζ p.A b c e v - powζ p.A b c e u =
      (Saddle.height p v - Saddle.height p u)*dpow p b c e t := by
  let f := powζ p.A b c e
  let g := Saddle.height p
  let g' := Saddle.heightD p
  let f' := fun t => dpow p b c e t*g' t
  have h (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivAt f (f' t) t ∧ HasDerivAt g (g' t) t ∧ g' t ≠ 0 := by
    have hh : 0 < t ∧ t ≠ p.A ∧ t ≠ b ∧ t ≠ c ∧ 0 < ζ p.A b c t ∧ g' t ≠ 0 := by
      rcases hr t ht with hl|hl
      · have hb := hl.2.trans_le w.sorted
        exact ⟨hl.1,hl.2.ne,hb.ne,(hb.trans w.sep).ne,w.zleft hl,(Saddle.heightD_left p hl.1 hl.2).ne⟩
      have ha := w.sorted.trans_lt hl.1
      have ht' := w.H.1.trans ha
      exact ⟨ht',ha.ne',hl.1.ne',hl.2.ne,w.zright hl,(Saddle.heightD_right p ht' ha).ne'⟩
    obtain ⟨h₀,ha,hb,hc,hz,hd⟩ := hh
    refine ⟨?_,Saddle.height_derivative p w.H h₀,hd⟩
    convert! pow_d (e := e) h₀ ha hb hc hz using 1
    change Saddle.heightD p t ≠ 0 at hd
    unfold f' dpow rate g'
    field_simp
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' huv
    (fun _ ht => (h _ ht).1.continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (Ioo_subset_Icc_self ht)).1) g g'
    (fun _ ht => (h _ ht).2.1.continuousAt.continuousWithinAt)
    (fun _ ht => (h _ (Ioo_subset_Icc_self ht)).2.1)
  refine ⟨t,ht,mul_right_cancel₀ (h _ (Ioo_subset_Icc_self ht)).2.2 ?_⟩
  unfold f f' g at he
  rw [mul_assoc];exact he.symm

theorem comparison (hn : 0 < n) (hx : x ∈ Ioo 0 p.A) (hy : y ∈ Ioo b c)
    (hu : u ∈ Ioo x p.A) (hv : v ∈ Ioo b y)
    (ht : n*(Saddle.height p y-Saddle.height p v) ≤ Saddle.height p x-Saddle.height p u)
    (ha : ζ p.A b c u < ζ p.A b c v) (hb : ζ p.A b c y ≤ ζ p.A b c x) :
    max b (ξ c) < y ∧ n*(Third.L p x*J p.A b c x) < -(Third.R p y*J p.A b c y) := by
  let f := powζ p.A b c e
  let d := dpow p b c e
  let H := Saddle.height p
  have hu' : u ∈ Ioo 0 p.A := ⟨hx.1.trans hu.1,hu.2⟩
  have hv' : v ∈ Ioo b c := ⟨hv.1,hv.2.trans hy.2⟩
  have hA : f v < f u := Real.rpow_lt_rpow_of_neg (w.zleft hu') ha (neg_neg_of_pos w.pos)
  have hB : f x ≤ f y := Real.rpow_le_rpow_of_nonpos (w.zright hy) hb (neg_nonpos.mpr w.pos.le)
  have h₁ : 0 < f x := Real.rpow_pos_of_pos (w.zleft hx) _
  have h₂ : 0 < f y := h₁.trans_le hB
  have h₃ : 0 < f u := Real.rpow_pos_of_pos (w.zleft hu') _
  obtain ⟨s,hs,hS⟩ := w.secant hu.1 (fun t h => .inl ⟨hx.1.trans_le h.1,h.2.trans_lt hu.2⟩)
  obtain ⟨t,hh,hT⟩ := w.secant hv.2 (fun t h => .inr ⟨hv.1.trans_le h.1,h.2.trans_lt hy.2⟩)
  have hi : 0 < H x-H u := sub_pos.mpr
    (Saddle.height_anti p w.H (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hu') hu.1)
  have hj : 0 < H y-H v := sub_pos.mpr
    (Saddle.height_mono p w.H (w.sorted.trans hv.1.le) (w.sorted.trans hy.1.le) hv.2)
  change f u-f x = (H u-H x)*d s at hS
  change f y-f v = (H y-H v)*d t at hT
  have hd₀ : 0 < d x := w.positive hx
  have hd₁ : d x < d s := w.concave hx ⟨hx.1.trans hs.1,hs.2.trans hu.2⟩ hs.1
  have hft : (H y-H v)*(n*d x) < f x-f u :=
    calc
      _ = n*(H y-H v)*d x := by ring
      _ ≤ (H x-H u)*d x := mul_le_mul_of_nonneg_right ht hd₀.le
      _ < (H x-H u)*d s := mul_lt_mul_of_pos_left hd₁ hi
      _ = _ := by linarith only [hS]
  have hdt : 0 < d t := by
    apply pos_of_mul_pos_right _ hj.le
    rw [←hT]
    linarith only [hft,mul_pos hj (mul_pos hn hd₀),hA,hB]
  have ht' : max b (ξ c) < t := max_lt (hv.1.trans hh.1) (lt_of_not_ge (fun h =>
    hdt.not_ge (w.early ⟨hv.1.trans hh.1,hh.2.trans hy.2⟩ h)))
  have hv'' := ht'.trans hh.2
  have hd₂ : d t < d y := w.convex ⟨ht',hh.2.trans hy.2⟩ ⟨hv'',hy.2⟩ hh.2
  have hy' := w.H.1.trans (w.sorted.trans_lt hy.1)
  have hgap : n*d x*f y < d y*f x := by
    apply lt_of_mul_lt_mul_left (a := H y-H v) _ hj.le
    have hleft := mul_lt_mul_of_pos_right hft h₂
    have hright := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd₂ hj) h₁
    rw [←hT] at hright
    linarith only [hleft,hright,mul_lt_mul_of_pos_right hA h₁,mul_le_mul_of_nonneg_left hB h₃.le]
  refine ⟨hv'',lt_of_mul_lt_mul_left (a := e*f x*f y) ?_ (mul_pos (mul_pos w.pos h₁) h₂).le⟩
  unfold d dpow at hgap
  rw [rate_left p hx.1,rate_right p hy'] at hgap
  unfold f at hgap ⊢
  linarith only [hgap]

end Rows
end
end FourCycles.One.Stable.Power
