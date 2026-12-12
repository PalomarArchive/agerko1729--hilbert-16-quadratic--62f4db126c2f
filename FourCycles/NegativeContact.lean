module

public import FourCycles.NegativeSinkRatio
public import FourCycles.CutRatio

@[expose] public section

/-! # An upper contact forced by a nonattracting physical orbit (§10) -/

namespace FourCycles.DoubleParams.Graph
open Set
noncomputable section
variable {p : DoubleParams} {m x : ℝ} {g : Graph p m}

theorem Track.ratio_of_test (v : g.Track (-1) p.K p.K g.h) (hp : p.regular)
    (h : p.RatioTest) (hm : m ≤ p.K) :
    (∀ t ∈ Ioo 0 v.h, 0 < v.Q t) ∧ AntitoneOn (fun t => v.Q t/t) (Ioo 0 v.h) := by
  have hi (t : ℝ) (ht : t ∈ Ioo 0 v.h) :
      0 < v.Q t ∧ p.slope (v.u t)*t < v.Q t := by
    have hy := v.in_pair ht
    have hH : p.F (v.u t)-p.F p.K = t := by
      linarith only [v.height t (Ioo_subset_Icc_self ht)]
    have hf := force_height_of_ratio hp h hy.1 (by linarith [ht.1])
      (g.above (v.u t) ⟨hm.trans_lt hy.1,hy.2.le⟩)
    rw [hH] at hf
    simpa only [Track.Q,neg_one_mul] using hf
  refine ⟨fun t ht => (hi t ht).1,?_⟩
  have hd (t : ℝ) (ht : t ∈ Ioo 0 v.h) :
      HasDerivAt (fun t => v.Q t/t) ((p.slope (v.u t)*t-v.Q t)/t^2) t := by
    simpa only [id_eq,mul_one] using! (v.Qd hp (by norm_num) ht).div (hasDerivAt_id t) ht.1.ne'
  apply StrictAntiOn.antitoneOn
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro t ht
  rw [(hd t ht).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (hi t ht).2) (sq_pos_of_pos ht.1)

theorem High.ratio_of_test (h : g.High x) (hp : p.regular) (hl : p.RatioTest) (hm : m ≤ p.K)
    (hcross : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : g.τ g.h < g.τ x := by
  obtain ⟨v,w,hv',hw'⟩ := h.tracks hp
  have hs : (-1:ℝ)^2 = 1 := by norm_num
  obtain ⟨a⟩ := v.realize hs
  obtain ⟨b⟩ := w.realize hs
  have hv : g.u.v (v.u v.h) = 0 := by rw [hv',g.uh]
  have hn : g.d.v (v.u v.h) = 0 := by rw [hv',g.dh]
  have he := w.not_ordered v hs (by simp [W,hv,hn])
  rw [min_comm] at he
  have H : b.f.duration < a.f.duration := by
    apply a.f.longer_ratio b.f ⟨a.n₀.trans b.n₀.symm,a.p₀.trans b.p₀.symm⟩ (a.rest hv hn) b.loss
    · rwa [a.h,b.h]
    · rw [a.h]; exact fun x hx => (v.Qd hp hs hx).differentiableAt
    · rw [b.h]; exact fun x hx => (w.Qd hp hs hx).differentiableAt
    · rw [a.h,b.h]
      intro t ht he
      have h₁ := (lt_min_iff.mp ht.2).1
      have h₂ := (lt_min_iff.mp ht.2).2
      rw [(v.Qd hp hs ⟨ht.1,h₁⟩).deriv,(w.Qd hp hs ⟨ht.1,h₂⟩).deriv]
      exact hcross _ (v.in_pair ⟨ht.1,h₁⟩) _ (w.in_pair ⟨ht.1,h₂⟩)
        (v.match_F w hs (Ioo_subset_Icc_self ht)) (mul_left_cancel₀ (by norm_num : (-1:ℝ) ≠ 0) he)
    · rw [a.h]; exact (v.ratio_of_test hp hl hm).1
    rw [a.h]; exact (v.ratio_of_test hp hl hm).2
  rw [a.eq,b.eq,hv',hw'] at H
  linarith only [H]

theorem Track.ratio_test (v : g.Track (-1) p.K p.K g.h) (hp : p.regular)
    (h : p.largeNegative) (hm : m < p.K) :
    (∀ t ∈ Ioo 0 v.h, 0 < v.Q t) ∧ AntitoneOn (fun t => v.Q t/t) (Ioo 0 v.h) :=
  v.ratio_of_test hp (ratio_of_negative h) hm.le

theorem High.ratio (h : g.High x) (hp : p.regular) (hl : p.largeNegative) (hm : m < p.K)
    (hcross : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : g.τ g.h < g.τ x :=
  h.ratio_of_test hp (ratio_of_negative hl) hm.le hcross

theorem contact_of_source (g : Graph p m) (hp : p.regular) (hl : p.largeNegative)
    (hm : m < p.K) (he : 0 ≤ g.exponent) :
    ∃ w : p.UpperContact 1, g.l < w.l ∧ w.n < g.h := by
  have hq : p.q < 1 := by linarith [hl.2.1]
  obtain ⟨hL,hU,hV⟩ := hl.2.2.2
  by_contra! hn
  apply he.not_gt
  refine g.exponent_neg hp.1 (fun c h => h.attracts_reference hp hq hL hU hV) ?_
  intro c h
  refine h.ratio hp hl hm ?_
  intro z hz u hu hf hd
  by_contra! hs
  let w : p.UpperContact 1 := ⟨u,z,h.floor.trans_lt hu.1,hu.2,hz.1,hf.symm,hd.symm,
    by simpa only [one_mul] using hs⟩
  exact hz.2.not_ge (hn w (h.bot.trans_lt hu.1))

end
end FourCycles.DoubleParams.Graph
