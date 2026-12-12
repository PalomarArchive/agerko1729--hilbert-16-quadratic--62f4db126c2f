module

public import FourCycles.AfterCrossing
public import FourCycles.SecantOrder

@[expose] public section

/-!
# Large damping ratios at higher indices (§7, Corollary 7.7)

The sign of the secant is transported from the comparison radius k/q.
At a zero of the force difference, the secant test implies strict
slope order. A comparison under dilation yields strict attraction.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params} {l n : ℝ}

theorem Pair.shrink {M : ℝ} (h : Pair p l n) (hp : p.saddleRange)
    (hq : 0 < p.q) (hM : 0 < M) (hm : M ≤ p.A) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ Pair (move p M) (u*l) (u*n) := by
  let a := mass p n - mass p l
  let b := moment p n - moment p l
  let c := moment' p n - moment' p l
  have hln := h.lower.trans h.upper
  obtain ⟨hc,hbc,_⟩ := moment_bounds h.pos hln (by linarith) hq.ne'
  change 0 < c at hc
  have hb : 0 < b := (mul_pos h.pos hc).trans hbc
  have hF := h.values (by linarith)
  rw [potential_mean hp hq h.pos,potential_mean hp hq h.high] at hF
  have hA : p.A*(b+c)=a+b := by unfold a b c; linarith only [hF]
  let f := fun u => M*(u*b+c)-u*(u*a+b)
  have h₁ : 0 < f 0 := by unfold f; linarith only [mul_pos hM hc]
  have h₂ : f 1 ≤ 0 := by
    unfold f
    linarith only [hA,mul_le_mul_of_nonneg_right hm (add_pos hb hc).le]
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨h₂,h₁.le⟩
  have hu' : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact h₁.ne' he)
  refine ⟨u,hu',hu.2,?_⟩
  apply Pair.of_equal (move_range hp hM) (mul_pos hu' h.pos) (mul_lt_mul_of_pos_left hln hu')
  have he' : F (move p M) (u*l) = F (move p M) (u*n) := by
    rw [scaled_potential hp hq h.pos hu',scaled_potential hp hq h.high hu']
    congr 1
    unfold f a b c at he
    linarith only [he]
  have hq' : (move p M).q ≠ -1 := by change p.q ≠ -1; linarith
  rw [height_eq _ hq']
  dsimp only
  rw [he']

theorem reference_high (hp : p.saddleRange) (hk : 0 < p.k) (hq : 1/3 < p.q)
    (ha : p.A = index p) (h : Pair p l n) : J p n < J p l := by
  have hv := height_pos p hp h.pos h.lower.ne
  have hh := rises hv (relative_cont hp h).neg (by
    intro x hx
    obtain ⟨d,hp',hd⟩ := relative_rate hp (by linarith) hk ha h hx
    change 0 < deriv (-relative p) x
    rw [hd.neg.deriv,neg_pos]
    exact mul_neg_of_neg_of_pos (by linarith) hp')
  change -relative p 0 < -relative p (height p l) at hh
  simp only [neg_lt_neg_iff,relative,Pi.div_apply,Function.comp_apply,left_zero p hp,
    right_zero p hp,div_self (J_pos p hp.1).ne',(h.final hp).1,(h.final hp).2] at hh
  exact (div_lt_one (J_pos p h.pos)).mp hh

theorem J_scale {x M u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    J (move p M) (u*x) = S p u*((1+x)/(1+u*x))*J p x := by
  unfold J
  change (u*x)^p.k/(1+u*x) = _
  rw [Real.mul_rpow hu.le hx.le]
  unfold S
  field_simp

theorem high_pair (hp : p.saddleRange) (hk : 0 < p.k) (hq : 1/3 < p.q)
    (ha : index p ≤ p.A) (h : Pair p l n) : D p l n < 0 := by
  have hq' : 0 < p.q := by linarith
  have hi : 0 < index p := div_pos hk hq'
  obtain ⟨u,hu,hu',hh⟩ := h.shrink hp hq' hi ha
  have hj := reference_high (move_range hp hi) hk hq rfl hh
  have hl := h.pos
  have hn := h.high
  have hln := h.lower.trans h.upper
  have hU := S_pos p hu
  rw [J_scale hn hu,J_scale hl hu] at hj
  have ht : (1+l)/(1+u*l) ≤ (1+n)/(1+u*n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hln.le)]
  have hL : J p n < J p l := lt_of_mul_lt_mul_left
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hU.le) (J_pos p hn).le).trans_lt hj)
    (by positivity)
  exact div_neg_of_neg_of_pos (sub_neg.mpr hL) (sub_pos.mpr (Real.rpow_lt_rpow hl.le hln hk))

theorem pole_compare (hp : p.saddleRange) (hk : 0 < p.k) (h : Pair p l n) :
    -D p l n < p.A*T p l n := by
  have hl := h.pos
  have hn := h.high
  have hA := hp.1
  have hsl := S_pos p hl
  have hsn := S_pos p hn
  have h₁ := sub_pos.mpr h.lower
  have h₂ := sub_pos.mpr h.upper
  have hs : 0 < S p n-S p l := sub_pos.mpr (Real.rpow_lt_rpow hl.le (h.lower.trans h.upper) hk)
  have he : J p l < -p.A*pole p l := by
    unfold J pole
    rw [show l-p.A = -(p.A-l) by ring,div_neg,neg_mul_neg,← mul_div_assoc,
      div_lt_div_iff₀ (by positivity) h₁]
    linarith only [mul_pos hsl (mul_pos hl (show 0 < 1+p.A by positivity))]
  have hw : 0 < pole p n := div_pos hsn h₂
  unfold D T
  rw [← neg_div,← mul_div_assoc,div_lt_div_iff_of_pos_right hs]
  linarith only [he,J_pos p hn,mul_pos hA hw]

def scaleRatio (p : Params) := p.β-p.α/p.A

variable {b : Positive.Profile}

theorem scaleRatio_eq (h : Positive.Represents p b) :
    scaleRatio p = b.u*(b.ρ*b.S/p.A-1) := by
  have he := h.correction_eq 0
  have hA := h.A ▸ b.A_pos
  unfold scaleRatio
  unfold Positive.correction at he
  rw [h.u_eq] at he ⊢
  field_simp
  linarith only [he]

theorem crossing_of_decrease (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hS : 1 < b.S) (w : Pair p l n) (he : W p l = W p n)
    (ht : deriv (DStar p) (height p l) < 0) : Saddle.slope p l < Saddle.slope p n := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hA := hp.1
  have hα := shift_residue h hd
  have hβ := beta_pos h hS
  have hT' : 0 < T p l n := by
    rw [(SinhPair.divided hq hk w).2]
    exact div_pos (add_pos hA (SinhPair.ξ_pos hq hk w.pos (w.lower.trans w.upper)))
      (mul_pos (sub_pos.mpr w.lower) (sub_pos.mpr w.upper))
  have hSd : S p l < S p n := Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) hk
  have he' := w.gap hp hq hk
  rw [he,sub_self] at he'
  have hgap := (mul_eq_zero.mp he'.symm).resolve_left (sub_pos.mpr hSd).ne'
  unfold dividedGap at hgap
  have hcoef : 0 < -p.θ+p.β*D p l n := by
    linarith only [hgap,mul_neg_of_neg_of_pos hα hT']
  have hu := (secant_deriv_iff hp hk w).mp ht
  have hL := heightD_left p w.pos w.lower
  have hN := heightD_right p w.high w.upper
  have hs {y : ℝ} (hy : 0 < y) : 0 < Sd p y := div_pos (mul_pos hk (S_pos p hy)) hy
  have ha {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) : poleD p y < 0 := by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (S_pos p hy))
      (add_pos (mul_pos hk hA) (mul_pos hq hy))) (mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  have h₁ := mul_lt_mul_of_pos_left
    ((div_neg_of_pos_of_neg (hs w.pos) hL).trans (div_pos (hs w.high) hN)) hcoef
  have h₂ := mul_lt_mul_of_neg_left
    ((div_neg_of_neg_of_pos (ha w.high w.upper.ne') hN).trans
      (div_pos_of_neg_of_neg (ha w.pos w.lower.ne) hL)) hα
  have h₃ := mul_lt_mul_of_pos_left hu hβ
  unfold Saddle.slope regularD
  unfold secantD at h₃
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem at_crossing (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hS : 1 < b.S) (w : Pair p l n) (he : W p l = W p n)
    (hn : D p l n < 0) (ht : threshold p ≤ p.p ∨ b.u ≤ scaleRatio p*level p) :
    Saddle.slope p l < Saddle.slope p n := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hA := hp.1
  have hα := shift_residue h hd
  have hβ := beta_pos h hS
  have hT := pole_compare hp hk w
  have hSd : S p l < S p n := Real.rpow_lt_rpow w.pos.le (w.lower.trans w.upper) hk
  have he' := w.gap hp hq hk
  rw [he,sub_self] at he'
  have hgap := (mul_eq_zero.mp he'.symm).resolve_left (sub_pos.mpr hSd).ne'
  unfold dividedGap at hgap
  have htest : threshold p ≤ p.p ∨ -D p l n ≤ level p := by
    rcases ht with ht | ht
    · exact .inl ht
    right
    have hpos : 0 < scaleRatio p := by
      unfold scaleRatio
      linarith only [hβ,div_neg_of_neg_of_pos hα hA]
    apply le_of_mul_le_mul_left _ hpos
    apply le_trans _ ht
    have h₁ := mul_lt_mul_of_neg_left hT hα
    rw [h.u_eq,scaleRatio]
    field_simp
    linarith only [h₁,show p.A*(-p.θ+p.β*D p l n+p.α*T p l n)=0 by rw [hgap,mul_zero]]
  exact crossing_of_decrease hp h hd hS w he (secant_decreases hp hk w hn htest)

theorem duration_of_crossings (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hF : F p p.A ≤ 0)
    (ht : ∀ {l n}, Pair p l n → W p l = W p n → Saddle.slope p l < Saddle.slope p n)
    (z : Flights p) : z.e.duration < z.i.duration := by
  have hq₁ : -1 < p.q := by have := h.q ▸ b.q_pos; linarith
  have cross : Excursion.Crossings z.i z.e := by
    refine ⟨fun x hx => (left_regular hp hq₁ z hx).differentiableAt,
      fun x hx => (right_regular hp hq₁ z hx).differentiableAt,?_⟩
    intro x hx he
    have hi : x ∈ Ioc 0 z.i.h := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hr : x ∈ Ioc 0 z.e.h := ⟨hx.1,hx.2.trans (min_le_right _ _)⟩
    obtain ⟨hl,hlA,hh₁⟩ := z.left x hi
    obtain ⟨hAn,hh₂⟩ := z.right x hr
    have w : Pair p (z.l x) (z.n x) := ⟨hl,hlA,hAn,hh₁.trans hh₂.symm⟩
    rw [(left_regular hp hq₁ z hi).deriv,(right_regular hp hq₁ z hr).deriv]
    exact ht w he
  obtain ⟨sw,_⟩ := cross.single_switch z.common.symm
  apply sw.dilation z.common.symm
  intro x y h₁ h₂ h₃
  have hx : x ∈ Ioc 0 z.i.h := ⟨sw.pos.trans h₁,h₂.le.trans h₃⟩
  have hy : y ∈ Ioc 0 z.i.h := ⟨hx.1.trans h₂,h₃⟩
  have hh := flight_ratio h hp hF hd z hx hy h₂
  have hpos := z.restoring_left (shift_residue h hd).le x hx
  change W p (z.l y)/(y-sw.c) < W p (z.l x)/(x-sw.c)
  rw [div_lt_div_iff₀ (sub_pos.mpr (h₁.trans h₂)) (sub_pos.mpr h₁)]
  change W p (z.l y)/y < W p (z.l x)/x at hh
  rw [div_lt_div_iff₀ hy.1 hx.1] at hh
  apply lt_of_mul_lt_mul_right _ hx.1.le
  linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr h₁),
    mul_pos hpos (mul_pos sw.pos (sub_pos.mpr h₂))]

theorem high_duration_bound (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hS : 1 < b.S) (hq : 1/3 < p.q) (hm : index p ≤ p.A)
    (ht : threshold p ≤ p.p ∨ b.u ≤ scaleRatio p*level p) (z : Flights p) :
    z.e.duration < z.i.duration := by
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hF := initial_nonpos hp hq' hk
    ((div_le_div_of_nonneg_left hk.le hq' (by linarith : p.q ≤ 1+p.q)).trans hm)
  exact duration_of_crossings hp h hd hF
    (fun w he => at_crossing hp h hd hS w he (high_pair hp hk hq hm w) ht) z

def largeRadius (p : Params) := 2*(1+2*index p)/(3+index p)

theorem index_le_large (hk : 0 < p.k) (hq : 1/3 < p.q) : index p ≤ largeRadius p := by
  have hq' : 0 < p.q := by linarith
  have hm' : 0 < index p := div_pos hk hq'
  have hm : index p ≤ 2 := (div_le_iff₀ hq').mpr (by unfold Params.k; linarith)
  rw [largeRadius,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1+index p by positivity)]

theorem high_unique (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hq : 1/3 < p.q)
    (ht : largeRadius p ≤ p.A ∨
      index p < p.A ∧ 1+1/level p ≤ b.ρ*b.S/p.A)
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton := by
  rcases le_or_gt b.S 1 with hs | hs
  · exact (Positive.Side.of_regular hr).unique_of_criterion h hd
      (b.criterion_of_le ((sub_nonpos.mpr hs).trans hd.le))
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  rcases ht with ht | ⟨hm,ht⟩
  · exact hr.of_duration (.inr (high_duration_bound hp h hd hs hq ((index_le_large hk hq).trans ht)
      (.inl ((threshold_eq hp hq' hk).mpr ht))))
  have hA := hp.1
  have hM : 0 < index p := div_pos hk hq'
  have hL : 0 < level p := by rw [level_eq hp hq' hk]; positivity
  have hrat : b.u ≤ scaleRatio p*level p := by
    rw [scaleRatio_eq h,mul_assoc]
    have hh : 1 ≤ (b.ρ*b.S/p.A-1)*level p := (div_le_iff₀ hL).mp (by linarith only [ht])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh b.u_pos.le
  exact hr.of_duration (.inr (high_duration_bound hp h hd hs hq hm.le (.inr hrat)))

/-- Coefficient bounds for any nonsingleton nest in the one-direction region. -/
theorem opposite_bounds (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    {m : Plane} (hr : RegularNest p m) (hn : ¬ (p.field.nest m).Subsingleton) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ b.cutoff^2 < b.S ∧
      (0 < b.d → 1/3 < p.q ∧ ¬ b.criterion ∧ p.A < largeRadius p ∧
        (index p < p.A → b.ρ*b.S/p.A < 1+1/level p)) := by
  obtain ⟨b,h,hcut,hc'⟩ := remaining hp hc hr hn
  refine ⟨b,h,hcut,?_⟩
  intro hd
  obtain ⟨hq,hc'⟩ := hc' hd
  exact ⟨hq,hc',lt_of_not_ge (fun hh => hn (high_unique hp h hd hq (.inl hh) hr)),
    fun hi => lt_of_not_ge (fun hh => hn (high_unique hp h hd hq (.inr ⟨hi,hh⟩) hr))⟩

end
end FourCycles.One
