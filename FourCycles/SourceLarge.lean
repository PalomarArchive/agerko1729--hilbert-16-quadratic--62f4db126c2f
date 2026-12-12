module

public import FourCycles.SourceGap
public import FourCycles.SourceOblique

@[expose] public section

/-!
# Exclusion of the last high-index source pair (§11.2)

Convexity forces a large pole contribution on the left. Its
contribution to the right primitive then exceeds the entire
positive part. The comparison uses squared and cubed bounds
so that irrational constants are unnecessary.
-/
noncomputable section
open Set
namespace FourCycles.Saddle.Source.Counterpair
variable {p : Params} {s : Source p} {l y : ℝ} (h : s.Counterpair l y)
include h

theorem primitive_small : (F p y)^2 ≤ (F p p.A)^2 := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have hz := height_pos p hp h.y_pos h.high.ne'
  rw [height_eq p (by linarith [h.q])] at hz
  have ha := s.hp.1
  have hk := s.hk
  have hq := s.hq
  have hγ := gamma_pos p s.hp
  have hy := h.y_pos
  have hS := S_pos p hy
  have hb : 2*S p y < F p p.A := by
    have h' : p.γ < n p := lt_add_of_pos_left _ (mul_pos hk s.hp.2.1)
    have hv : 0 < p.γ*F p p.A := pos_of_mul_pos_left
      ((mul_pos (mul_pos (by norm_num) s.n_pos) hS).trans h.section_bound.2) h.rpos.le
    apply (mul_lt_mul_iff_right₀ hγ).mp
    linarith only [h.section_bound.2,mul_lt_mul_of_pos_right h' hS,
      mul_lt_mul_of_pos_left h.ratio_one hv,mul_pos hγ hS]
  have hc : -2 < K p y := by
    have h₁ : -2 < -1/p.k := (lt_div_iff₀ hk).mpr (by linarith only [h.k])
    have h₂ : p.A/((1+p.q)*y^2) ≤ (1-p.A)/(p.q*y) := by
      have h₃ : p.q*y ≤ (1+p.q)*y^2 :=
        (mul_le_mul_of_nonneg_left (show y ≤ y^2 by nlinarith only [h.tail.2]) hq.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      exact (div_le_div_of_nonneg_left ha.le (by positivity) h₃).trans
        ((div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith only [h.small]))
    unfold K
    linarith only [h₁,h₂]
  have hf : -F p p.A < F p y := by
    change -F p p.A < S p y*K p y
    linarith only [hb,mul_lt_mul_of_pos_left hc hS]
  linarith only [mul_pos hz (show 0 < F p p.A+F p y by linarith only [hf])]

theorem potential_cap : 99/100*(-p.α)*(1-2*p.q) < 2*p.q*p.β*(scaleK p y)^2/y := by
  let k := scaleK p y
  have hk : 0 < k := h.kpos
  have hq := s.hq
  have hsig := h.sig
  have hy := h.y_pos
  have ha := s.hp.1
  have hS := S_pos p ha
  have hp := h.pot.trans (potential_lt s h.Q (by linarith [h.small]) h.high h.primitive_small)
  let c := ((p.A/S p p.A)^2*(2*p.q))*(1-2*p.q)
  have hc : 0 < c := by unfold c;positivity
  have he : c*(p.β/(1-2*p.q)*((S p y)^2/y) +
      p.α/(2*p.q)*((S p p.A)^2/p.A^2-(S p y)^2/y^2)) =
      2*p.q*p.β*k^2/y + p.α*(1-2*p.q)*(1-(k/y)^2) := by
    unfold c k scaleK
    field_simp
  have hv := he ▸ mul_pos hc hp
  have hu : k/y ≤ 1/10 := (div_le_iff₀ hy).mpr (by
    change scaleK p y ≤ _
    linarith only [h.scale_small,h.ratio_one,h.tail.2])
  have h₁ : (k/y)^2 ≤ 1/100 := by
    linarith only [pow_le_pow_left₀ (div_pos hk hy).le hu 2]
  change _ < 2*p.q*p.β*k^2/y
  linarith only [hv,mul_le_mul_of_nonneg_left h₁ (mul_pos (neg_pos.mpr s.α) hsig).le]

theorem pole_cap : 9/10*(1-2*p.q)*(s.rho y)^2*(gapL p l)^3*(1+l) <
    2*(scaleK p y)^2*(portion p l)^2 := by
  let u := portion p l
  let d := gapL p l
  let K := scaleK p y
  let r := s.rho y
  let b := p.β*p.q/y
  have hu : 0 < u := h.u_pos
  have hd : 0 < d := h.gap_pos
  have hr : 0 < r := h.rpos
  have hl : 0 < 1+l := by linarith [h.low.1]
  have hb : 0 < b := div_pos (mul_pos s.hβ s.hq) h.y_pos
  have h₁ : 15/16*b*r^2 < -p.α*poleL p l := by
    have he : b*r^2 < deficit p y := by simpa only [b,r,mul_one_div] using h.deficit_size
    linarith only [he,h.pole_part]
  have h₂ : 15/16*b*r^2*(1+l)*d^3 < -p.α*u^2 := by
    have hv : p.k+p.q*u < 1 := by
      have hh := mul_lt_mul_of_pos_left (show u < 1 from h.u_one) s.hq
      unfold Params.k
      linarith only [hh]
    have he : poleL p l*((1+l)*d^3) = u^2*(p.k+p.q*u) := h.pole_form
    linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hl (pow_pos hd 3)),
      congrArg (fun z => p.α*z) he,
      mul_lt_mul_of_pos_left hv (mul_pos (neg_pos.mpr s.α) (sq_pos_of_pos hu))]
  have h₃ : 99/100*(-p.α)*(1-2*p.q) < 2*b*K^2 := by
    have he : 2*p.q*p.β*(scaleK p y)^2/y = 2*b*K^2 := by unfold b K;ring
    exact h.potential_cap.trans_eq he
  apply (mul_lt_mul_iff_right₀ hb).mp
  change b*(9/10*(1-2*p.q)*r^2*d^3*(1+l)) < b*(2*K^2*u^2)
  have hs := h.sig
  linarith only [mul_lt_mul_of_pos_right h₂ hs,mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hu),
    show 0 < b*(1-2*p.q)*r^2*d^3*(1+l) by positivity]

theorem impossible : False := by
  let u := portion p l
  let d := gapL p l
  let K := scaleK p y
  let r := s.rho y
  let B := share p l
  let H := 1+l
  let σ := 1-2*p.q
  have hu : 0 < u := h.u_pos
  have hd : 0 < d := h.gap_pos
  have hr : 0 < r := h.rpos
  have hH : 0 < H := by unfold H;linarith [h.low.1]
  have hK : 0 < K := h.kpos
  have hB : 0 < B := h.share_pos
  have hσ : 0 < σ := h.sig
  have h₁ : 9/10*σ*r^2*d^3*H < 2*K^2*u^2 := h.pole_cap
  have h₂ : 2*K*u*B < r*d^2*H := h.strong_gap
  have h₃ : 81/50*σ^2*r*B^3 < K*u*H := by
    apply (mul_lt_mul_iff_right₀ (show 0 < K^3*u^3 by positivity)).mp
    have ha := pow_lt_pow_left₀ h₁ (by positivity) (show (2:ℕ) ≠ 0 by norm_num)
    have hb := pow_lt_pow_left₀ h₂ (by positivity) (show (3:ℕ) ≠ 0 by norm_num)
    linarith only [mul_lt_mul_of_pos_right ha hH,mul_lt_mul_of_pos_right hb (mul_pos (sq_pos_of_pos hσ) hr)]
  have h₄ : u/2 < B^3 := by
    have hi : 1/4 < u := h.portion_large
    have hj : u < B^2 := h.share_sq
    have hbig : 1/2 < B := by nlinarith only [hB,hi,hj]
    linarith only [mul_lt_mul_of_pos_right hj hB,mul_lt_mul_of_pos_right hbig hu]
  have h₅ : 2/3*K < 9/25*σ^2*r := h.scale_bound
  have h₆ : H < 3/2 := by unfold H;linarith only [h.low.2,h.small]
  linarith only [h₃,mul_lt_mul_of_pos_left h₄ (mul_pos (sq_pos_of_pos hσ) hr),
    mul_lt_mul_of_pos_right h₅ hu,mul_lt_mul_of_pos_left h₆ (mul_pos hK hu)]

end FourCycles.Saddle.Source.Counterpair

namespace FourCycles.Saddle
namespace Waves
variable {p : Params} {l m n r : ℝ} (a : Waves p l n r)
    (hr : SourceRows p l n m) (s : Source p)
include hr s

theorem large_no_bad (hq : 1/3 ≤ p.q) (hQ : p.q < 1/2)
    (hA : p.A < p.k/(1+p.q)) (hC : p.q/(1-2*p.q)^2 ≤ p.C) (i j μ : ℝ) :
    ¬ a.i.Bad a.e i j μ := by
  intro b
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have h := a.left_spec hr hp b.right
  have hl : left p j ∈ Ioo 0 p.A := ⟨hr.low.1.trans_le h.1,h.2⟩
  have hy := (a.right_spec hr hp b.left).1
  have hpos := a.exterior_pos hr hp b.right
  have hforce := b.force
  rw [a.wi,a.we,Function.comp_apply,Function.comp_apply] at hforce
  rw [a.we,Function.comp_apply] at hpos
  have hs := b.eqn
  rw [a.si,a.se,Function.comp_apply,Function.comp_apply] at hs
  have hle := b.curvature
  rw [(a.interior_d hr s b.left).deriv,(a.exterior_d hr s b.right).deriv] at hle
  have hcurv := pos_of_mul_pos_right ((s.left hl).2.trans_le hle) b.pos.le
  have hc : s.curvature (left p j) < s.curvature (right p i) :=
    hle.trans_lt (mul_lt_of_lt_one_left hcurv b.one)
  have hv : W p (left p j)*s.curvature (left p j) ≤ W p (right p i)*s.curvature (right p i) := by
    rw [hforce]
    linarith only [mul_le_mul_of_nonneg_left hle hpos.le]
  exact (show s.Counterpair (left p j) (right p i) from
    ⟨hq,hQ,hA,hC,hl,hy,hs.symm,hc,hv,a.potential_pos hr s.hp hQ b⟩).impossible

end Waves

theorem large_source_test {p : Params} (hi : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hQ : p.q < 1/2) (hC : p.q/(1-2*p.q)^2 ≤ p.C) : WaveTest p := by
  rcases le_or_gt (p.k/(1+p.q)) p.A with hA | hA
  · exact nonpositive_test hi ha hq hA
  intro l n m r hr hm a
  obtain ⟨s⟩ := source_of_match hi ha hm (.inl hq)
  have hc := a.curved hr s
  have hj := a.joined hr (p.saddleRange_of_cases (.inl hi))
  exact ⟨fun x hx => (hc.cap x hx).trans hc.quarter,hj.order hc (a.large_no_bad hr s hq hQ hA hC)⟩

end FourCycles.Saddle

namespace FourCycles.Params
variable {p : Params} {m : Plane}

/-- Lemma 11.5, including parameters at the exceptional coefficient. -/
theorem source_large_two (hi : p.indefinite) (hq : 1/3 ≤ p.q) (hQ : p.q < 1/2)
    (hm : p.field.eval m = 0) (hy : p.A < m.2) (hC : p.q/(1-2*p.q)^2 ≤ p.C) :
    (p.field.nest m).encard ≤ 2 := by
  apply source_radial_two hi hq hm hy
  intro c hc hd _ ha hα
  exact Saddle.large_source_test ha hα (hc.symm ▸ hq) (hc.symm ▸ hQ) (by rwa [hc,hd])

/-- The high-index indefinite source reduces solely to the below-root node bound. -/
theorem high_source_no_four (H : Definite.Below) (hi : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) : ¬p.field.upperFour := by
  intro hf
  obtain ⟨hQ,hC,_⟩ := Oblique.high_source_remaining H hi ha hq hf
  obtain ⟨m,hm,_,hnum⟩ := hf
  have he := ((disk_marks p.field).subset_good (Perko.Chart.strong_mark hnum)).1
  have hy := (source_remaining hi ha hq hm hnum).2.1
  have hv := (hnum.trans (p.field.hyperbolic_count m)).trans (source_large_two hi hq hQ he hy hC)
  norm_num at hv

end FourCycles.Params
