module

public import FourCycles.JacobiReference

@[expose] public section

/-!
# Interior speed ratio and slope minimum (§14)

The first-zero test is proved in partial duration. The remaining
height estimates use a primitive of the force, with the convention
that the area vanishes at the turn.
-/

noncomputable section

namespace FourCycles.Jacobi

open Real Set Filter
open scoped Topology

variable {tE tiEE teEE T : ℝ}

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def heightOf := a.Y ∘ a.s

def flux (t : ℝ) := a.p t*a.n t/a.L t

theorem flux_pos {t : ℝ} (ht : t ∈ Ioc 0 T) : 0 < a.flux t := by
  obtain ⟨hp, hn⟩ := a.positive ht
  exact div_pos (mul_pos hp hn) (add_pos hp hn)

theorem height_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.heightOf (-a.flux t) t := by
  have hh := a.out_mem ht
  convert! (a.height _ ⟨hh.1, hh.2.trans_eq a.duration.symm⟩).comp t (a.times ht).1 using 1
  simp only [flux, L, Pi.add_apply, show i.vel (a.s t) = a.p t from rfl]
  ring

theorem product_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (a.p*a.n) ((2*a.W (a.heightOf t) - (a.p t-a.n t)*a.m t)*a.flux t) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! (a.speeds ht).1.mul (a.speeds ht).2 using 1
  simp only [flux, L, m, heightOf, Pi.add_apply, Function.comp_apply]
  field_simp
  ring

private theorem first_zero {x : ℝ} (hx : x ∈ Ioo 0 T) (hn : a.m x ≤ 0) :
    ∃ t ∈ Ioo 0 T, a.m t = 0 ∧ deriv a.m t ≤ 0 ∧ ∀ r ∈ Ioo 0 t, 0 < a.m r := by
  let f := Function.update a.m 0 (1/3)
  have he : ∀ t, 0 < t → f t = a.m t := fun t ht => Function.update_of_ne ht.ne' _ _
  have h₀ : 0 < f 0 := by simp [f]
  have hc : ContinuousOn f (Icc 0 x) := Response.Order.extend
    (fun _ h => (a.m_deriv ⟨h.1, h.2.trans_lt hx.2⟩).continuousAt.continuousWithinAt) a.m_limit
  let S := Icc 0 x ∩ f ⁻¹' Iic 0
  have hs : IsCompact S := hc.lowerSemicontinuousOn.isCompact_inter_preimage_Iic isCompact_Icc 0
  obtain ⟨y, hy, hmin⟩ := hs.exists_isLeast (show S.Nonempty from
    ⟨x, ⟨hx.1.le, le_rfl⟩, (he _ hx.1).trans_le hn⟩)
  have hp : 0 < y := hy.1.1.lt_of_ne (by rintro rfl; exact h₀.not_ge hy.2)
  have hm : a.m y = 0 := by
    obtain ⟨q, hq, hv⟩ := intermediate_value_Icc' hp.le (hc.mono (Icc_subset_Icc_right hy.1.2))
      ⟨hy.2, h₀.le⟩
    have h := hmin ⟨⟨hq.1, hq.2.trans hy.1.2⟩, hv.le⟩
    rwa [le_antisymm hq.2 h, he y hp] at hv
  have hfirst : ∀ r ∈ Ioo 0 y, 0 < a.m r := by
    intro r hr
    by_contra! hh
    exact hr.2.not_ge (hmin ⟨⟨hr.1.le, hr.2.le.trans hy.1.2⟩, (he _ hr.1).trans_le hh⟩)
  have ht : y ∈ Ioo 0 T := ⟨hp, hy.1.2.trans_lt hx.2⟩
  refine ⟨y, ht, hm, ?_, hfirst⟩
  by_contra! hh
  have hd : deriv (-a.m) y < 0 := by rw [(a.m_deriv ht).differentiableAt.hasDerivAt.neg.deriv]; exact neg_neg_of_pos hh
  obtain ⟨z, hz, hi⟩ := ((falls hd).and (Ioo_mem_nhdsLT hp)).exists
  exact (neg_lt_neg_iff.mp hz).not_ge (hm.symm ▸ (hfirst _ hi).le)

theorem contact {t : ℝ} (ht : t ∈ Ioo 0 T) (hm : a.m t = 0) (hd : deriv a.m t ≤ 0) :
    a.input t < 0 ∧ a.W (a.heightOf t)^2 + a.input t * (a.p t*a.n t) ≤ 0 := by
  have h := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive h
  have hb := sub_pos.mpr (a.inequality h)
  have hz := (a.z_mem h).1
  rw [(a.m_deriv ht).deriv, hm, div_le_iff₀ (mul_pos (by norm_num) hz), zero_mul] at hd
  unfold z at hd
  field_simp at hd
  have hi : a.input t*(a.p t-a.n t)^2 + a.p t*a.n t ≤ 0 := by
    unfold input
    nlinarith only [hd]
  have hl : a.input t < 0 := neg_of_mul_neg_left
    (show a.input t * (a.p t-a.n t)^2 < 0 by linarith only [hi, mul_pos hp hn]) (sq_nonneg _)
  have he : a.W (a.heightOf t)*(a.p t-a.n t) = a.p t*a.n t := by
    unfold m at hm
    rw [sub_eq_zero, eq_div_iff (mul_pos hp hn).ne', one_mul] at hm
    exact hm.symm
  refine ⟨hl, nonpos_of_mul_nonpos_left ?_ (sq_pos_of_pos hb)⟩
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hi (mul_pos hp hn).le, congrArg (·^2) he]

/-- A positive force-area test at all negative slopes gives the
interior speed monotonicity of §14. -/
theorem speed_decreasing {Q : ℝ → ℝ} (hc : ContinuousOn Q (Ico 0 T)) (h₀ : Q 0 = 0)
    (hf : ∀ t ∈ Ioo 0 T, HasDerivAt Q (a.W (a.heightOf t)*a.flux t) t)
    (hbound : ∀ t ∈ Ioo 0 T, a.input t < 0 → 0 ≤ a.W (a.heightOf t)^2 + 2*a.input t*Q t) :
    ∀ t ∈ Ioo 0 T, deriv a.u t < 0 := by
  intro t ht
  have hm : 0 < a.m t := by
    by_contra! hn
    obtain ⟨x, hx, he, hd, hpos⟩ := a.first_zero ht hn
    obtain ⟨hi, hh⟩ := a.contact hx he hd
    let f := fun y => 2*Q y - a.p y*a.n y
    have hi' : Icc (0:ℝ) x ⊆ Ico 0 T := fun _ hu => ⟨hu.1, hu.2.trans_lt hx.2⟩
    have hinc : StrictMonoOn f (Icc 0 x) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((continuousOn_const.mul (hc.mono hi')).sub
          ((a.p_cont.mul a.n_cont).mono (Icc_subset_Icc_right hx.2.le)))
      rw [interior_Icc]
      intro r hr
      have hv : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans hx.2⟩
      have hfd : HasDerivAt f ((a.p r-a.n r)*a.m r*a.flux r) r := by
        convert! ((hf _ hv).const_mul 2).sub (a.product_deriv hv) using 1
        ring
      change 0 < deriv f r
      rw [hfd.deriv]
      exact mul_pos (mul_pos (sub_pos.mpr (a.inequality (Ioo_subset_Ioc_self hv))) (hpos r hr))
        (a.flux_pos (Ioo_subset_Ioc_self hv))
    have hg := hinc ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1
    have hstart : f 0 = 0 := by simp [f, h₀, p, a.turn, turn_speed]
    rw [hstart] at hg
    change 0 < 2*Q x - a.p x*a.n x at hg
    linarith only [mul_neg_of_neg_of_pos hi hg, hh, hbound x hx hi]
  rw [(a.speed_deriv ht).deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (a.ratio_mem (Ioo_subset_Ioc_self ht)).1

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

/-- The primitive of the force above the cut. The height decreases
with the cut time. -/
structure Area where
  Q : ℝ → ℝ
  cont : ContinuousOn Q (Ico 0 T)
  zero : Q 0 = 0
  equation : ∀ t ∈ Ioo 0 T, HasDerivAt Q (a.W (a.heightOf t)*a.flux t) t

def areaOf {F : ℝ → ℝ} (hf : ∀ t ∈ Ico 0 T, HasDerivAt F (a.W (a.heightOf t)) (a.heightOf t)) :
    a.Area where
  Q := fun t => F (a.heightOf 0) - F (a.heightOf t)
  zero := sub_self _
  cont := by
    intro t ht
    have hu : a.s t ∈ Ioo 0 T := by
      rcases ht.1.eq_or_lt with rfl | hp
      · rw [a.turn]; exact ⟨i.C.turn.1, i.C.turn.2.trans_eq a.duration.symm⟩
      · have h := a.out_mem ⟨hp, ht.2⟩
        exact ⟨h.1, h.2.trans_eq a.duration.symm⟩
    have hy : ContinuousWithinAt a.heightOf (Ico 0 T) t :=
      (a.height _ hu).continuousAt.comp_continuousWithinAt ((a.cont.mono Ico_subset_Icc_self) t ht)
    exact continuousWithinAt_const.sub ((hf _ ht).continuousAt.comp_continuousWithinAt hy)
  equation := by
    intro t ht
    convert! ((hf t (Ioo_subset_Ico_self ht)).comp t (a.height_deriv ht)).const_sub (F (a.heightOf 0)) using 1
    ring

theorem input_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.input (-i.b (a.s t)*a.flux t) t := by
  convert! (i.rate.chain _ (a.out_mem ht)).comp t (a.times ht).1 using 1
  change _ = i.b (a.s t)*a.p t*(-a.n t/(a.p t+a.n t))
  simp only [flux, L, Pi.add_apply]
  ring

theorem load_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (a.W ∘ a.heightOf) (-a.input t*a.flux t) t := by
  convert! (a.force_deriv (a.out_mem ht)).comp t (a.times ht).1 using 1
  simp only [input, flux, L, Pi.add_apply, show i.vel (a.s t) = a.p t from rfl]
  ring

namespace Area

variable {a} (p : a.Area)

def test (t : ℝ) := a.W (a.heightOf t)^2 + 2*a.input t*p.Q t

/-- Area is positive even when the force becomes negative nearer the
section, by the returning kinetic energy equation. -/
theorem positive {t : ℝ} (ht : t ∈ Ioo 0 T) : 0 < p.Q t := by
  let f := fun s => p.Q s - a.n s^2/2
  have h : StrictMonoOn f (Ico 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (p.cont.sub (((a.n_cont.mono Ico_subset_Icc_self).pow 2).div_const 2))
    rw [interior_Ico]
    intro x hx
    have hd : HasDerivAt f (a.n x * a.flux x) x := by
      convert! (p.equation _ hx).sub (((a.speeds hx).2.pow 2).div_const 2) using 1
      simp only [flux, L, Pi.add_apply, heightOf, Function.comp_apply]
      ring
    change 0 < deriv f x
    rw [hd.deriv]
    exact mul_pos (a.positive (Ioo_subset_Ioc_self hx)).2 (a.flux_pos (Ioo_subset_Ioc_self hx))
  have h₀ : f 0 = 0 := by simp [f, p.zero, n, r, a.turn, turn_speed]
  have hd := h ⟨le_rfl, a.duration_pos⟩ (Ioo_subset_Ico_self ht) ht.1
  rw [h₀] at hd
  unfold f at hd
  linarith only [hd, sq_nonneg (a.n t)]

theorem derivative {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt p.test (2*deriv a.input t*p.Q t) t := by
  convert! ((a.load_deriv ht).pow 2).add
    (((a.input_deriv ht).differentiableAt.hasDerivAt.const_mul 2).mul (p.equation _ ht)) using 1
  simp only [Function.comp_apply]
  ring

/-- Only the interval of negative slopes must have the valley
shape. If no slope is negative, no minimum estimate is needed. -/
def minimum (u : ℝ) := u ∈ Ioo 0 T ∧ ∀ t ∈ Ioo 0 T, a.input t < 0 →
    (∀ s ∈ Ioo t u, deriv a.input s ≤ 0) ∧ (∀ s ∈ Ioo u t, 0 ≤ deriv a.input s)

theorem at_minimum {u t : ℝ} (hm : minimum (a := a) u) (ht : t ∈ Ioo 0 T) (hneg : a.input t < 0) :
    p.test u ≤ p.test t := by
  have h := hm.2 t ht hneg
  rcases lt_trichotomy t u with hlt | rfl | hgt
  · have hs : Icc t u ⊆ Ioo 0 T := fun _ hx => ⟨ht.1.trans_le hx.1, hx.2.trans_lt hm.1.2⟩
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope p.test (fun x => 2*deriv a.input x*p.Q x) hlt
      (fun x hx => (p.derivative (hs hx)).continuousAt.continuousWithinAt)
      (fun x hx => p.derivative (hs (Ioo_subset_Icc_self hx)))
    have hv := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ) ≤ 2) (h.1 r hr)) (p.positive (hs (Ioo_subset_Icc_self hr))).le
    rwa [he, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, sub_nonpos] at hv
  · rfl
  · have hs : Icc u t ⊆ Ioo 0 T := fun _ hx => ⟨hm.1.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
    obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope p.test (fun x => 2*deriv a.input x*p.Q x) hgt
      (fun x hx => (p.derivative (hs hx)).continuousAt.continuousWithinAt)
      (fun x hx => p.derivative (hs (Ioo_subset_Icc_self hx)))
    have hv := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.2 r hr))
      (p.positive (hs (Ioo_subset_Icc_self hr))).le
    rwa [he, le_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_nonneg] at hv

theorem decrease (hm : (∃ t ∈ Ioo 0 T, a.input t < 0) →
    ∃ u, minimum (a := a) u ∧ 0 ≤ p.test u) : ∀ t ∈ Ioo 0 T, deriv a.u t ≤ 0 := by
  have hb : ∀ t ∈ Ioo 0 T, a.input t < 0 → 0 ≤ p.test t := by
    intro t ht hl
    obtain ⟨u, hu, hpos⟩ := hm ⟨t, ht, hl⟩
    exact hpos.trans (p.at_minimum hu ht hl)
  exact fun t ht => (a.speed_decreasing p.cont p.zero p.equation hb t ht).le

end Area

end Visits


/-- The interior speed argument. A finite extension
beyond the turn with positive terminal `Φ` suffices. `F` is the
primitive of `G L` from the slope minimum. -/
structure Restoration where
  b : ℝ
  G : ℝ → ℝ
  Φ : ℝ → ℝ
  L : ℝ → ℝ
  F : ℝ → ℝ
  range : 0 < b
  pos : ∀ t ∈ Icc 0 b, 0 < G t
  density : ∀ t ∈ Ioo 0 b, 0 ≤ L t
  height : ContinuousOn Φ (Icc 0 b)
  hd : ∀ t ∈ Ioo 0 b, HasDerivAt Φ (L t) t
  primitive : ContinuousOn F (Icc 0 b)
  eqArea : ∀ t ∈ Ioo 0 b, HasDerivAt F (G t*L t) t
  initial : F 0 = 0
  last : 0 < Φ b
  tangent : ∀ t ∈ Icc 0 b, G 0+Φ 0 ≤ G t+Φ t

namespace Restoration

variable (p : Restoration)

private theorem rises {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, 0 ≤ d ∧ HasDerivAt f d x) : MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
  · rw [interior_Icc]
    intro x hx
    obtain ⟨_, _, h⟩ := hd x hx
    exact h.differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx
  obtain ⟨_, h, he⟩ := hd x hx
  rwa [he.deriv]

theorem height_mono : MonotoneOn p.Φ (Icc 0 p.b) :=
  rises p.height (fun _ h => ⟨_, p.density _ h, p.hd _ h⟩)

theorem area_mono : MonotoneOn p.F (Icc 0 p.b) := rises p.primitive (fun _ h =>
  ⟨_, mul_nonneg (p.pos _ (Ioo_subset_Icc_self h)).le (p.density _ h), p.eqArea _ h⟩)

theorem gap (h : 2*p.F p.b < p.G 0 ^2) : p.Φ p.b < p.G 0+p.Φ 0 := by
  by_contra! hn
  have hp := p.pos 0 ⟨le_rfl, p.range.le⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc p.range.le p.height
    (show p.G 0+p.Φ 0 ∈ Icc (p.Φ 0) (p.Φ p.b) from ⟨by linarith only [hp], hn⟩)
  let g := fun x => 2*p.F x + (p.G 0+p.Φ 0-p.Φ x)^2
  have hm : MonotoneOn g (Icc 0 p.b) := by
    apply rises ((continuousOn_const.mul p.primitive).add ((continuousOn_const.sub p.height).pow 2))
    intro x hx
    have hi := p.tangent _ (Ioo_subset_Icc_self hx)
    refine ⟨2*p.L x*((p.G x+p.Φ x)-(p.G 0+p.Φ 0)),
      mul_nonneg (mul_nonneg (by norm_num) (p.density _ hx)) (sub_nonneg.mpr hi), ?_⟩
    convert! ((p.eqArea _ hx).const_mul 2).add (((p.hd _ hx).const_sub (p.G 0+p.Φ 0)).pow 2) using 1
    ring
  have h₁ := hm ⟨le_rfl, p.range.le⟩ hz hz.1
  have h₂ := p.area_mono hz ⟨p.range.le, le_rfl⟩ hz.2
  unfold g at h₁
  rw [p.initial, he] at h₁
  nlinarith only [h₁, h₂, h]

def restored (ρ x : ℝ) := p.F x + ρ*(p.Φ x^2-p.Φ 0^2)/2

theorem force_pos {ρ x : ℝ} (h : 2*p.F p.b < p.G 0^2) (hr : ρ ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc 0 p.b) : 0 < p.G x+ρ*p.Φ x := by
  have hi := p.height_mono hx ⟨p.range.le, le_rfl⟩ hx.2
  linarith only [p.gap h, p.tangent x hx, mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hr.2.le),
    mul_pos hr.1 p.last]

theorem restoring {ρ : ℝ} (h : 2*p.F p.b < p.G 0^2) (hr : ρ ∈ Ioo (0:ℝ) 1) :
    MonotoneOn (p.restored ρ) (Icc 0 p.b) := by
  apply rises (p.primitive.add ((continuousOn_const.mul
    ((p.height.pow 2).sub continuousOn_const)).div_const 2))
  intro x hx
  have hp := p.force_pos h hr (Ioo_subset_Icc_self hx)
  refine ⟨(p.G x+ρ*p.Φ x)*p.L x, mul_nonneg hp.le (p.density _ hx), ?_⟩
  convert! (p.eqArea _ hx).add (((((p.hd _ hx).pow 2).sub_const (p.Φ 0^2)).const_mul ρ).div_const 2) using 1
  ring

theorem strict {ρ x : ℝ} (h : 2*p.F p.b < p.G 0^2) (hr : ρ ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc 0 p.b) :
    2*(1-ρ)*p.restored ρ x < (p.G 0+ρ*p.Φ 0)^2 := by
  have hg := p.gap h
  have hm := p.restoring h hr hx ⟨p.range.le, le_rfl⟩ hx.2
  have hi : (1-ρ)*p.Φ p.b^2 < (p.G 0+p.Φ 0)^2 := by
    exact (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hr.1.le)).trans_lt
      ((sq_lt_sq₀ p.last.le (p.last.trans hg).le).mpr hg)
  unfold restored at hm ⊢
  nlinarith only [mul_lt_mul_of_pos_left h (sub_pos.mpr hr.2), mul_lt_mul_of_pos_left hi hr.1,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hr.2.le)]

theorem test {i : SingularFlight tE tiEE} {a : Visits i T} (q : a.Area) {u α ρ x : ℝ}
    (h : 2*p.F p.b < p.G 0^2) (hr : ρ ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc 0 p.b) (ha : 0 < α)
    (hW : a.W (a.heightOf u) = α*(p.G 0+ρ*p.Φ 0)) (hs : a.input u = -α*(1-ρ))
    (hq : q.Q u = α*p.restored ρ x) : 0 < q.test u := by
  rw [Visits.Area.test, hW, hs, hq]
  nlinarith only [mul_lt_mul_of_pos_left (p.strict h hr hx) (sq_pos_of_pos ha)]

end Restoration


namespace Restoration

/-- Tangent and power bounds after the position change `v = 1-Z/X`.
Here `M = A q / (Z L(Z) G(Z))` and `r = N/C`. -/
structure Tangent (p : Restoration) where
  A : ℝ
  B : ℝ
  q : ℝ
  r : ℝ
  M : ℝ
  range : p.b ≤ 1
  positive : 0 < A
  coeff : 0 < B
  mass : 0 < M
  ratio : q ∈ Ioo (0:ℝ) 1
  scale : q+r ≤ M*p.G 0^2
  pair : (A/(1+B) ≤ 5/4 ∧ 2 ≤ r) ∨
    (A/(1+B) ≤ 3/2 ∧ 1/(1+B) ≤ 1-A/(1+B)/2 ∧ 2/3+4*q/3 ≤ r)
  majorant : ∀ v ∈ Ioo 0 p.b, M*(p.G v*p.L v) ≤ A*((1-v+A*v)*(q*(1-v)+v)/(1+B*v)^4)

namespace Tangent

variable {p : Restoration} (h : Tangent p)

def η := 1/(1+h.B)

def u (v : ℝ) := (1+h.B)*v/(1+h.B*v)

def density (v : ℝ) := (1-v+h.A*v)*(h.q*(1-v)+v)/(1+h.B*v)^4

def poly (x : ℝ) := h.q*(x-x^2+x^3/3) + (1+h.A*h.q)*h.η*(x^2/2-x^3/3) + h.A*h.η^2*x^3/3

def integral (v : ℝ) := h.η * h.poly (h.u v)

def width := h.A/(1+h.B)

theorem poly_deriv (x : ℝ) : HasDerivAt h.poly
    (h.q*(1-x)^2 + (1+h.A*h.q)*h.η*x*(1-x) + h.A*h.η^2*x^2) x := by
  have hd := hasDerivAt_id x
  have h₂ := hasDerivAt_pow 2 x
  have h₃ := hasDerivAt_pow 3 x
  convert! ((((hd.sub h₂).add (h₃.div_const 3)).const_mul h.q).add
    (((h₂.div_const 2).sub (h₃.div_const 3)).const_mul ((1+h.A*h.q)*h.η))).add
      ((h₃.const_mul (h.A*h.η^2)).div_const 3) using 1
  ring

theorem derivative {v : ℝ} (hv : 0 ≤ v) : HasDerivAt h.integral (h.density v) v := by
  have hB := h.coeff
  have he : 0 < 1+h.B*v := by positivity
  have hu : HasDerivAt h.u ((1+h.B)/(1+h.B*v)^2) v := by
    convert! ((hasDerivAt_id v).const_mul (1+h.B)).div
      (((hasDerivAt_id v).const_mul h.B).const_add 1) he.ne' using 1
    simp only [id_eq]
    ring
  convert! ((h.poly_deriv (h.u v)).comp v hu).const_mul h.η using 1
  unfold density η u
  field_simp
  ring

theorem mass_bound : 2*h.M*p.F p.b ≤ 2*h.A*h.integral 1 := by
  have hm : MonotoneOn (fun v => h.A*h.integral v-h.M*p.F v) (Icc 0 p.b) := by
    apply rises
    · exact (continuousOn_const.mul (fun x hx => (h.derivative hx.1).continuousAt.continuousWithinAt)).sub
        (continuousOn_const.mul p.primitive)
    · intro x hx
      exact ⟨_, sub_nonneg.mpr (h.majorant x hx),
        ((h.derivative hx.1.le).const_mul h.A).sub ((p.eqArea _ hx).const_mul h.M)⟩
  have hh := hm ⟨le_rfl, p.range.le⟩ ⟨p.range.le, le_rfl⟩ p.range.le
  have h₀ : h.integral 0 = 0 := by simp [integral, poly, u]
  change h.A*h.integral 0 - h.M*p.F 0 ≤ h.A*h.integral p.b - h.M*p.F p.b at hh
  rw [h₀, p.initial] at hh
  have hu : MonotoneOn h.integral (Icc 0 1) := by
    apply rises (fun x hx => (h.derivative hx.1).continuousAt.continuousWithinAt)
    intro x hx
    refine ⟨_, ?_, h.derivative hx.1.le⟩
    have hx' := hx.1
    have hlt := sub_pos.mpr hx.2
    have hp := h.positive
    have hq := h.ratio.1
    unfold density
    positivity
  have he := hu ⟨p.range.le, h.range⟩ (show (1:ℝ) ∈ Icc 0 1 by norm_num) h.range
  linarith only [hh, mul_le_mul_of_nonneg_left he h.positive.le]

theorem value : 2*h.A*h.integral 1 = h.q*(2*h.width+h.width^2)/3 + h.width*h.η*(1+2*h.width)/3 := by
  have hc := h.coeff
  have he : h.u 1 = 1 := by simp [u, show 1+h.B ≠ 0 by positivity]
  rw [integral, he, poly]
  unfold width η
  ring

theorem scalar : 2*h.A*h.integral 1 < h.q + h.r := by
  rw [h.value]
  let x := h.width
  have he : h.η ∈ Ioo (0:ℝ) 1 := by
    have hc := h.coeff
    exact ⟨one_div_pos.mpr (by positivity), (div_lt_one (by positivity)).mpr (by linarith only [hc])⟩
  have hx : 0 < x := div_pos h.positive (by linarith only [h.coeff])
  change h.q*(2*x+x^2)/3+x*h.η*(1+2*x)/3 < h.q+h.r
  rcases h.pair with ⟨hx', hr⟩ | ⟨hx', hη, hr⟩
  · change x ≤ 5/4 at hx'
    have h₁ : 2*x+x^2 ≤ 65/16 := by nlinarith only [hx', pow_le_pow_left₀ hx.le hx' 2]
    have h₂ : x*h.η ≤ 5/4 := (mul_le_of_le_one_right hx.le he.2.le).trans hx'
    have h₃ : 1+2*x ≤ 7/2 := by linarith only [hx']
    nlinarith only [mul_le_mul_of_nonneg_left h₁ h.ratio.1.le, mul_le_mul h₂ h₃ (by positivity) (by norm_num),
      h.ratio.2, hr]
  · change x ≤ 3/2 at hx'
    change h.η ≤ 1-x/2 at hη
    have h₁ : 2*x+x^2 ≤ 21/4 := by nlinarith only [hx', pow_le_pow_left₀ hx.le hx' 2]
    have h₂ : x*h.η ≤ 1/2 := by nlinarith only [mul_le_mul_of_nonneg_left hη hx.le, sq_nonneg (x-1)]
    have h₃ : 1+2*x ≤ 4 := by linarith only [hx']
    nlinarith only [mul_le_mul_of_nonneg_left h₁ h.ratio.1.le, mul_le_mul h₂ h₃ (by positivity) (by norm_num),
      h.ratio.1, hr]

include h in
/-- Mass bound used to restore the affine part of the force. -/
theorem bound : 2*p.F p.b < p.G 0 ^2 := by
  have hv := h.mass_bound.trans_lt (h.scalar.trans_le h.scale)
  exact lt_of_mul_lt_mul_left (by nlinarith only [hv]) h.mass.le

end Tangent

end Restoration


namespace Restoration

/-- The fourth power in the tangent estimate is independent of
which chart is used. The upper projection needs `1 ≤ K`. -/
theorem powers {σ K y : ℝ} (hc : σ = 1 ∨ σ = -1 ∧ 1 ≤ K) (hK : 0 < K)
    (hy : 0 < y) (hpos : 0 < 1-σ*y) :
    (1-σ*y)^(σ*(4*K)) ≤ 1/(1+K*y)^4 := by
  let f := fun u : ℝ => (1-σ*u)^(-σ*K)
  have hs : σ^2 = 1 := by rcases hc with h | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have hp : ∀ u ∈ Icc 0 y, 0 < 1-σ*u := by
    intro u hu
    rcases hc with h | ⟨h, _⟩ <;> rw [h] at hpos ⊢ <;> linarith only [hpos, hu.1, hu.2]
  have hd : ∀ u ∈ Icc 0 y, HasDerivAt f (K*(1-σ*u)^(-σ*K-1)) u := by
    intro u hu
    convert! (Real.hasDerivAt_rpow_const (p := -σ*K) (Or.inl (hp u hu).ne')).comp u
      (((hasDerivAt_id u).const_mul σ).const_sub 1) using 1
    linear_combination -K*(1-σ*u)^(-σ*K-1)*hs
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope _ _ hy
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => hd _ (Ioo_subset_Icc_self hx))
  have hr : 1 ≤ (1-σ*u)^(-σ*K-1) := by
    rcases hc with h | ⟨h, hi⟩
    · have hh := Real.rpow_le_rpow_of_exponent_ge (hp _ (Ioo_subset_Icc_self hu))
        (show 1-σ*u ≤ 1 by rw [h]; linarith [hu.1]) (show -σ*K-1 ≤ 0 by rw [h]; linarith)
      simpa only [rpow_zero] using hh
    · exact Real.one_le_rpow (by rw [h]; linarith [hu.1]) (by rw [h]; linarith)
  have hle := le_mul_of_one_le_right hK.le hr
  rw [he, sub_zero, le_div_iff₀ hy] at hle
  have heq : f 0 = 1 := by simp [f]
  rw [heq] at hle
  have htan : 1+K*y ≤ f y := by linarith only [hle]
  have ha : 0 < 1+K*y := by positivity
  have hm := one_div_le_one_div_of_le (pow_pos ha 4) (pow_le_pow_left₀ ha.le htan 4)
  have hv : 1/(f y)^4 = (1-σ*y)^(σ*(4*K)) := by
    unfold f
    rw [one_div, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_neg hpos.le]
    congr 1
    ring
  rwa [hv] at hm

/-- Combining the force tangent with the height density. -/
theorem majorant {σ D H v N A B q U V : ℝ}
    (hc : σ = 1 ∨ σ = -1 ∧ 4 ≤ D+H)
    (hp : 0 < D+H) (hn : 0 < N) (ht : 0 < 1-σ*(v/N))
    (ha : 0 < A) (hq : 0 < q) (hv : v ∈ Ioo (0:ℝ) 1)
    (hb : B = (D+H)/(4*N)) (hV : 0 ≤ V)
    (h₁ : U ≤ (1-σ*(v/N))^(σ*H)*(1+A*v/(1-v)))
    (h₂ : V ≤ (1-v)*(q*(1-v)+v)*(1-σ*(v/N))^(σ*D)) :
    U*V ≤ (1-v+A*v)*(q*(1-v)+v)/(1+B*v)^4 := by
  have hy := hv.1
  have hh := sub_pos.mpr hv.2
  have hw := powers (K := (D+H)/4) (hc.imp_right (fun ⟨hs, hl⟩ => ⟨hs, by linarith⟩))
    (by linarith) (div_pos hy hn) ht
  have he : (D+H)/4*(v/N) = B*v := by rw [hb]; ring
  rw [he, show σ*(4*((D+H)/4)) = σ*H+σ*D by ring, rpow_add ht] at hw
  calc
    _ ≤ ((1-σ*(v/N))^(σ*H)*(1+A*v/(1-v))) *
        ((1-v)*(q*(1-v)+v)*(1-σ*(v/N))^(σ*D)) := mul_le_mul h₁ h₂ hV (by positivity)
    _ = (1-v+A*v)*(q*(1-v)+v)*((1-σ*(v/N))^(σ*H)*(1-σ*(v/N))^(σ*D)) := by
      field_simp
    _ ≤ _ := by
      rw [one_div] at hw
      exact mul_le_mul_of_nonneg_left hw (by positivity)

end Restoration


namespace Restoration

/-- Width and scale needed in the two projection estimates.
`Z` is the position at the slope minimum, `C` the deficit factor. -/
structure Chart where
  σ : ℝ
  D : ℝ
  Z : ℝ
  j : ℝ
  C : ℝ
  side : (σ = 1 ∧ 0 < D) ∨ (σ = -1 ∧ 4 < D ∧ 3/2 < j)
  jpos : 0 < j
  jlt : j < Z
  cpos : 0 < C
  clt : C < Z/2
  bound : D < 5*Z/2

namespace Chart

variable (c : Chart)

def H := c.D+c.σ
def N := c.Z+c.σ
def A := c.H/c.N
def B := (c.D+c.H)/(4*c.N)
def q := 1-c.j/c.Z
def r := c.N/c.C

theorem zpos : 0 < c.Z := c.jpos.trans c.jlt

theorem dims : 0 < c.N ∧ 0 < c.H ∧ 0 < c.D+c.H := by
  unfold N H
  rcases c.side with ⟨he, hd⟩ | ⟨he, hd, hj⟩
  · rw [he]; exact ⟨by linarith [c.zpos], by linarith, by linarith⟩
  · rw [he]; exact ⟨by linarith [c.jlt], by linarith, by linarith⟩

theorem apos : 0 < c.A := div_pos c.dims.2.1 c.dims.1
theorem bpos : 0 < c.B := div_pos c.dims.2.2 (mul_pos (by norm_num) c.dims.1)
theorem qmem : c.q ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one c.zpos).mpr c.jlt),
  sub_lt_self _ (div_pos c.jpos c.zpos)⟩

theorem pair : (c.A/(1+c.B) ≤ 5/4 ∧ 2 ≤ c.r) ∨
    (c.A/(1+c.B) ≤ 3/2 ∧ 1/(1+c.B) ≤ 1-c.A/(1+c.B)/2 ∧ 2/3+4*c.q/3 ≤ c.r) := by
  have hn := c.dims.1
  have hy : 0 < 1+c.B := by linarith [c.bpos]
  have hh : 0 < 4*c.N+c.D+c.H := by linarith [c.dims.2.2]
  have hw : c.A/(1+c.B) = 4*c.H/(4*c.N+c.D+c.H) := by
    unfold A B
    field_simp
    ring
  have hη : 1/(1+c.B) = 4*c.N/(4*c.N+c.D+c.H) := by
    rw [div_eq_div_iff hy.ne' hh.ne', B]
    field_simp
    ring
  rw [hw, hη]
  have hp := c.cpos
  have hs := c.zpos
  rcases c.side with ⟨he, _⟩ | ⟨he, _, hj⟩
  · left
    constructor
    · rw [div_le_iff₀ hh, H, N, he]
      linarith [c.bound]
    · rw [r, le_div_iff₀ hp, N, he]
      linarith [c.clt]
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hh, H, N, he]
      linarith [c.bound,c.jlt]
    · field_simp
      rw [H, he]
      linarith
    · refine le_trans ?_ (show 2*c.N/c.Z ≤ c.r by
        rw [r, div_le_div_iff₀ hs hp]
        linarith only [mul_le_mul_of_nonneg_left c.clt.le hn.le])
      rw [q, N, he]
      field_simp
      linarith

theorem side_power : c.σ = 1 ∨ c.σ = -1 ∧ 4 ≤ c.D+c.H := by
  rcases c.side with ⟨he, _⟩ | ⟨he, hd, _⟩
  · exact .inl he
  · exact .inr ⟨he, by rw [H, he]; linarith⟩

theorem base_pos {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) : 0 < 1-c.σ*(v/c.N) := by
  rcases c.side_power with he | ⟨he, _⟩
  · rw [he, one_mul, sub_pos, div_lt_one c.dims.1, N, he]
    linarith [c.zpos,hv.2]
  · rw [he]
    linarith [div_pos hv.1 c.dims.1]

/-- In this variable `L` includes the Jacobian at the minimum. -/
def tangent {p : Restoration} (hb : p.b ≤ 1) (hl : 0 < p.L 0)
    (h₀ : p.L 0*(1+c.r/c.q)/c.A ≤ p.G 0)
    (hf : ∀ v ∈ Ioo 0 p.b, p.G v/p.G 0 ≤ (1-c.σ*(v/c.N))^(c.σ*c.H)*(1+c.A*v/(1-v)))
    (hd : ∀ v ∈ Ioo 0 p.b, c.q*p.L v/p.L 0 ≤
      (1-v)*(c.q*(1-v)+v)*(1-c.σ*(v/c.N))^(c.σ*c.D)) : p.Tangent where
  A := c.A
  B := c.B
  q := c.q
  r := c.r
  M := c.A*c.q/(p.L 0*p.G 0)
  range := hb
  positive := c.apos
  coeff := c.bpos
  mass := div_pos (mul_pos c.apos c.qmem.1) (mul_pos hl (p.pos 0 ⟨le_rfl,p.range.le⟩))
  ratio := c.qmem
  scale := by
    have hg := p.pos 0 ⟨le_rfl,p.range.le⟩
    have ha := c.apos
    have hq := c.qmem.1
    field_simp at h₀ ⊢
    linarith only [h₀]
  pair := c.pair
  majorant := by
    intro v hv
    have ht : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans_le hb⟩
    have hu := majorant c.side_power c.dims.2.2 c.dims.1 (c.base_pos ht) c.apos c.qmem.1 ht
      (B := c.B) rfl (div_nonneg (mul_nonneg c.qmem.1.le (p.density _ hv)) hl.le)
      (hf _ hv) (hd _ hv)
    convert! mul_le_mul_of_nonneg_left hu c.apos.le using 1
    ring

end Chart

end Restoration

end FourCycles.Jacobi
