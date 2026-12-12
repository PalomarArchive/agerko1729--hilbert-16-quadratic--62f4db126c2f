module

public import FourCycles.ChordWidth

@[expose] public section

/-!
# The oblique projection cap (Lemma 12.5)

The chord width divided by the distance to the top increases.
Comparing its weighted flux to an elementary power primitive
bounds the maximum ordinate, even if both roots are active.
-/

noncomputable section
open Set
namespace FourCycles.DoubleParams

private def J (r K h x : ℝ) : ℝ :=
  x^r * (-h*K/r + (h+K)*x/(r+1) - x^2/(r+2))

private theorem Jd (r K h : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J r K h) (x^r/x*(h-x)*(x-K)) x := by
  have hi := hasDerivAt_id' x
  have hd := ((((hi.const_mul (h+K)).div_const (r+1)).const_add (-h*K/r)).sub
    ((hi.pow 2).div_const (r+2)))
  refine ((Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).mul hd).congr_deriv ?_
  rw [Real.rpow_sub hx, Real.rpow_one]
  dsimp
  field_simp
  ring

private theorem Jneg (r K h : ℝ) (hr : 0 < r) {x : ℝ} (hx : 0 < x)
    (hxK : x < K) (hxh : x < h) : J r K h x < 0 := by
  have hK := sub_pos.mpr hxK
  have hh := sub_pos.mpr hxh
  have he : J r K h x =
      -x^r * (2*x^2 + (r+2)*x*((h-x)+(K-x)) + (r+1)*(r+2)*(h-x)*(K-x)) /
      (r*(r+1)*(r+2)) := by
    unfold J
    field_simp
    ring
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity))
    (by positivity)) (by positivity)

private theorem Jtop (r K h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (hJ : J r K h h < 0) : r*h < (r+2)*K := by
  have he : J r K h h = (h^r * h / (r*(r+1)*(r+2))) * (r*h-(r+2)*K) := by
    unfold J
    field_simp
    ring
  rw [he] at hJ
  exact sub_neg.mp (neg_of_mul_neg_right hJ (by positivity))

variable {p : DoubleParams} {l h : ℝ}

theorem cap_of_width (hp : p.regular) (hq : p.q < 0) (hl : 0 < l) (hlh : l < h)
    (w : Perko.Chart.Width p.chart l h) : -p.q*h < (1-p.q)*p.K := by
  have hK : 1 < p.K := hp.1
  let r := -2*p.q
  have hr : 0 < r := by unfold r; linarith
  let f := fun x => w.w x / (h-x)
  let g := fun x => f x * (1-1/x)
  have hf {x : ℝ} (hx : x ∈ Ioo l h) : 0 < f x :=
    div_pos (w.inside x hx) (sub_pos.mpr hx.2)
  have hm : StrictMonoOn f (Ioo l h) := by
    intro x hx y hy hxy
    have ht := w.concave.slope_anti_adjacent ⟨hx.1.le,hx.2.le⟩ ⟨hlh.le,le_rfl⟩ hxy hy.2
    rw [w.top,div_lt_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hxy)] at ht
    apply (div_lt_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)).mpr
    linarith only [ht]
  have hd (x : ℝ) (hx : x ∈ Ioo l h) :
      HasDerivAt w.E (-g x * (x^r / x * (h-x) * (x-p.K))) x := by
    have hxp := (hl.trans hx.1).ne'
    have hxh := (sub_pos.mpr hx.2).ne'
    refine (w.flux x hx).congr_deriv ?_
    rw [p.damping_eq hp hxp]
    change x^r / x * (-p.A x / x) * w.w x = _
    unfold A g f
    field_simp
  have hgpos (x : ℝ) (hx : x ∈ Ioo l h) (hx' : 1 < x) : 0 < g x :=
    mul_pos (hf hx) (sub_pos.mpr ((div_lt_one (by linarith)).mpr hx'))
  have hk : l < p.K := by
    by_contra! hb
    have hs : StrictAntiOn w.E (Icc l h) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc l h) w.cont
      rw [interior_Icc]
      intro x hx
      rw [(hd x hx).deriv]
      have hxp := hl.trans hx.1
      have hxK := sub_pos.mpr (hb.trans_lt hx.1)
      have hxh := sub_pos.mpr hx.2
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hgpos x hx (by linarith))) (by positivity)
    exact (hs ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh).ne w.same.symm
  by_cases ht : h ≤ p.K
  · nlinarith only [hK,mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr hq.le)]
  have hu : p.K ∈ Ioo l h := ⟨hk,lt_of_not_ge ht⟩
  have hkpos := hgpos p.K hu hK
  have hg (x : ℝ) (hx : x ∈ Ioo l h) : 0 ≤ (g x-g p.K)*(x-p.K) := by
    have hxp := hl.trans hx.1
    have hck : 0 ≤ 1-1/p.K := (sub_pos.mpr ((div_lt_one (hl.trans hk)).mpr hK)).le
    rcases le_total x p.K with hxk | hxk
    · apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr hxk)
      apply sub_nonpos.mpr
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (one_div_le_one_div_of_le hxp hxk) 1)
        (hf hx).le).trans (mul_le_mul_of_nonneg_right (hm.monotoneOn hx hu hxk) hck)
    · apply mul_nonneg _ (sub_nonneg.mpr hxk)
      apply sub_nonneg.mpr
      exact mul_le_mul (hm.monotoneOn hu hx hxk)
        (sub_le_sub_left (one_div_le_one_div_of_le (hl.trans hk) hxk) 1) hck (hf hx).le
  let P := fun x => w.E x + g p.K * J r p.K h x
  have hc : ContinuousOn P (Icc l h) :=
    w.cont.add (continuousOn_const.mul (fun x hx =>
      (Jd r p.K h hr (hl.trans_le hx.1)).continuousAt.continuousWithinAt))
  have hP (x : ℝ) (hx : x ∈ Ioo l h) :
      HasDerivAt P (-((g x-g p.K)*(x-p.K)) * (x^r / x * (h-x))) x := by
    refine ((hd x hx).add ((Jd r p.K h hr (hl.trans hx.1)).const_mul (g p.K))).congr_deriv ?_
    ring
  have hs : AntitoneOn P (Icc l h) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l h) hc
    · rw [interior_Icc]
      exact fun x hx => (hP x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hP x hx).deriv]
    have hxp := hl.trans hx.1
    have hxh := sub_pos.mpr hx.2
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hg x hx)) (by positivity)
  have h₁ := hs ⟨le_rfl,hlh.le⟩ ⟨hlh.le,le_rfl⟩ hlh.le
  change w.E h + g p.K * J r p.K h h ≤ w.E l + g p.K * J r p.K h l at h₁
  rw [w.same] at h₁
  have h₂ : J r p.K h h ≤ J r p.K h l :=
    le_of_mul_le_mul_left (le_of_add_le_add_left h₁) hkpos
  have h₃ := Jtop r p.K h hr (hl.trans hlh) (h₂.trans_lt (Jneg r p.K h hr hl hk hlh))
  unfold r at h₃
  linarith only [h₃]

theorem projection_cap (hp : p.regular) (hq : p.q < 0) (L : Loop p.chart.field)
    (hy : ∀ t, 0 < (L.z t).2) (t : ℝ) : -p.q * (L.z t).2 < (1-p.q)*p.K := by
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span L (Perko.Chart.hor_T p.chart)
  obtain ⟨w⟩ := Perko.Chart.width_of_span s hy
  have hb : (L.z t).2 ≤ (L.z s.b).2 := by simpa only [Perko.Chart.height] using s.hi t
  have hs : (L.z s.a).2 < (L.z s.b).2 := by simpa only [Perko.Chart.height] using s.strict
  exact (mul_le_mul_of_nonneg_left hb (neg_nonneg.mpr hq.le)).trans_lt
    (cap_of_width hp hq (hy s.a) hs w)

end FourCycles.DoubleParams
