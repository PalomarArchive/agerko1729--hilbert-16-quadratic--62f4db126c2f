module

public import FourCycles.CubicMirrorLimit
public import FourCycles.CubicMirrorBorder

@[expose] public section

/-! # The borderline right-hand turn in Theorem 4.11 -/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter
open scoped Topology

variable {M : ℝ → ℝ} {E e n : ℝ} {a : Arc M E} {q : ℝ → Moment.Data}
variable (h : Flight a.z a.T a.G (2/9) e n) (he : e < 0) (hm : Focus a q)

include h he hm in
theorem Focus.border_shape : Tendsto (fun t => (q t).y) clock (𝓝 (1/7)) := by
  have hi := h.first
  have hu := h.sum
  rw [show b₀ (2/9) = 0 by norm_num [b₀],show b₁ (2/9) e = e/6720 by unfold b₁; ring] at hi
  rw [show mass (2/9) = 0 by norm_num [mass],
    show b₁ (2/9) e+j₁ (2/9) e = e/960 by unfold b₁ j₁; ring] at hu
  have hn : e/960 ≠ 0 := by linarith
  have hf := hi.one.div hu.one hn
  rw [show (e/6720)/(e/960) = 1/7 by field_simp [he.ne]; ring] at hf
  apply hf.congr'
  filter_upwards [hm.row,hu.one.eventually (eventually_ne_nhds hn)] with t hr ht
  rw [Pi.div_apply,div_eq_iff ht,←hr.shape]
  ring

include h he hm in
theorem Focus.border_scale (hf : Matched a.z a.T (a.fitted Cap.R) a.z (scaleAt a)) :
    ∀ᶠ t in clock, (q t).A < 1/16 := by
  have hl := (cap0 h.turn.ratio.left h.turn.first).lim
  have hy := (hm.border_shape h he).eventually (Ioo_mem_nhds (by norm_num : (7:ℝ)/50 < 1/7)
    (by norm_num : (1:ℝ)/7 < 18/125))
  have hH := (hm.height_limit h).eventually (Ioo_mem_nhds (by norm_num : (99:ℝ)/100<1)
    (by norm_num : (1:ℝ)<101/100))
  have hB := ((hm.skew_limit h).pow 2).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)^2<1/100000))
  filter_upwards [hm.row,hf,hl.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<101/100)),hy,hH,hB]
    with t hr hf hl hy hH hB
  apply Moment.Border.bound
  exact ⟨hr.closed,hy.1.le,hy.2.le,hH.1.le,hH.2.le,hB.le,hr.scale.le.trans (hf.scale.2.trans hl.le)⟩

include h he in
theorem Flight.border_launch (hl : ∀ t ∈ Ioo 0 (a.τ E), Reflected.AboveAffine t (a.z t) (a.T t)) :
    Reflected.Launch a (-1) := by
  have hc := h.middle le_rfl he
  obtain ⟨q,hq⟩ := choose_focus hl hc
  have hA := hq.border_scale h he (middle_fit hl hc)
  have hw := h.weighted
  rw [show -b₀ (2/9) = 0 by norm_num [b₀],show r₁ (2/9) e = -e/448 by unfold r₁; ring] at hw
  have hn := h.reference.one.sub (hw.one.mul (h.symmetric.lim.sub_const (1/16)))
  have hi : k₁ (2/9) e - (-e/448)*(1-1/16) < 0 := by unfold k₁; linarith
  have hp : 0 < -e/448 := by linarith
  apply h.turn.middle_launch hl hc (hq.sign hc ?_)
  filter_upwards [pos,hA,hn.eventually (eventually_lt_nhds hi),hw.one.eventually (eventually_gt_nhds hp)]
    with t ht hA hn hp
  have hh := (div_pos_iff_of_pos_right (sq_pos_of_pos ht)).mp hp
  have hu := mul_lt_mul_of_pos_left hA hh
  rw [div_mul_eq_mul_div,←sub_div,div_lt_iff₀ (sq_pos_of_pos ht),zero_mul] at hn
  unfold upper numerator at hn
  unfold numerator
  linarith only [hu,hn]

end FourCycles.Cubic.Short
