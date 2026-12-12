module

public import FourCycles.CubicScaled

@[expose] public section

/-!
# Control of the clipped coefficients at short times

The normalized closure defect controls the scale even for pole
matches. Upper clipping always raises the fitted asymmetry.
Together these two properties bound its change by O(t⁵).
-/

noncomputable section
namespace FourCycles.Cubic.Short

open Set Filter
open scoped Topology

variable {z T G w A Gm : ℝ → ℝ} {ζ t : ℝ}

def δ (w A : ℝ → ℝ) (t : ℝ) := H t (w t)-A t

theorem total_eq (ht : 0 < t) :
    B t (w t) (T t)+J t (w t) = t^3*total w T t := by
  unfold total b j
  field_simp

theorem slack_eq (ht : 0 < t) :
    3*J t (w t)-2*B t (w t) (T t) = t^3*slack w T t := by
  unfold slack b j
  field_simp

theorem total_bdd (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) : Bdd (total w T) :=
  (b0 hw hl).left.add (j0 hw).left

theorem size_bdd (hm : Matched z T Gm w A) (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    Bdd A := by
  apply (cap0 hw hl).left.bound
  filter_upwards [hm] with t ht
  rw [abs_of_pos ht.scale.1]
  exact ht.scale.2

def affineError (w T : ℝ → ℝ) (t : ℝ) := 480*|total w T t| *
  (|(H t (w t)-cap t (w t) (T t))/sq t|+2*t^4*(total w T t)^2)

theorem affine_bdd (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    Bdd (affineError w T) := by
  have h := total_bdd hw hl
  have hgap : Bdd (fun t => (H t (w t)-cap t (w t) (T t))/sq t) := by
    simpa only [sub_self,sub_zero] using ((H0 hw).sub (cap0 hw hl)).gap
  exact ((Bdd.const 480).mul h.abs).mul (hgap.abs.add
    (((Bdd.const 2).mul ((Bdd.of_lim time).pow 4)).mul (h.pow 2)))

theorem Matched.control (hm : Matched z T Gm w A) (hw : Bdd (a w)) (hl : Close (l T) (fun _ => L ζ)) :
    ∀ᶠ t in clock, |total w T t*δ w A t| ≤ 100*|slack w T t|+2*t^6*|total w T t|^3 ∧
      (w t = z t ∨ 0 ≤ slack w T t ∨ |slack w T t| ≤ sq t*affineError w T t) := by
  have hc := (cap0 hw hl).lim
  have hh := (H0 hw).lim
  have hB := (total_bdd hw hl).mul_zero (by simpa using time.pow 3)
  have hp : Tendsto (fun t => sq t*(b w T t/(3*x w t))) clock (𝓝 0) :=
    ((b0 hw hl).left.div ((x0 hw).lim.const_mul 3) (by norm_num)).mul_zero time2
  filter_upwards [pos,hm,hc.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2)),
    hh.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2)),
    hB.eventually (Ioo_mem_nhds (by norm_num : -(1/4:ℝ)<0) (by norm_num : (0:ℝ)<1/4)),
    hp.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))] with t ht hm hc hh hB hp
  have ht₃ := pow_pos ht 3
  have he := total_eq (w := w) (T := T) ht
  have hs := slack_eq (w := w) (T := T) ht
  have hb : |B t (w t) (T t)+J t (w t)| ≤ 1/4 := by rw [he]; exact abs_le.mpr ⟨hB.1.le,hB.2.le⟩
  obtain ⟨he₁,he₂,he₃⟩ := hm.estimate (hm.scale.2.trans hc.2.le) hh.1.le hh.2.le hb
  constructor
  · rw [he,hs,mul_assoc,abs_mul (t^3),abs_mul (t^3),abs_mul (t^3),abs_of_pos ht₃] at he₁
    apply (mul_le_mul_iff_of_pos_left ht₃).mp
    unfold δ
    linarith only [he₁]
  rcases hm.branch with heq|heq|⟨hpos,heq⟩|heq
  · exact Or.inl heq
  · rw [hs] at heq
    exact Or.inr (Or.inl ((mul_eq_zero.mp heq).resolve_left ht₃.ne').ge)
  · have ha : A t = sq t*(b w T t/(3*x w t)) := by
      have hu := hm.positive
      unfold sq b x
      rw [heq]
      field_simp
    have hsmall := ha.le.trans hp
    have hg := he₂ hpos (by
      nlinarith only [hsmall,hh.1,sq_abs (B t (w t) (T t)+J t (w t)),
        hb,abs_nonneg (B t (w t) (T t)+J t (w t))])
    rw [hs] at hg
    exact Or.inr (Or.inl ((mul_nonneg_iff_of_pos_left ht₃).mp hg))
  right; right
  have hg := he₃ (heq.symm ▸ hc.1.le)
  rw [heq,he,hs,abs_mul (t^3),abs_mul (t^3),abs_of_pos ht₃] at hg
  apply (mul_le_mul_iff_of_pos_left ht₃).mp
  unfold affineError
  rw [abs_div,abs_of_pos (show 0 < sq t from sq_pos_of_pos ht)]
  convert! hg using 1
  unfold sq
  field_simp

theorem Matched.slack_close (hm : Matched z T Gm w A) (hz : Close (a z) (fun _ => ζ))
    (hl : Close (l T) (fun _ => L ζ)) : Close (slack w T) (fun _ => 0) := by
  have hw := hm.bounded hz.left hl.left
  have h := hm.control hw hl
  obtain ⟨c,hc⟩ := (slack0 hw hl).gap
  obtain ⟨d,hd⟩ := hz.gap
  obtain ⟨e,he⟩ := affine_bdd hw hl
  apply Close.of_gap (Bdd.const _)
  refine ⟨c+12*d+e,?_⟩
  filter_upwards [pos,hm,h,hc,hd,he] with t ht hm h hc hd he
  have hs : 0 < sq t := sq_pos_of_pos ht
  have hu : a z t ≤ a w t := by unfold a x; gcongr; exact hm.raised
  rw [sub_zero,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs] at hc hd
  have h₁ := (abs_nonneg _).trans hc
  have h₂ := (abs_nonneg _).trans hd
  have h₃ := mul_nonneg hs.le ((abs_nonneg _).trans he)
  have h₄ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) hs.le
  rcases h.2 with he|he|he
  · have eq : a w t = a z t := by unfold a x; rw [he]
    rw [eq] at hc
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hc).1,(abs_le.mp hd).2,h₃],
      by linarith only [(abs_le.mp hc).2,(abs_le.mp hd).1,h₃]⟩
  · rw [abs_of_nonneg he]
    linarith only [hu,(abs_le.mp hc).2,(abs_le.mp hd).1,h₃]
  linarith only [he,h₁,h₂,h₄]

theorem Matched.ratio (hm : Matched z T Gm w A) (hz : Close (a z) (fun _ => ζ))
    (hl : Close (l T) (fun _ => L ζ)) : Close (a w) (fun _ => ζ) := by
  have hw := hm.bounded hz.left hl.left
  have hh := ((slack0 hw hl).gap.sub (hm.slack_close hz hl).gap).mul (Bdd.const (1/12))
  refine ⟨hw,Bdd.const _,hh.agree ?_⟩
  exact .of_forall (by intro t; ring)

theorem Matched.product (hm : Matched z T Gm w A) (hz : Close (a z) (fun _ => ζ))
    (hl : Close (l T) (fun _ => L ζ)) :
    Close (fun t => total w T t*δ w A t) (fun _ => 0) := by
  have hw := hm.bounded hz.left hl.left
  have hh := hm.control hw hl
  have hb := ((Bdd.const 100).mul (hm.slack_close hz hl).gap.abs).add
    (((Bdd.const 2).mul ((Bdd.of_lim time).pow 4)).mul ((total_bdd hw hl).abs.pow 3))
  apply Close.of_gap (Bdd.const _)
  apply hb.bound
  filter_upwards [pos,hh] with t ht he
  have hs : 0 < sq t := sq_pos_of_pos ht
  simp only [sub_zero,abs_div,abs_of_pos hs]
  rw [div_le_iff₀ hs]
  convert! he.1 using 1
  unfold sq
  field_simp

theorem J_fit (hz : Close (a w) (fun _ => ζ)) : Close (j w) (fun _ => j0val ζ) :=
  (j0 hz.left).trans ((Close.const (-1/216)).sub ((Close.const 3).mul hz))

theorem B_fit (hz : Close (a w) (fun _ => ζ)) (hl : Close (l T) (fun _ => L ζ)) :
    Close (b w T) (fun _ => 3*j0val ζ/2) := by
  have h := (((Close.const 3).mul ((Close.const (-1/216)).sub ((Close.const 3).mul hz))).add
    ((Close.const 12).mul (hz.sub (Close.const ζ)))).div (Close.const 2) (by norm_num)
  exact (b0 hz.left hl).trans (h.eq .rfl (.of_forall (by intro t; unfold j0val; ring)))

def forceTerm (w T A : ℝ → ℝ) (t : ℝ) := A t*(3*j w t+2*b w T t)

theorem Matched.force_term (hm : Matched z T Gm w A) (hz : Close (a z) (fun _ => ζ))
    (hl : Close (l T) (fun _ => L ζ)) : Close (forceTerm w T A) (fun _ => 6*j0val ζ) := by
  have hw := hm.ratio hz hl
  have hH := H0 hw.left
  have hd : Bdd (δ w A) := hH.left.sub (size_bdd hm hw.left hl)
  have h₁ := hH.mul (((Close.const 3).mul (J_fit hw)).add ((Close.const 2).mul (B_fit hw hl)))
  have h₂ := ((Close.const (12/5)).mul (hm.product hz hl)).add
    (((Close.const (1/5)).mul (hm.slack_close hz hl)).mul (Close.ref hd))
  apply (h₁.sub h₂).eq
  · exact .of_forall (by intro t; unfold forceTerm total δ slack; ring)
  exact .of_forall (by intro t; ring)

end FourCycles.Cubic.Short
