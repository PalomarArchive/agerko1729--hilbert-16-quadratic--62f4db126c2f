module

public import FourCycles.NegativeDirections

@[expose] public section

/-! # Directions for a single occupied nest (§§8–10) -/

namespace FourCycles.Perko.Chart

noncomputable section
variable (c : Chart)

theorem switch_negative (hq : 0 < c.q) (hk : c.q < 1) {r : ℝ}
    (hr : c.angularRoot r) (hd : 0 < r * c.D r) (he : c.score < 0) :
    0 < (c.oblique r).score := by
  let s := c.D r / r
  have hrn := left_ne_zero_of_mul hd.ne'
  have hs : 0 < s := by
    rcases mul_pos_iff.mp hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact div_pos h₂ h₁
    · exact div_pos_of_neg_of_neg h₂ h₁
  have hd' : c.D r = s*r := (div_mul_cancel₀ _ hrn).symm
  have hb : c.B = (2*(1-c.q)+s)*r := by unfold D at hd'; linarith only [hd']
  have hc : c.C = -(1-c.q+s)*r^2 := by
    unfold angularRoot at hr
    rw [hb] at hr
    linarith only [hr]
  rw [c.score_factor r s hb hc] at he
  have hp : 0 < (1+c.q)*s + (1-c.q) := by positivity
  have hbig : c.q*s - (1-c.q) < 0 :=
    neg_of_mul_neg_right (neg_of_mul_neg_left he hp.le) (sq_nonneg _)
  let o := c.oblique r
  have ho : o.q = 1 / (1+s) := by
    dsimp only [o]
    rw [c.oblique_q, hd', show r + s*r = r*(1+s) by ring]
    field_simp
  let t := (1-c.q)/c.q
  have ht : 0 < t := div_pos (sub_pos.mpr hk) hq
  have heq : t * c.q = 1-c.q := div_mul_cancel₀ _ hq.ne'
  have hlt : s < t := (lt_div_iff₀ hq).mpr (by linarith only [hbig])
  obtain ⟨hbo,hco⟩ := c.oblique_BC r
  have hb' : o.B = (2*(1-o.q)+t)*c.q := by
    change o.B = 1 + (1-2*o.q)*c.q at hbo
    linarith only [hbo,heq]
  have hc' : o.C = -(1-o.q+t)*c.q^2 := by
    change o.C = -c.q + o.q*c.q^2 at hco
    linear_combination hco + c.q*heq
  have hsmall : 0 < o.q*t - (1-o.q) := by
    rw [ho, show 1/(1+s)*t - (1-1/(1+s)) = (t-s)/(1+s) by field_simp; ring]
    exact div_pos (sub_pos.mpr hlt) (by linarith)
  obtain ⟨_, hp', hq'⟩ := c.oblique_interval hd
  have hpos : 0 < (1+o.q)*t+(1-o.q) := by positivity
  rw [o.score_factor c.q t hb' hc']
  exact mul_pos (mul_pos (sq_pos_of_pos hq) hsmall) hpos

theorem indefinite_saddle (hi : c.field.indefinite) (ht : 0 < c.field.discT) :
    ∃ v : Chart, Nonempty (ChartChange c.field v.field) ∧ 0 < v.q ∧ v.q < 1 ∧ 0 < v.C := by
  have hqC := c.indefinite_coefficients hi
  have ht' := ht
  by_cases h : 0 < c.q ∧ c.q < 1
  · exact ⟨c, ⟨ChartChange.refl _⟩, h.1, h.2, pos_of_mul_pos_right hqC h.1.le⟩
  have hn : c.q ≠ 1 := by intro hh; simp [Chart.angular, hh] at ht'
  have hbad : (1-c.q)*c.C < 0 := by
    rcases mul_pos_iff.mp hqC with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hw : 1 < c.q := lt_of_le_of_ne (le_of_not_gt (fun hv => h ⟨h₁,hv⟩)) hn.symm
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hw) h₂
    · exact mul_neg_of_pos_of_neg (by linarith) h₂
  obtain ⟨r, hr, hd⟩ := c.other_root (c.gap_pos ht') hbad
  obtain ⟨hnz, h₁,h₂⟩ := c.oblique_interval hd
  let f := c.obliqueChange hr hnz
  have hp := (c.oblique r).indefinite_coefficients (f.indefinite hi)
  exact ⟨c.oblique r, ⟨f⟩, h₁,h₂, pos_of_mul_pos_right hp h₁.le⟩

theorem small_saddle (hi : c.field.positiveDefinite) (ht : 0 < c.field.discT) :
    ∃ v : Chart, Nonempty (ChartChange c.field v.field) ∧ 0 < v.q ∧ v.q < 1 ∧ 0 ≤ v.score := by
  obtain ⟨hq,hC⟩ := c.positive_coefficients hi
  have hn : c.q ≠ 1 := by intro hh; simp [angular, hh] at ht
  obtain ⟨v,⟨e⟩,hq',hk⟩ : ∃ v : Chart, Nonempty (ChartChange c.field v.field) ∧
      0 < v.q ∧ v.q < 1 := by
    rcases lt_or_gt_of_ne hn with hl | hu
    · exact ⟨c,⟨ChartChange.refl _⟩,hq,hl⟩
    obtain ⟨r,hr,hd⟩ := c.saddle_of_large hu hC
    obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
    exact ⟨c.oblique r, ⟨c.obliqueChange hr hnz⟩, h₁,h₂⟩
  rcases le_or_gt 0 v.score with hl | hu
  · exact ⟨v,⟨e⟩,hq',hk,hl⟩
  have hcv := (v.positive_coefficients (e.positiveDefinite hi)).2
  obtain ⟨r,hr,hd⟩ := v.other_root (v.gap_pos (e.disc_pos ht))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hk) hcv)
  obtain ⟨hnz,h₁,h₂⟩ := v.oblique_interval hd
  exact ⟨v.oblique r, ⟨e.trans (v.obliqueChange hr hnz)⟩, h₁,h₂,
    (v.switch_negative hq' hk hr hd hu).le⟩

theorem strong_mark {F : Field} {a : Plane} (h : 4 ≤ (F.hyperbolicNest a).encard) :
    a ∈ F.marks :=
  Set.encard_pos.mp (lt_of_lt_of_le (by norm_num) (h.trans (Set.encard_mono fun _ hx => hx.1)))

/-- Choose a horizontal direction with nonnegative corrected coefficient.
The inequalities on q are strict even in the minimum-index tie case. -/
theorem three (hf : c.field.strongFour) (ht : 0 < c.field.discT)
    (hh : c.field.discH ≠ 0) :
    ∃ v : Chart, v.field.strongFour ∧ -(1/2) < v.q ∧ v.q < 1 ∧ 0 ≤ v.score := by
  rcases c.field.signatures hh with hp | hn | hi
  · obtain ⟨v,⟨e⟩,hq,hk,hs⟩ := c.small_saddle hp ht
    exact ⟨v,e.strongFour hf,by linarith,hk,hs⟩
  · obtain ⟨hq,hC⟩ := c.negative_coefficients hn
    obtain ⟨v,⟨e⟩,hl,hu,hs⟩ := c.least_index hq hC
    have hv := e.strongFour hf
    obtain ⟨a,ha,h₄⟩ := hv
    have he := v.half_ne (strong_mark h₄) ha hs
    exact ⟨v,⟨a,ha,h₄⟩,lt_of_le_of_ne hl he.symm, by linarith,hs⟩
  · obtain ⟨v,⟨e⟩,hq,hk,hC⟩ := c.indefinite_saddle hi ht
    exact ⟨v,e.strongFour hf,by linarith,hk,by unfold score; positivity⟩
end
end FourCycles.Perko.Chart
