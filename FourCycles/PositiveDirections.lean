module

public import FourCycles.TwoCharts

@[expose] public section

/-!
# Choosing the larger saddle (§11.6)

The sign of the corrected leading coefficient can be tested without
dividing by the saddle-index difference. This includes equal ratios.
-/

namespace FourCycles
open Perko Horizontal
noncomputable section

namespace Perko.Chart

variable (c : Chart)

/-- Numerator of the normalized θ, with positive denominator if 0<q<1. -/
def score := (1 - c.q) * (1 + 2*c.q)^2 * c.C + c.q*(1+c.q)*c.B^2

theorem score_gap : 4*c.score = (1+2*c.q)^2 * c.gap - c.B^2 := by
  unfold score gap
  ring

theorem score_factor (r s : ℝ) (hB : c.B = (2*(1-c.q)+s)*r)
    (hC : c.C = -(1-c.q+s)*r^2) :
    c.score = r^2 * (c.q*s - (1-c.q)) * ((1+c.q)*s + (1-c.q)) := by
  rw [score, hB, hC]
  ring

theorem oblique_BC (r : ℝ) :
    (c.oblique r).B = 1 + (1-2*(c.oblique r).q)*c.q ∧
    (c.oblique r).C = -c.q + (c.oblique r).q * c.q^2 := by
  change Horizontal.B (c.obliqueField r) = _ ∧ Horizontal.C (c.obliqueField r) = _
  change Horizontal.B _ = 1 + (1-2*Horizontal.q (c.obliqueField r))*c.q ∧
    Horizontal.C _ = -c.q + Horizontal.q (c.obliqueField r)*c.q^2
  simp [Horizontal.B, Horizontal.C, obliqueField, shear, field, pull, mix, swap, swapPoly]

/-- At a direction with q>1 there is a saddle chart on the other root. -/
theorem saddle_of_large (hq : 1 < c.q) (hC : c.C < 0) :
    ∃ r, c.angularRoot r ∧ 0 < r * c.D r := by
  let k := 1-c.q
  have hk : k < 0 := sub_neg.mpr hq
  have hpos : 0 < k*c.C := mul_pos_of_neg_of_neg hk hC
  have he : 0 < c.gap := by change 0 < c.B^2 + 4*k*c.C; nlinarith only [hpos, sq_nonneg c.B]
  let u := Real.sqrt c.gap
  have hu : 0 < u := Real.sqrt_pos.mpr he
  have hs : u^2 = c.B^2 + 4*k*c.C := Real.sq_sqrt he.le
  have hB : c.B < u := by nlinarith only [hu, hs, hpos]
  let r := (c.B-u)/(2*k)
  have hkn := hk.ne
  have hr : 0 < r := div_pos_of_neg_of_neg (sub_neg.mpr hB) (by linarith)
  have hd : c.D r = u := by change c.B-2*k*r = u; unfold r; field_simp; ring
  refine ⟨r, ?_, by rw [hd]; exact mul_pos hr hu⟩
  change k*r^2 - c.B*r - c.C = 0
  dsimp only [r]; field_simp
  linear_combination hs

/-- Changing from the smaller saddle to the other one reverses the strict
sign of the corrected leading coefficient. -/
theorem switch_score (hq : 0 < c.q) (hk : c.q < 1) {r : ℝ}
    (hr : c.angularRoot r) (hd : 0 < r * c.D r) (he : 0 < c.score) :
    (c.oblique r).score < 0 := by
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
  have hbig : 0 < c.q*s - (1-c.q) :=
    pos_of_mul_pos_right (pos_of_mul_pos_left he hp.le) (sq_nonneg _)
  let o := c.oblique r
  have ho : o.q = 1 / (1+s) := by
    dsimp only [o]
    rw [c.oblique_q, hd', show r + s*r = r*(1+s) by ring]
    field_simp
  let t := (1-c.q)/c.q
  have ht : 0 < t := div_pos (sub_pos.mpr hk) hq
  have heq : t * c.q = 1-c.q := div_mul_cancel₀ _ hq.ne'
  have hlt : t < s := (div_lt_iff₀ hq).mpr (by linarith only [hbig])
  obtain ⟨hbo,hco⟩ := c.oblique_BC r
  have hb' : o.B = (2*(1-o.q)+t)*c.q := by
    change o.B = 1 + (1-2*o.q)*c.q at hbo
    linarith only [hbo,heq]
  have hc' : o.C = -(1-o.q+t)*c.q^2 := by
    change o.C = -c.q + o.q*c.q^2 at hco
    linear_combination hco + c.q*heq
  have hsmall : o.q*t - (1-o.q) < 0 := by
    rw [ho, show 1/(1+s)*t - (1-1/(1+s)) = (t-s)/(1+s) by field_simp; ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hlt) (by linarith)
  obtain ⟨_, hp', hq'⟩ := c.oblique_interval hd
  have hpos : 0 < (1+o.q)*t+(1-o.q) := by positivity
  rw [o.score_factor c.q t hb' hc']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hq) hsmall) hpos

theorem Roots.theta_nonpos {c : Chart} (w : c.Roots) (hq : 0 < c.q) (hk : c.q < 1)
    (he : c.score ≤ 0) : w.params.θ ≤ 0 := by
  have hb := w.B_ne
  have hpos : 0 < c.B^2 * ((1-c.q)*(1+2*c.q)^2) := by positivity
  have hid : w.params.θ * (c.B^2 * ((1-c.q)*(1+2*c.q)^2)) = c.score := by
    dsimp only [Params.θ, Params.k, Roots.params, score]
    have hn : 1 - c.q ≠ 0 := (sub_pos.mpr hk).ne'
    field_simp
  exact nonpos_of_mul_nonpos_left (hid.le.trans he) hpos

end Perko.Chart

/-- A horizontal saddle exists for any generic positive field with two nests. -/
theorem positive_saddle (F : Field) {a b : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hne : a ≠ b) (hp : F.positiveDefinite) (ht : F.discT ≠ 0) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) ∧ 0 < c.q ∧ c.q < 1 ∧ c.C < 0 := by
  obtain ⟨c, ⟨e⟩⟩ := scalar_exists F ha hb hne
  obtain ⟨hq,hC⟩ := c.positive_coefficients (e.positiveDefinite hp)
  have hn : c.q ≠ 1 := by
    intro hh
    obtain ⟨k,_,he⟩ := e.disc
    apply ht
    simp [he, Chart.angular, hh]
  rcases lt_or_gt_of_ne hn with hl | hu
  · exact ⟨c, ⟨e⟩, hq, hl, hC⟩
  obtain ⟨r, hr, hd⟩ := c.saddle_of_large hu hC
  obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
  let f := e.trans (c.obliqueChange hr hnz)
  exact ⟨c.oblique r, ⟨f⟩, h₁,h₂, ((c.oblique r).positive_coefficients (f.positiveDefinite hp)).2⟩

theorem larger_saddle (F : Field) {a b : Plane} (ha : a ∈ F.marks) (hb : b ∈ F.marks)
    (hne : a ≠ b) (hp : F.positiveDefinite) (ht : F.discT ≠ 0) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) ∧ 0 < c.q ∧ c.q < 1 ∧ c.score ≤ 0 := by
  obtain ⟨c,⟨e⟩,hq,hk,hC⟩ := positive_saddle F ha hb hne hp ht
  rcases le_or_gt c.score 0 with hn | hu
  · exact ⟨c,⟨e⟩,hq,hk,hn⟩
  have hprod : 0 < (1+2*c.q)^2 * c.gap := by
    linarith only [c.score_gap, sq_nonneg c.B, hu]
  have hg := pos_of_mul_pos_right hprod (sq_nonneg _)
  obtain ⟨r, hr, hd⟩ := c.other_root hg (mul_neg_of_pos_of_neg (sub_pos.mpr hk) hC)
  obtain ⟨hnz,h₁,h₂⟩ := c.oblique_interval hd
  exact ⟨c.oblique r, ⟨e.trans (c.obliqueChange hr hnz)⟩, h₁,h₂, (c.switch_score hq hk hr hd hu).le⟩

theorem positive_pair_chart {F : Field} {a b : Plane} (ha : a ∈ F.marks)
    (hb : b ∈ F.marks) (hne : a ≠ b) (hta : F.trace a ≠ 0) (htb : F.trace b ≠ 0)
    (hp : F.positiveDefinite) (ht : F.discT ≠ 0) :
    ∃ p : Params, 0 < p.q ∧ p.q < 1 ∧ 0 < p.A ∧ p.θ ≤ 0 ∧ Nonempty (ChartPair F a b p) := by
  obtain ⟨c, ⟨e⟩, hq, hk, hC⟩ := larger_saddle F ha hb hne hp ht
  obtain ⟨w, hw⟩ := e.normalize_pair ha hb hne hta htb
  exact ⟨w.params, hq, hk, div_pos w.hr w.hs, w.theta_nonpos hq hk hC, hw⟩

end
end FourCycles
