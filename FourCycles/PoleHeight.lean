module

public import FourCycles.PoleOuter
public import FourCycles.PoleValley

@[expose] public section

/-! # Change from reciprocal displacement to damping height -/
namespace FourCycles.DoubleParams
open Set Filter PoleBasis
open scoped Topology
noncomputable section

def ordinate (z : ℝ) := 1+1/z

theorem ordinate_d {z : ℝ} (hz : 0 < z) : HasDerivAt ordinate (-1/z^2) z := by
  apply (((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id z) hz.ne').const_add 1).congr_deriv
  dsimp; ring

variable (p : DoubleParams) {z : ℝ}
def poleHeight (z : ℝ) := p.F (ordinate z)
def rate (z : ℝ) := (z-p.gapScale)*p.S (ordinate z)/(p.gapScale*z*(1+z)^3)

theorem rate_d (hp : p.regular) (hz : 0 < z) (hne : p.gapScale ≠ z) :
    HasDerivAt p.rate (H (-p.q) p.gapScale z*p.rate z) z := by
  have hy : 0 < ordinate z := by unfold ordinate; positivity
  have hb : 0 < p.gapScale := one_div_pos.mpr (sub_pos.mpr hp.1)
  have hn : p.gapScale-z ≠ 0 := sub_ne_zero.mpr hne
  have hs := (p.S_deriv hy).comp z (ordinate_d hz)
  have hu := ((hasDerivAt_id z).sub_const p.gapScale).mul hs
  have hv := ((hasDerivAt_id z).const_mul p.gapScale).mul (((hasDerivAt_id z).const_add 1).pow 3)
  apply (hu.div hv (by dsimp; positivity)).congr_deriv
  dsimp [H,rate,ordinate,k]
  field_simp; ring

theorem poleHeight_d (hp : p.regular) (hz : 0 < z) : HasDerivAt p.poleHeight (p.rate z) z := by
  have hy : 0 < ordinate z := by unfold ordinate; positivity
  have hb : 0 < p.K-1 := sub_pos.mpr hp.1
  apply ((p.F_deriv hp hy).comp z (ordinate_d hz)).congr_deriv
  unfold Fd A rate gapScale ordinate
  field_simp; ring

theorem rate_sign (hp : p.regular) (hz : 0 < z) :
    (p.rate z < 0 ↔ z < p.gapScale) ∧ (0 < p.rate z ↔ p.gapScale < z) := by
  have hy := p.S_pos (show 0 < ordinate z by unfold ordinate; positivity)
  have hb : 0 < p.gapScale := one_div_pos.mpr (sub_pos.mpr hp.1)
  have hd : 0 < p.gapScale*z*(1+z)^3 := by positivity
  unfold rate
  rw [div_lt_iff₀ hd,lt_div_iff₀ hd,zero_mul]
  constructor
  · exact ⟨fun h => sub_neg.mp (neg_of_mul_neg_left h hy.le),
      fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) hy⟩
  · exact ⟨fun h => sub_pos.mp (pos_of_mul_pos_left h hy.le),
      fun h => mul_pos (sub_pos.mpr h) hy⟩

theorem rate_ne (hp : p.regular) (hz : 0 < z) (hn : p.gapScale ≠ z) : p.rate z ≠ 0 := by
  rcases lt_or_gt_of_ne hn with hl | hr
  · exact ((p.rate_sign hp hz).2.mpr hl).ne'
  · exact ((p.rate_sign hp hz).1.mpr hr).ne

/-- Data at one regular section of a reciprocal coordinate chart.
The height may be translated but has the same scale. -/
structure PoleReading (Z S : ℝ → ℝ) (x : ℝ) : Prop where
  pos : 0 < Z x
  apart : p.gapScale ≠ Z x
  coord : HasDerivAt Z (1/p.rate (Z x)) x
  slope : S =ᶠ[𝓝 x] fun y => p.γ-p.poleMix.value (Z y)

namespace PoleReading
variable {p} {Z S : ℝ → ℝ} {x : ℝ}

theorem first (v : p.PoleReading Z S x) :
    HasDerivAt S (-p.poleMix.first (Z x)/p.rate (Z x)) x := by
  have hn : p.poleMix.b - Z x ≠ 0 := sub_ne_zero.mpr v.apart
  apply ((((p.poleMix.deriv hn).comp x v.coord).const_sub p.γ).congr_of_eventuallyEq v.slope).congr_deriv
  ring

theorem second (hp : p.regular) (h : ∀ᶠ u in 𝓝 x, p.PoleReading Z S u) :
    HasDerivAt (deriv S)
      (-PoleBasis.L (H (-p.q) p.gapScale (Z x)) (p.poleMix.first (Z x)) (p.poleMix.second (Z x))
        /p.rate (Z x)^2) x := by
  have v := h.self_of_nhds
  have hr := p.rate_ne hp v.pos v.apart
  have hn : p.poleMix.b - Z x ≠ 0 := sub_ne_zero.mpr v.apart
  have h₁ := ((p.poleMix.deriv₂ hn).comp x v.coord).neg
  have h₂ := (p.rate_d hp v.pos v.apart).comp x v.coord
  have h' : deriv S =ᶠ[𝓝 x] fun t => -p.poleMix.first (Z t)/p.rate (Z t) :=
    h.mono fun _ ht => ht.first.deriv
  apply ((h₁.div h₂ hr).congr_of_eventuallyEq h').congr_deriv
  dsimp [PoleBasis.L]
  field_simp; ring

end PoleReading
end
end FourCycles.DoubleParams
