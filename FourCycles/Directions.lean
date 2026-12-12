module

public import FourCycles.ScalarChart

@[expose] public section

/-!
# Choosing the direction in an indefinite field (§11.6)

If the first real angular direction gives q outside (0,1), the two
remaining directions have the same sign. One of them makes the new
q lie strictly between zero and one.
-/

namespace FourCycles
open Perko Horizontal
noncomputable section

namespace ChartChange
variable {F G : Field} (e : ChartChange F G)
include e

theorem disc_pos (h : 0 < F.discT) : 0 < G.discT := by
  obtain ⟨k,hk,he⟩ := e.disc
  rw [he] at h
  exact pos_of_mul_pos_right h hk.le

theorem disc_neg (h : F.discT < 0) : G.discT < 0 := by
  obtain ⟨k,hk,he⟩ := e.disc
  rw [he] at h
  exact neg_of_mul_neg_right h hk.le

end ChartChange

namespace Perko.Chart

variable (c : Chart)

def gap : ℝ := c.B^2 + 4*(1-c.q)*c.C

theorem gap_pos (h : 0 < c.field.discT) : 0 < c.gap := by
  rw [angular] at h
  have he := pos_of_mul_pos_right h (sq_nonneg _)
  unfold gap
  linarith only [he]

def D (r : ℝ) := c.B - 2*(1-c.q)*r
def angularRoot (r : ℝ) : Prop := (1-c.q)*r^2 - c.B*r - c.C = 0

theorem other_root (he : 0 < c.gap) (hbad : (1-c.q)*c.C < 0) :
    ∃ r, c.angularRoot r ∧ 0 < r * c.D r := by
  let k := 1-c.q
  have hk : k ≠ 0 := left_ne_zero_of_mul hbad.ne
  let u := Real.sqrt c.gap
  have hu : 0 < u := Real.sqrt_pos.mpr he
  have hs : u^2 = c.B^2 + 4*k*c.C := Real.sq_sqrt he.le
  let l := (c.B-u)/(2*k)
  let r := (c.B+u)/(2*k)
  have hl : c.angularRoot l := by
    change k*l^2 - c.B*l - c.C = 0
    dsimp only [l]; field_simp
    linear_combination hs
  have hr : c.angularRoot r := by
    change k*r^2 - c.B*r - c.C = 0
    dsimp only [r]; field_simp
    linear_combination hs
  have hd₁ : c.D l = u := by change c.B - 2*k*l = u; unfold l; field_simp; ring
  have hd₂ : c.D r = -u := by change c.B - 2*k*r = -u; unfold r; field_simp; ring
  have hprod : k^2 * (l*r) = -(k*c.C) := by
    dsimp only [l,r]
    field_simp
    linear_combination -hs
  have hpos : 0 < l*r := pos_of_mul_pos_right
    (hprod.symm ▸ neg_pos.mpr hbad) (sq_nonneg k)
  rcases mul_pos_iff.mp hpos with ⟨hl',_⟩ | ⟨_,hr'⟩
  · exact ⟨l, hl, hd₁.symm ▸ mul_pos hl' hu⟩
  · exact ⟨r, hr, hd₂.symm ▸ mul_pos_of_neg_of_neg hr' (neg_neg_of_pos hu)⟩

def obliqueField (r : ℝ) : Field := shear (swap c.field) r
def oblique (r : ℝ) : Chart := normalized (c.obliqueField r)

theorem oblique_horizontal {r : ℝ} (h : c.angularRoot r) :
    (c.obliqueField r).Y.xx = 0 := by
  dsimp only [obliqueField, shear, swap, field, pull, mix, swapPoly]
  unfold angularRoot at h
  linear_combination -h

theorem oblique_mixed (r : ℝ) : (c.obliqueField r).Y.xy = r + c.D r := by
  dsimp only [obliqueField, shear, swap, field, pull, mix, swapPoly, D]
  ring

theorem oblique_q (r : ℝ) : (c.oblique r).q = r / (r + c.D r) := by
  change (c.obliqueField r).X.xx / (c.obliqueField r).Y.xy = _
  rw [oblique_mixed]
  simp [obliqueField, shear, swap, field, pull, swapPoly]

def obliqueChange {r : ℝ} (h : c.angularRoot r) (hd : r + c.D r ≠ 0) :
    ChartChange c.field (c.oblique r).field :=
  ((swapChange c.field).trans (shearChange (swap c.field) r)).trans
    (scalarChange (c.obliqueField r) (c.oblique_horizontal h) (by rwa [c.oblique_mixed]))

theorem oblique_interval {r : ℝ} (h : 0 < r * c.D r) :
    r + c.D r ≠ 0 ∧ 0 < (c.oblique r).q ∧ (c.oblique r).q < 1 := by
  rw [c.oblique_q]
  rcases mul_pos_iff.mp h with ⟨hr,hd⟩ | ⟨hr,hd⟩
  · have hp := add_pos hr hd
    exact ⟨hp.ne', div_pos hr hp, (div_lt_one hp).mpr (by linarith)⟩
  · have hn := add_neg hr hd
    exact ⟨hn.ne, div_pos_of_neg_of_neg hr hn, (div_lt_iff_of_neg hn).mpr (by linarith)⟩

end Perko.Chart

/-- The angular choice is made with no new perturbation of the orbits. -/
theorem increasing_direction (F : Field) {a b : Plane} (ha : a ∈ F.marks)
    (hb : b ∈ F.marks) (hne : a ≠ b) (hi : F.indefinite) (ht : 0 < F.discT) :
    ∃ c : Chart, Nonempty (ChartChange F c.field) ∧ 0 < c.q ∧ c.q < 1 ∧ 0 < c.C := by
  obtain ⟨c,⟨e⟩⟩ := scalar_exists F ha hb hne
  have hqC := c.indefinite_coefficients (e.indefinite hi)
  have ht' := e.disc_pos ht
  by_cases h : 0 < c.q ∧ c.q < 1
  · exact ⟨c, ⟨e⟩, h.1, h.2, pos_of_mul_pos_right hqC h.1.le⟩
  have hn : c.q ≠ 1 := by intro hh; simp [Chart.angular, hh] at ht'
  have hbad : (1-c.q)*c.C < 0 := by
    rcases mul_pos_iff.mp hqC with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hw : 1 < c.q := lt_of_le_of_ne (le_of_not_gt (fun hv => h ⟨h₁,hv⟩)) hn.symm
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hw) h₂
    · exact mul_neg_of_pos_of_neg (by linarith) h₂
  obtain ⟨r, hr, hd⟩ := c.other_root (c.gap_pos ht') hbad
  obtain ⟨hnz, h₁,h₂⟩ := c.oblique_interval hd
  let f := e.trans (c.obliqueChange hr hnz)
  have hp := (c.oblique r).indefinite_coefficients (f.indefinite hi)
  exact ⟨c.oblique r, ⟨f⟩, h₁,h₂, pos_of_mul_pos_right hp h₁.le⟩

end
end FourCycles
