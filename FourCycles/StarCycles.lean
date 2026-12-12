module

public import FourCycles.StarAnnulus
public import FourCycles.Starred

@[expose] public section

/-!
# Lower bounds in the four auxiliary cases

Applying the analytic return argument to the rational barriers gives
distinct isolated periodic orbits around the specified equilibrium.
-/

namespace FourCycles.Barriers
open Set
noncomputable section

theorem level_mono (h : ℕ) : Monotone (level h) := by
  intro i j hij
  unfold level
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Mark.nest_in_band (M : Mark) {A : Data} (hm : M.Realizes A.toJet) (hA : A.Good)
    {s lo hi : ℝ} (hs : s ≠ 0) (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ Data.R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    ∃ Γ ∈ M.params.field.nest (M.x,M.m),
      ∀ z ∈ Γ, A.P (M.u z) (M.w z) ∈ Ioo (lo^2) (hi^2) := by
  obtain ⟨Γ,hΓ,hsub⟩ := A.nest_in_annulus hA hs hl hlh hR hin hout
  let e := M.conjugacy A hm s hs
  have he : e.map 0 = (M.x,M.m) := by simp [e,Mark.point]
  refine ⟨e.map '' Γ, by rw [← he]; exact e.nest hΓ,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have hv' : (M.u (e.map v), M.w (e.map v)) = v := by
    change e.map.symm (e.map v) = v
    exact e.map.symm_apply_apply v
  rw [show M.u (e.map v) = v.1 from congrArg Prod.fst hv',
      show M.w (e.map v) = v.2 from congrArg Prod.snd hv']
  exact (hsub hv).2


def Data.retime (A : Data) (s : ℝ) (hs : s ≠ 0) : Conjugacy (A.field s) (A.field 1) where
  map := Homeomorph.refl Plane
  scale := s⁻¹
  nz := inv_ne_zero hs
  df := differentiable_id
  db := differentiable_id
  velocity z := by
    change (A.field 1).eval z = s⁻¹ • fderiv ℝ id z ((A.field s).eval z)
    simp [Data.field_eval,hs]

theorem Data.nest_in_band (A : Data) (hA : A.Good)
    {s lo hi : ℝ} (hs : s ≠ 0) (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ Data.R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    ∃ Γ ∈ (A.field 1).nest 0, ∀ z ∈ Γ, A.P z.1 z.2 ∈ Ioo (lo^2) (hi^2) := by
  obtain ⟨Γ,hΓ,hsub⟩ := A.nest_in_annulus hA hs hl hlh hR hin hout
  have h := (A.retime s hs).nest hΓ
  change id '' Γ ∈ (A.field 1).nest 0 at h
  rw [image_id] at h
  exact ⟨Γ,h,fun _ hz => (hsub hz).2⟩

/-- Distinct annuli give distinct orbits. -/
theorem Data.lower_bound {A : Data} {h : ℕ} {s : ℝ} (hA : A.Good) (hs : s ≠ 0)
    (H : ∀ i ≤ h, A.Outward (s*(-1)^i) (level h i)) :
    (h : ℕ∞) ≤ ((A.field 1).nest 0).encard := by
  have hex (i : Fin h) : ∃ Γ ∈ (A.field 1).nest 0,
      ∀ z ∈ Γ, A.P z.1 z.2 ∈ Ioo ((level h i)^2) ((level h (i+1))^2) := by
    have ho := H (i.val+1) i.isLt
    rw [pow_succ,mul_neg_one,mul_neg] at ho
    exact A.nest_in_band hA (mul_ne_zero hs (pow_ne_zero _ (by norm_num)))
      (level_pos h i) (level_order i.isLt) (level_bound i.isLt) (H i i.isLt.le) ho
  choose f hf hsub using hex
  have hd (i j : Fin h) (hij : i < j) : f i ≠ f j := by
    intro he
    obtain ⟨z,hz⟩ : (f i).Nonempty := by
      obtain ⟨z,_,_,_,hz⟩ := (hf i).1.1
      exact ⟨z 0,hz ▸ mem_range_self 0⟩
    have h1 := (hsub i z hz).2
    have h2 := (hsub j z (he ▸ hz)).1
    have hle := level_mono h (show i.val+1 ≤ j.val from hij)
    exact (h2.trans h1).not_ge (pow_le_pow_left₀ (level_pos h (i+1)).le hle 2)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (hd i j hh he).elim
    · exact hh
    · exact (hd j i hh he.symm).elim
  simpa using hi.encard_range.symm.le.trans (encard_le_encard (range_subset_iff.mpr hf))

theorem Comparison.lower {M : Mark} {A : Data} {h : ℕ} {s : ℝ}
    (H : Comparison M A h s) (hs : s ≠ 0) :
    (h : ℕ∞) ≤ (M.params.field.nest (M.x,M.m)).encard := by
  let e := M.conjugacy A H.2.1 1 one_ne_zero
  have he : e.map 0 = (M.x,M.m) := by simp [e,Mark.point]
  rw [← he, ← e.nest_count]
  exact Data.lower_bound H.2.2.1 hs H.2.2.2

/-- The four lower bounds for the auxiliary rational examples. -/
theorem starred_lower_bounds :
    2 ≤ (Mark.stable.params.field.nest (Mark.stable.x,Mark.stable.m)).encard ∧
    1 ≤ (Mark.strict.params.field.nest (Mark.strict.x,Mark.strict.m)).encard ∧
    3 ≤ (Mark.middle.params.field.nest (Mark.middle.x,Mark.middle.m)).encard ∧
    3 ≤ (Mark.last.params.field.nest (Mark.last.x,Mark.last.m)).encard :=
  ⟨starred.1.lower (by norm_num), starred.2.1.lower (by norm_num),
   starred.2.2.1.lower (by norm_num), starred.2.2.2.lower (by norm_num)⟩

end
end FourCycles.Barriers
