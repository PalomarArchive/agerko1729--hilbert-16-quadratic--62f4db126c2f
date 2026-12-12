module

public import FourCycles.Section
public import FourCycles.Restoration

@[expose] public section

/-!
# Persistence of four simple return zeros (§§1.2 and 5)

The dependence of the physical section on the coefficients is an input.
The implicit function argument and the strict order of the continuing
zeros are proved here.
-/

namespace FourCycles

open Restoration Filter Set
open scoped Topology

abbrev atParam (D : ℝ × ℝ → ℝ) (p r : ℝ) := D (p, r)

private theorem section_deriv {D : ℝ × ℝ → ℝ} {p r : ℝ}
    (h : ContDiffAt ℝ 1 D (p,r)) :
    deriv (atParam D p) r = fderiv ℝ D (p,r) (0,1) := by
  have hc : HasDerivAt (fun x : ℝ => (p, x)) (0,1) r := by
    simpa using ((hasDerivAt_const r p).hasFDerivAt.prodMk
      (hasDerivAt_id r).hasFDerivAt).hasDerivAt
  exact ((h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hc).deriv

theorem continue_simple {D : ℝ × ℝ → ℝ} {L R p r : ℝ}
    (h : ContDiffAt ℝ 1 D (p,r)) (hr : r ∈ Ioo L R)
    (hz : atParam D p r = 0) (hd : deriv (atParam D p) r ≠ 0) :
    ∃ g : ℝ → ℝ, g p = r ∧ ContinuousAt g p ∧
      ∀ᶠ u in 𝓝 p, g u ∈ Ioo L R ∧ atParam D u (g u) = 0 ∧ deriv (atParam D u) (g u) ≠ 0 := by
  rw [section_deriv h] at hd
  obtain ⟨g, hg, hc, he, _⟩ := graph h hd
  refine ⟨g, hg, hc.continuousAt, ?_⟩
  subst r
  have hder : ContinuousAt (fun x => fderiv ℝ D x (0,1)) (p, g p) :=
    (h.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have hm : ContinuousAt (fun u => (u, g u)) p := continuousAt_id.prodMk hc.continuousAt
  filter_upwards [hc.continuousAt.eventually (IsOpen.mem_nhds isOpen_Ioo hr), he,
    hm.eventually (h.eventually (by simp)), hm.eventually (hder.eventually_ne hd)]
    with u hu he' hc' hd'
  exact ⟨hu, he'.trans hz, by rwa [section_deriv hc']⟩

theorem continue_four {D : ℝ × ℝ → ℝ} {L R p : ℝ}
    (h : ∀ r, ZeroAt (atParam D p) L R r → ContDiffAt ℝ 1 D (p,r))
    (hz : FourSimple (atParam D p) L R) :
    ∀ᶠ u in 𝓝 p, FourSimple (atParam D u) L R := by
  obtain ⟨x,y,z,w,hxy,hyz,hzw,hr⟩ := hz
  have cont (r) (hm : r ∈ ({x,y,z,w} : Set ℝ)) :=
    continue_simple (h r ⟨(hr r hm).1, (hr r hm).2.1⟩) (hr r hm).1
      (hr r hm).2.1 (hr r hm).2.2
  obtain ⟨a, ha, ca, ea⟩ := cont x (by simp)
  obtain ⟨b, hb, cb, eb⟩ := cont y (by simp)
  obtain ⟨c, hc, cc, ec⟩ := cont z (by simp)
  obtain ⟨d, hd, cd, ed⟩ := cont w (by simp)
  rw [← ha, ← hb] at hxy
  rw [← hb, ← hc] at hyz
  rw [← hc, ← hd] at hzw
  filter_upwards [ca.eventually_lt cb hxy, cb.eventually_lt cc hyz, cc.eventually_lt cd hzw,
    ea, eb, ec, ed] with u hab hbc hcd h₁ h₂ h₃ h₄
  refine ⟨a u, b u, c u, d u, hab, hbc, hcd, ?_⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro r (rfl | rfl | rfl | rfl) <;> assumption

/-- A common section for a line of coefficient perturbations, with C¹
parameter dependence near the original zeros. -/
def RegularVariation (v : ℝ → Params) (x : ℝ) : Prop :=
  ∃ (D : ℝ × ℝ → ℝ) (L R : ℝ), FourSimple (atParam D x) L R ∧
    (∀ r, ZeroAt (atParam D x) L R r → ContDiffAt ℝ 1 D (x,r)) ∧
    ∀ᶠ t in 𝓝 x, Nonempty (RegularSection (v t) (atParam D t) L R)

theorem RegularVariation.persists {v : ℝ → Params} {x : ℝ} (h : RegularVariation v x) :
    ∀ᶠ t in 𝓝 x, (v t).four := by
  obtain ⟨D, L, R, hf, hc, hs⟩ := h
  filter_upwards [continue_four hc hf, hs] with t ht hst
  obtain ⟨s⟩ := hst
  exact s.four ht

def PerturbedSections : Prop :=
  ∀ p : Params, p.admissible → p.four →
    RegularVariation p.shiftE p.e ∧ RegularVariation p.shiftC p.C

theorem PerturbedSections.persistence (h : PerturbedSections) : Persistence :=
  ⟨fun p ha hf => (h p ha hf).1.persists, fun p ha hf => (h p ha hf).2.persists⟩

end FourCycles
