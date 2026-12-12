module

public import FourCycles.AffineStar

@[expose] public section

/-! # Ordered response below the quarter slope (Lemma 3.10) -/

namespace FourCycles.Response.Order.Varying
open Set Affine
noncomputable section

variable {r b t : ℝ} (p : Varying r)

theorem above_star (hb : b ∈ Ioc 0 r) (hz : ∀ t ∈ Ioo 0 b, p.z t ≤ Z 0 t) :
    D 0 b ≤ p.T b := by
  apply p.above_reference (Affine.star r) hb
  intro t ht
  exact (decreasing t (D 0 t) (convex_Ioo _ _) Subset.rfl
    (fun _ hv => bracket ht.1 hv)).antitoneOn
    (p.zmem t ⟨ht.1,ht.2.le.trans hb.2⟩) (star_mem ht.1) (hz t ht)

theorem of_above_star (ht : t ∈ Ioc 0 r) (h : D 0 t ≤ p.T t) :
    StrictAntiOn (velocity t (p.T t)) (Ioo 0 1) := by
  apply decreasing t (p.T t) (convex_Ioo _ _) Subset.rfl
  intro v hv
  linarith [bracket ht.1 hv]

def low : Prop := ∀ t ∈ Ioo 0 r, p.input t ≤ 1/4

theorem low.z_le (h : p.low) (ht : t ∈ Ioc 0 r) : p.z t ≤ Z 0 t := by
  change p.z t ≤ (Affine.star r).z t
  refine p.toCurve.terminal_le (Affine.star r).toCurve le_rfl ht ?_
  intro s hs
  exact (p.toCurve.forward (Affine.star r).toCurve le_rfl ⟨hs.1,hs.2.trans_le ht.2⟩
    (by simp) (fun u hu => by
      change p.input u ≤ lam 0
      simpa [lam] using h u ⟨hu.1,(hu.2.trans_lt hs.2).trans_le ht.2⟩)).1

theorem low.T_le (h : p.low) (ht : t ∈ Ioc 0 r) : D 0 t ≤ p.T t :=
  p.above_star ht (fun _ hs => h.z_le p ⟨hs.1,hs.2.le.trans ht.2⟩)

theorem low.barrier (h : p.low) : p.Barrier := by
  intro t ht
  have hv := Ioo_subset_Ioc_self ht
  exact (p.of_above_star hv (h.T_le p hv)).mono (fun _ hs =>
    ⟨(p.zmem t hv).1.trans_le hs.1,hs.2⟩)

/-- The bounds in the speed ratio coordinate used in §13. -/
theorem quarter (h : p.low) (ht : t ∈ Ioc 0 r) :
    (1+p.z t)/(1-p.z t) ≤ Quarter.rStar t ∧ Quarter.TStar t ≤ p.T t := by
  rw [star_ratio ht.1,star_duration ht.1]
  refine ⟨?_,h.T_le p ht⟩
  rw [div_le_div_iff₀ (sub_pos.mpr (p.zmem t ht).2) (sub_pos.mpr (star_mem ht.1).2)]
  linarith [h.z_le p ht]

end
end FourCycles.Response.Order.Varying
