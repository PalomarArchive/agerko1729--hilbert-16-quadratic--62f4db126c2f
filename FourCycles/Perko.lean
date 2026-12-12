module

public import FourCycles.Mechanical
public import FourCycles.Transport
public import FourCycles.Counting

@[expose] public section

/-!
# The auxiliary bound for forward-bounded systems

This module separates the forward escape, simultaneous retention and
restricted per-nest count inputs. It proves the factorization, perturbation,
affine normalization, separation of damping roots, and counting steps.
-/

namespace FourCycles.Perko

noncomputable section

open Set Filter
open scoped Topology

def SolutionOn (F : Field) (I : Set ℝ) (z : ℝ → Plane) : Prop :=
  ∀ t ∈ I, HasDerivAt z (F.eval (z t)) t

/-- The time origin can always be shifted to zero. A finite right
endpoint is maximal if continuation past it is impossible. -/
def ForwardBounded (F : Field) : Prop :=
  (∀ z, SolutionOn F (Ici 0) z → Bornology.IsBounded (z '' Ici 0)) ∧
  ∀ b, 0 < b → ∀ z, SolutionOn F (Ico 0 b) z →
    (¬ ∃ c, b < c ∧ ∃ w, SolutionOn F (Ico 0 c) w ∧ EqOn w z (Ico 0 b)) →
    Bornology.IsBounded (z '' Ico 0 b)

def PerkoBound : Prop := ∀ F : Field, ForwardBounded F → F.cycles.encard ≤ 2

/-- Forward escape in finite physical time. -/
def Escape : Prop :=
  ∀ F, ¬VanishesAtInfinity F →
    ∃ b, 0 < b ∧ ∃ z, SolutionOn F (Ico 0 b) z ∧ ¬Bornology.IsBounded (z '' Ico 0 b)

theorem necessary (escape : Escape) {F : Field} (hf : ForwardBounded F) :
    VanishesAtInfinity F := by
  by_contra hn
  obtain ⟨b, hb, z, hz, hu⟩ := escape F hn
  apply hu (hf.2 b hb z hz ?_)
  rintro ⟨c, hc, w, hw, he⟩
  have hs : ContinuousOn w (Icc 0 b) :=
    fun t ht => (hw t ⟨ht.1, ht.2.trans_lt hc⟩).continuousAt.continuousWithinAt
  apply hu ((isCompact_Icc.image_of_continuousOn hs).isBounded.subset ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.le⟩, he ht⟩

/-- The consequence of Lemma 2.3 used here. Continuity is pointwise
in position, which for quadratic fields follows from coefficient continuity. -/
def RetentionThree : Prop :=
  ∀ F : Field, 3 ≤ F.cycles.encard →
    ∃ G : Field, G.quad = F.quad ∧ ∀ P : ℝ → Field,
      (∀ z, (P 0).eval z = G.eval z) →
      (∀ z, ContinuousAt (fun t => (P t).eval z) 0) → ∀ᶠ t in 𝓝 0, 3 ≤ (P t).cycles.encard

def Chart.restricted (c : Chart) : Prop :=
  -1/2 < c.q ∧ c.q < 0 ∧ c.B^2 + 4*(1 - c.q)*c.C < 0 ∧ c.B ≠ 0 ∧ c.g ≠ 0

/-- The two per-nest counts needed from §7. Opposite damping roots
correspond to `B*g > 0` in this parameter range. -/
structure RestrictedCounts : Prop where
  opposite : ∀ c : Chart, c.restricted → 0 < c.B*c.g → ∀ a, (c.field.nest a).encard ≤ 1
  same : ∀ c : Chart, c.restricted → c.B*c.g < 0 → ∀ a, (c.field.nest a).encard ≤ 2

theorem RestrictedCounts.plane (counts : RestrictedCounts) (c : Chart) (hc : c.restricted) :
    c.field.cycles.encard ≤ 2 := by
  have hd := disk_marks c.field
  by_cases h : c.field.marks.encard ≤ 1
  · obtain ⟨a, ha⟩ := hd.one h
    rw [ha]
    rcases lt_or_gt_of_ne (mul_ne_zero hc.2.2.2.1 hc.2.2.2.2) with hn | hp
    · exact counts.same c hc hn a
    · exact (counts.opposite c hc hp a).trans (by norm_num)
  have hh := (encard_mono hd.subset_good).trans (good_two c.field)
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_encard_iff.mp (lt_of_not_ge h)
  have hp := Chart.two_marks_roots ha hb hab hc.1 hc.2.2.2.1
  have he : c.field.marks = {a, b} := by
    apply Eq.symm
    apply (Set.toFinite {a, b}).eq_of_subset_of_encard_le
      (insert_subset ha (singleton_subset_iff.mpr hb))
    rwa [encard_pair hab]
  rw [hd.pair he, encard_union_eq (hd.disjoint hab)]
  exact (add_le_add (counts.opposite c hc hp a) (counts.opposite c hc hp b)).trans_eq
    one_add_one_eq_two

/-- Replace the quadratic part, leaving the affine terms unchanged. -/
def withFactors (F : Field) (e : Plane) (M : Mat) : Field :=
  ⟨{ F.X with xx := e.1*M.a, xy := e.1*M.b + e.2*M.a, yy := e.2*M.b },
   { F.Y with xx := e.1*M.c, xy := e.1*M.d + e.2*M.c, yy := e.2*M.d }⟩

theorem factors_withFactors (F : Field) (e : Plane) (M : Mat) :
    Factors (withFactors F e M) e M := by
  intro z
  apply Prod.ext <;>
    dsimp [withFactors, Field.eval, Field.quad, Poly.eval, Poly.quad, form, Mat.apply] <;> ring

theorem perturb_nonreal (retain : RetentionThree) {F : Field}
    (hf : VanishesAtInfinity F) (h₃ : 3 ≤ F.cycles.encard) :
    ∃ (G : Field) (e : Plane) (M : Mat), e ≠ 0 ∧ Factors G e M ∧
      M.disc < 0 ∧ 3 ≤ G.cycles.encard := by
  have hn : F.cycles.Nonempty := encard_pos.mp (lt_of_lt_of_le (by norm_num) h₃)
  obtain ⟨e, M, he, hm, hd⟩ := factors_nonpositive hf hn
  obtain ⟨G, hg, hr⟩ := retain F h₃
  obtain ⟨P, h₀, hneg, ha, hb, hc, hd⟩ := approximate M hd
  let K := fun t => withFactors G e (P t)
  have hk (z : Plane) : (K 0).eval z = G.eval z := by
    rw [expansion (K 0), expansion G, hg, hm]
    unfold K
    rw [h₀, factors_withFactors]
    rfl
  have hh (z : Plane) : ContinuousAt (fun t => (K t).eval z) 0 := by
    dsimp [K, withFactors, Field.eval, Poly.eval]
    fun_prop
  obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hr K hk hh).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨K t, e, P t, he, factors_withFactors _ _ _, hneg t ht, ht'⟩

def affine_conjugacy (F G : Field) (P : Mat) (h : P.det ≠ 0) (c : Plane)
    (he : ∀ z, G.eval (P.apply z + c) = P.apply (F.eval z)) : Conjugacy F G where
  map := P.affine h c
  scale := 1
  nz := one_ne_zero
  df := fun z => (P.affine_deriv h c z).differentiableAt
  db := P.affine_symm_diff h c
  velocity z := by rw [one_smul, (P.affine_deriv h c z).fderiv]; exact he z

theorem nonreal_chart {F : Field} {e : Plane} {M : Mat} (he : e ≠ 0)
    (hm : Factors F e M) (hd : M.disc < 0) :
    ∃ c : Chart, c.q = 0 ∧ c.B^2 + 4*c.C < 0 ∧ c.field.cycles.encard = F.cycles.encard := by
  let P := basis e M
  let L := conjugated F P
  let c := translate M L (P.apply (const F))
  refine ⟨c, rfl, ?_, (affine_conjugacy F c.field P (basis_nz he hd) (offset L)
    (chart_velocity he hd hm)).cycle_count.symm⟩
  simpa [c, translate, Mat.disc, sub_eq_add_neg] using hd

private def shift (c : Chart) (G : Field) (t : ℝ) : Chart :=
  let u := G.Y.y
  let v := G.Y.x
  ⟨-t, c.B + t, c.C, G.X.x + 2*t*u - (c.B+t)*v,
    G.X.y - (c.B+t)*u - 2*c.C*v, -t*u^2 + (c.B+t)*u*v + c.C*v^2 - G.X.x*u - G.X.y*v + G.X.c,
    G.Y.c - u*v + t⟩

private def alter (c : Chart) (G : Field) (t : ℝ) : Field :=
  ⟨⟨-t, c.B+t, c.C, G.X.x, G.X.y, G.X.c⟩, ⟨0, 1, 0, G.Y.x, G.Y.y, G.Y.c + t⟩⟩

private theorem shift_count (c : Chart) (G : Field) (t : ℝ) :
    (alter c G t).cycles.encard = (shift c G t).field.cycles.encard := by
  let I : Mat := ⟨1,0,0,1⟩
  have hv (z : Plane) : (shift c G t).field.eval (I.apply z + (G.Y.y, G.Y.x)) =
      I.apply ((alter c G t).eval z) := by
    apply Prod.ext <;> dsimp [I, Mat.apply, shift, alter, Chart.field, Field.eval, Poly.eval] <;> ring
  exact (affine_conjugacy _ _ I (by norm_num [I, Mat.det]) _ hv).cycle_count

private theorem nonzero_right (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t ≠ 0 := by
  by_cases h : x = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [h] using (show 0 < t from ht).ne'
  have hc : ContinuousAt (fun t : ℝ => x + t) 0 := continuousAt_const.add continuousAt_id
  exact (hc.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds

theorem perturb_chart (retain : RetentionThree) (c : Chart) (hq : c.q = 0)
    (hdisc : c.B^2 + 4*c.C < 0) (h : 3 ≤ c.field.cycles.encard) :
    ∃ r : Chart, r.restricted ∧ 3 ≤ r.field.cycles.encard := by
  obtain ⟨G, hg, hr⟩ := retain c.field h
  have hk (z : Plane) : (alter c G 0).eval z = G.eval z := by
    rw [expansion G, hg]
    apply Prod.ext <;>
      dsimp [alter, Chart.field, Field.eval, Poly.eval, Field.quad, Poly.quad, lin, Mat.apply, const] <;>
      simp [hq] <;> ring
  have hc (z : Plane) : ContinuousAt (fun t => (alter c G t).eval z) 0 := by
    dsimp [alter, Field.eval, Poly.eval]
    fun_prop
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), (c.B + t)^2 + 4*(1 - -t)*c.C < 0 := by
    have he : ContinuousAt (fun t => (c.B + t)^2 + 4*(1 - -t)*c.C) 0 := by fun_prop
    exact he.eventually_lt continuousAt_const (by simpa using hdisc)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (shift c G t).restricted ∧
      3 ≤ (shift c G t).field.cycles.encard := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
      (hr _ hk hc).filter_mono nhdsWithin_le_nhds, hl.filter_mono nhdsWithin_le_nhds,
      nonzero_right c.B, nonzero_right (G.Y.c - G.Y.y*G.Y.x)] with t ht h₃ hd hb hg
    refine ⟨⟨?_, neg_neg_of_pos ht.1, hd, hb, hg⟩, (shift_count c G t) ▸ h₃⟩
    change -1/2 < -t
    linarith only [ht.2]
  obtain ⟨t, ht⟩ := he.exists
  exact ⟨shift c G t, ht⟩

/-- The auxiliary Perko bound conditional on the three stated dynamical inputs. -/
theorem bound_of_inputs (escape : Escape) (retain : RetentionThree) (counts : RestrictedCounts) :
    PerkoBound := by
  intro F hF
  apply (ENat.lt_add_one_iff (by simp : (2 : ℕ∞) ≠ ⊤)).mp
  change F.cycles.encard < 3
  by_contra! h
  obtain ⟨G, e, M, he, hm, hd, h₃⟩ := perturb_nonreal retain (necessary escape hF) h
  obtain ⟨c, hq, hc, heq⟩ := nonreal_chart he hm hd
  obtain ⟨r, hr, h₃⟩ := perturb_chart retain c hq hc (heq.symm ▸ h₃)
  have := h₃.trans (counts.plane r hr)
  norm_num at this

end
end FourCycles.Perko
