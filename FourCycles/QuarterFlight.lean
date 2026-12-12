module

public import FourCycles.QuarterContact
public import FourCycles.JacobiReference

@[expose] public section

/-!
# The small-slope comparison for folded physical passages

The assumptions on the projections are derivative signs of the
folded force and its turn slope. They suffice for the comparison
whenever the auxiliary quadratic model theorem holds.
-/

namespace FourCycles.Quarter

open Set Filter Response.Order Taylor.Physical
open scoped Topology ContDiff

noncomputable section

variable {M τ : ℝ → ℝ} {E r : ℝ} {v : Response.Traversal M τ E}

namespace Fold

variable (f : v.Folding)

theorem mem {x : ℝ} (hx : x ∈ Ioc 0 v.h) : f.H x ∈ Ioc 0 (f.H v.h) := by
  have h := Ioc_subset_Icc_self hx
  exact ⟨f.origin ▸ f.inc ⟨le_rfl,v.pos.le⟩ h hx.1,
    f.inc.monotoneOn h ⟨v.pos.le,le_rfl⟩ hx.2⟩

theorem eqn : EqOn v.force (f.W ∘ f.H) (Ioc 0 v.h) := by
  have hc : ContinuousOn v.force (Ioc 0 v.h) :=
    fun _ hx => (v.force_smooth hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn (f.W ∘ f.H) (Ioc 0 v.h) := fun x hx =>
    ((f.slope _ (mem f hx)).comp x (f.height _ (Ioc_subset_Icc_self hx))).continuousAt.continuousWithinAt
  intro x hx
  have he : v.force =ᶠ[𝓝[<] x] f.W ∘ f.H :=
    (show ∀ᶠ y in 𝓝[<] x, y ∈ Ioo 0 x from Ioo_mem_nhdsLT hx.1).mono
      fun y hy => f.folded y ⟨hy.1,hy.2.trans_le hx.2⟩
  have ht : 𝓝[<] x ≤ 𝓝[Ioc 0 v.h] x :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hx.1)
      (fun _ hy => ⟨hy.1,hy.2.le.trans hx.2⟩)))
  exact tendsto_nhds_unique (((hc x hx).mono_left ht).congr' he) ((hg x hx).mono_left ht)

theorem factor {n : ℕ} {F : ℝ → ℝ} {x d c : ℝ} (hx : x ∈ Ioc 0 v.h)
    (he : EqOn (row v n) (fun y => c * F (f.H y)) (Ioc 0 v.h))
    (hf : HasDerivAt F d (f.H x)) : row v (n+1) x = H v*c*d := by
  have hd := (hf.comp x (f.height x (Ioc_subset_Icc_self hx))).const_mul c
  have hh := (row_smooth v n hx).differentiableAt (by simp)
  have hi := uniqueDiffOn_Ioc 0 v.h x hx
  have hv := (hh.hasDerivAt.hasDerivWithinAt.derivWithin hi).symm.trans
    ((hd.hasDerivWithinAt.congr he (he hx)).derivWithin hi)
  have ha := (v.damping x hx).ne'
  change H v * deriv (row v n) x / v.a x = _
  rw [hv]
  field_simp

theorem one (w : v.Continuation) {x : ℝ} (hx : x ∈ Ioc 0 v.h) :
    row v 1 x = f.S (f.H x) := by
  have he : EqOn (row v 0) (fun y => (H v)⁻¹*f.W (f.H y)) (Ioc 0 v.h) := by
    intro y hy
    change v.force y / H v = _
    rw [eqn f hy]
    simp [div_eq_mul_inv,mul_comm]
  rw [factor f hx he (f.slope _ (mem f hx)),mul_inv_cancel₀ (height v w).ne',one_mul]

theorem two (w : v.Continuation) (h : ∀ x ∈ Ioc 0 (f.H v.h), DifferentiableAt ℝ f.S x)
    {x : ℝ} (hx : x ∈ Ioc 0 v.h) : row v 2 x = H v * deriv f.S (f.H x) := by
  have he : EqOn (row v 1) (fun y => 1*f.S (f.H y)) (Ioc 0 v.h) := by
    intro y hy
    simpa using one f w hy
  rw [factor f hx he (h _ (mem f hx)).hasDerivAt,mul_one]

theorem three (w : v.Continuation) (h : ∀ x ∈ Ioc 0 (f.H v.h), DifferentiableAt ℝ f.S x)
    {x : ℝ} (hx : x ∈ Ioc 0 v.h) (hd : DifferentiableAt ℝ (deriv f.S) (f.H x)) :
    row v 3 x = H v ^2 * deriv (deriv f.S) (f.H x) := by
  rw [factor f hx (fun _ hy => two f w h hy) hd.hasDerivAt,pow_two]

end Fold

theorem strict_reference (p q : Curve r) (hr : 0 < r)
    (he : ∀ t ∈ Ioo 0 r, p.input t < q.input t) : p.z r < q.z r := by
  have hv (t : ℝ) (ht : t ∈ Ioo 0 r) : p.Below q t :=
    p.forward q le_rfl ht (by simp) (fun x hx => (he x ⟨hx.1,hx.2.trans_lt ht.2⟩).le)
  have hpos : ∃ t ∈ Ioo 0 r, p.z t < q.z t := by
    by_contra! hn
    obtain ⟨t,ht,ht'⟩ := exists_between hr
    have ht : t ∈ Ioo 0 r := ⟨ht,ht'⟩
    have hz : p.z =ᶠ[𝓝 t] q.z :=
      (show ∀ᶠ t in 𝓝 t, t ∈ Ioo 0 r from isOpen_Ioo.mem_nhds ht).mono fun _ h =>
        le_antisymm (hv _ h).1 (hn _ h)
    exact (he t ht).ne (Curve.identical ht hz)
  obtain ⟨t,ht,he⟩ := hpos
  exact p.terminal_lt q ht.1 ⟨ht.2.le,le_rfl⟩ he (fun _ h => hv _ ⟨ht.1.trans h.1,h.2⟩)

def guide (i e : Profile r) {K μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (hl : μ ≤ 1/4)
    (hc : i.z r = e.z r) (he : ∀ x ∈ e.row, e.S x < μ)
    (hf : ∀ x ∈ Ioc 0 K, μ ≤ i.S x) (hk : i.S K = μ) : Wave.Guide i.toWave K := by
  have hd : 1/4-μ < 1/4 := sub_lt_self _ hμ
  let p := Jacobi.Reference.ofDeficit (1/4-μ) hd
  have hp : p.l = μ := by rw [Jacobi.Reference.exact_slope hd (sub_nonneg.mpr hl)];ring
  let m := p.response r
  have hv (t : ℝ) (_ : t ∈ Ioo 0 r) : m.input t = μ := hp
  have hz : i.z r < m.z r := by
    rw [hc]
    apply strict_reference e.toCurve m hr
    intro t ht
    rw [hv t ht,e.value _ ht]
    exact he _ (Ioo_subset_Ioc_self (e.toWave.Umem ht))
  apply Wave.Guide.ofTerminal i.toWave K μ m hv hz
  · intro t ht hh
    rw [i.value _ ht]
    exact hf _ ⟨(i.toWave.Umem ht).1,hh⟩
  · intro t ht hh
    rw [i.value _ ht,hh,hk]

variable {Mi Me ti te : ℝ → ℝ} {i : Response.Traversal Mi ti E} {e : Response.Traversal Me te E}

/-- Derivatives are in folded height. The four signs specify
strict curvature of the two sampled slope profiles. -/
structure Forces (I : i.Folding) (O : e.Folding) where
  μ : ℝ
  K : ℝ
  θ : ℝ
  range : 0 < μ ∧ μ < 1/4
  placement : 0 < K ∧ K ≤ θ ∧ θ < I.H i.h
  inner : ∀ x ∈ Ioc 0 (I.H i.h), DifferentiableAt ℝ I.S x
  upper : ∀ x ∈ Ioc 0 (O.H e.h), O.S x < μ
  lower : ∀ x ∈ Ioc 0 K, μ ≤ I.S x
  clip : I.S K = μ
  decrease : StrictAntiOn I.S (Icc K θ)
  i₂ : ∀ x ∈ Ioc θ (I.H i.h), 0 < deriv I.S x
  i₃ : ∀ x ∈ Ioc θ (I.H i.h), 0 < deriv (deriv I.S) x
  e₂ : ∀ x ∈ Ioc 0 (O.H e.h), 0 < deriv O.S x
  e₃ : ∀ x ∈ Ioc 0 (O.H e.h), deriv (deriv O.S) x < 0

namespace Forces
variable {I : i.Folding} {O : e.Folding} (h : Forces I O)

include h in
theorem outer : ∀ x ∈ Ioc 0 (O.H e.h), DifferentiableAt ℝ O.S x :=
  fun x hx => differentiableAt_of_deriv_ne_zero (h.e₂ x hx).ne'

theorem convex : StrictConvexOn ℝ (Icc h.θ (I.H i.h)) I.S := by
  have hp := h.placement.1.trans_le h.placement.2.1
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun _ hx => (h.inner _ ⟨hp.trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  exact fun _ hx => h.i₃ _ (Ioo_subset_Ioc_self hx)

include h in
theorem concave : StrictConcaveOn ℝ (Ioc 0 (O.H e.h)) O.S := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioc _ _)
    (fun _ hx => (h.outer _ hx).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  exact fun _ hx => h.e₃ _ (Ioo_subset_Ioc_self hx)

include h in
theorem increase : StrictMonoOn O.S (Ioc 0 (O.H e.h)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun _ hx => (h.outer _ hx).continuousAt.continuousWithinAt)
  rw [interior_Ioc]
  exact fun _ hx => h.e₂ _ (Ioo_subset_Ioc_self hx)

theorem pair (ic : i.Continuation) (ec : e.Continuation)
    (a b : Profile r) (ha : ti E = r) (hb : te E = r)
    (h₀ : Mi E = Me E) (hl : I.S (I.H i.h) ≤ 1/4)
    (az : a.z = i.z) (bz : b.z = e.z) (aT : a.T = i.T) (bT : b.T = e.T)
    (aS : a.S = I.S) (bS : b.S = O.S) (aU : a.U 0 = I.H i.h) (bU : b.U 0 = O.H e.h)
    (w : Forces I O) : Nonempty (Models.Pair i e r) := by
  have he : a.z r = b.z r := by
    rw [az,bz]
    have hz := i.data.1
    have hz' := e.data.1
    rw [h₀,ha] at hz
    rw [hb] at hz'
    exact hz.trans hz'.symm
  have hi : a.Inner w.K w.θ := by
    constructor
    · rw [aU]; exact w.placement
    · rw [aS]; exact w.decrease
    · rw [aS,aU]; exact w.convex
  have hu : ∀ x ∈ b.row, b.S x < w.μ := by rw [Profile.row,bS,bU];exact w.upper
  have ho : b.Outer := by
    constructor
    · exact fun _ hx => ((hu _ hx).trans w.range.2).le
    · rw [bS,Profile.row,bU]; exact w.increase
    · rw [bS,Profile.row,bU]; exact w.concave
  have hg := guide a b (ha ▸ i.duration_pos) w.range.1 w.range.2.le he hu
    (by rw [aS]; exact w.lower) (by rw [aS]; exact w.clip)
  have hx : i.h ∈ Ioc 0 i.h := ⟨i.pos,le_rfl⟩
  have hy : e.h ∈ Ioc 0 e.h := ⟨e.pos,le_rfl⟩
  have hz : I.H i.h ∈ Ioc w.θ (I.H i.h) := ⟨w.placement.2.2,le_rfl⟩
  have hk := Fold.mem O hy
  refine ⟨⟨ha,hb,ic,ec,a,b,az,bz,aT,bT,w.K,w.θ,ho,hi,hg,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [←Taylor.Physical.one i ic,Fold.one I ic hx]; exact hl
  · rw [←Taylor.Physical.one e ec,Fold.one O ec hy]; exact (w.upper _ hk).trans w.range.2
  · rw [Fold.two I ic w.inner hx]; exact mul_pos (height i ic) (w.i₂ _ hz)
  · rw [Fold.two O ec w.outer hy]; exact mul_pos (height e ec) (w.e₂ _ hk)
  · rw [Fold.three I ic w.inner hx (differentiableAt_of_deriv_ne_zero (w.i₃ _ hz).ne')]
    exact mul_pos (sq_pos_of_pos (height i ic)) (w.i₃ _ hz)
  · rw [Fold.three O ec w.outer hy (differentiableAt_of_deriv_ne_zero (w.e₃ _ hk).ne)]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (height e ec)) (w.e₃ _ hk)

end Forces

variable {c : Perko.Chart} {s₁ s₂ : Response.Side c} {a b : ℝ}
    (d : s₁.Data Mi ti E a) (w : s₂.Data Me te E b) {I : d.v.Folding} {O : w.v.Folding}

/-- The only additional input concerns convex quadratics, independently
of the given contact. -/
theorem fit (m : Models.Comparison) (f : Forces I O)
    (hl : deriv I.W (I.H d.v.h) ≤ 1/4) (h₀ : Mi E = Me E) (h₁ : ti E = te E)
    (h₂ : deriv ti E = deriv te E) : Nonempty (QuarterFit ti te E) := by
  rw [(I.slope _ (Fold.mem I ⟨d.v.pos,le_rfl⟩)).deriv] at hl
  obtain ⟨di⟩ := d.v.continuation d.stop d.peak d.simple
  obtain ⟨de⟩ := w.v.continuation w.stop w.peak w.simple
  let A := Profile.data d I rfl
  let B := Profile.data w O h₁
  have hu : A.U 0 = I.H d.v.h := congrArg I.H d.v.Xstop
  have hv : B.U 0 = O.H w.v.h := congrArg O.H w.v.Xstop
  obtain ⟨q⟩ := Forces.pair di de A B rfl h₁.symm h₀ hl rfl rfl rfl rfl rfl rfl hu hv f
  exact q.fit m h₀ h₂

theorem at_contact (m : Models.Comparison) (f : Forces I O)
    (hl : deriv I.W (I.H d.v.h) ≤ 1/4) (h₀ : Mi E = Me E)
    (h₁ : deriv (Mi-Me) E = 0) (h₂ : iteratedDeriv 2 (Mi-Me) E = 0) :
    Nonempty (QuarterFit ti te E) ∧ 0 < iteratedDeriv 3 (Mi-Me) E := by
  have smooth {M τ : ℝ → ℝ} (v : Response.Traversal M τ E) : ContDiffAt ℝ 3 M E := by
    have h := (v.right (left_mem_Ico.mpr v.pos)).1.smooth
    have hh : ContDiffAt ℝ ω (fun y => v.g (y,0)) E :=
      h.comp E (contDiffAt_id.prodMk contDiffAt_const)
    exact (hh.congr_of_eventuallyEq v.final.symm).of_le le_top
  obtain ⟨ht,hd,he⟩ := duration_transfer (smooth d.v) (smooth w.v) d.v.duration w.v.duration
    d.v.multiplier w.v.multiplier h₁ h₂
  obtain ⟨p⟩ := fit d w m f hl h₀ ht hd
  rw [he]
  exact ⟨⟨p⟩,mul_pos (Real.exp_pos _) (sub_pos.mpr (p.duration_second_lt ht hd))⟩

end
end FourCycles.Quarter
