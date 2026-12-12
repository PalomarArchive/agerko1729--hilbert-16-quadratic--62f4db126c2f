module

public import FourCycles.JacobiBoundary

@[expose] public section

/-!
# Green identity for a physical flight

A simple damping zero gives a pole of order five in the
transverse coordinate. The smaller Jacobi column vanishes
quadratically there. Together these estimates yield a curvature
pole of order at most five halves in the projective coordinate.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter Response FourCycles.Flight
open scoped Topology ContDiff

namespace Motion

private theorem power_id {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    (u/x^2)^(5/2:ℝ)*x^5 = u^(5/2:ℝ) := by
  have he : (x^2)^(5/2:ℝ) = x^5 := by
    rw [← Real.rpow_natCast_mul hx.le]
    norm_num
  rw [Real.div_rpow hu (sq_nonneg x),he,div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')]

def scaled (C : Columns) (b : ℝ → ℝ) (s : ℝ) :=
  min (C.r s) (1-C.r s)^(5/2:ℝ) * (2*b s*C.Y s/(C.rate s)^2)

theorem scaled_cont (C : Columns) {b : ℝ → ℝ} (hb : ContinuousOn b (Ioo 0 C.t)) :
    ContinuousOn (scaled C b) (Ioo 0 C.t) := by
  have hr := C.r_cont.mono Ioo_subset_Icc_self
  have hd := C.rate_cont.mono Ioo_subset_Icc_self
  have hy := (C.uCont.add C.vCont).mono Ioo_subset_Icc_self
  have hm : ContinuousOn (fun s => min (C.r s) (1-C.r s)) (Ioo 0 C.t) :=
    hr.inf (continuousOn_const.sub hr)
  exact (hm.rpow_const (fun _ _ => .inr (by norm_num))).mul
    (((continuousOn_const.mul hb).mul hy).div (hd.pow 2)
      (fun _ hs => pow_ne_zero _ (C.rate_pos (Ioo_subset_Icc_self hs)).ne'))

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)
  (ha : v.a 0 = 0) (hp : deriv v.a 0 ≠ 0)
  (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)

include ha hp in
private theorem scaled_limit (C : Columns) {l : Filter ℝ} {s₀ : ℝ} {f : ℝ → ℝ}
    (ht : s₀ ∈ Icc 0 C.t) (hl : l ≤ 𝓝 s₀) (hi : ∀ᶠ s in l, s ∈ Ioo 0 C.t)
    (hm : ∀ᶠ s in l, min (C.r s) (1-C.r s) = f s/C.Y s)
    (hy : Tendsto (eval v v.Y) l (𝓝[>] 0)) (hf : FiniteLimit (fun s => f s/(eval v v.Y s)^2) l) :
    FiniteLimit (scaled C (curvature v)) l := by
  have h₀ : l ≤ 𝓝[Icc 0 C.t] s₀ :=
    le_inf hl (le_principal_iff.mpr (hi.mono fun _ h => Ioo_subset_Icc_self h))
  have hY : Tendsto C.Y l (𝓝 (C.Y s₀)) := ((C.uCont.add C.vCont) _ ht).mono_left h₀
  have hJ := (C.rate_cont _ ht).mono_left h₀
  have hne := (C.y_pos ht).ne'
  have hn := (C.rate_pos ht).ne'
  obtain ⟨d,hD⟩ := (growth v ha hp).2.2
  obtain ⟨k,hk⟩ := hf
  have he := ((hk.div hY hne).rpow_const (p := (5/2:ℝ)) (.inr (by norm_num))).mul
    ((((hD.comp hy).const_mul 2).mul hY).div (hJ.pow 2) (pow_ne_zero _ hn))
  refine ⟨_,he.congr' ?_⟩
  filter_upwards [hi,hm,hy.eventually self_mem_nhdsWithin] with s hs hh hx
  have hc : C.r s ∈ Ioo (0:ℝ) 1 := by rw [←C.r_image_open]; exact mem_image_of_mem _ hs
  have hu : 0 ≤ f s/C.Y s := hh ▸ le_min hc.1.le (sub_nonneg.mpr hc.2.le)
  have hw := power_id hx hu
  change (f s/(eval v v.Y s)^2/C.Y s)^(5/2:ℝ) * (2*((eval v v.Y s)^5*curvature v s)*C.Y s/(C.rate s)^2)
    = scaled C (curvature v) s
  rw [scaled,hh,div_right_comm,←hw]
  ring

include ha hp

theorem scaled_left : FiniteLimit (scaled (columns v hv hd) (curvature v)) (𝓝[>] 0) := by
  let C := columns v hv hd
  apply scaled_limit v ha hp C (left_mem_Icc.mpr C.t_pos.le) nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT C.t_pos) _ (pos_left v) (small_first v ha)
  filter_upwards [Ioo_mem_nhdsGT C.turn.1] with s hs
  have h := C.r_strictMono ⟨hs.1.le,(hs.2.trans C.turn.2).le⟩ (Ioo_subset_Icc_self C.turn) hs.2
  rw [C.r_turn] at h
  rw [min_eq_left (by linarith only [h])]
  rfl

theorem scaled_right : FiniteLimit (scaled (columns v hv hd) (curvature v)) (𝓝[<] (τ E)) := by
  let C := columns v hv hd
  apply scaled_limit v ha hp C (right_mem_Icc.mpr C.t_pos.le) nhdsWithin_le_nhds
    (Ioo_mem_nhdsLT C.t_pos) _ (pos_right v) (small_last v ha hd.ne')
  filter_upwards [Ioo_mem_nhdsLT C.turn.2] with s hs
  have hc : s ∈ Icc 0 C.t := ⟨(C.turn.1.trans hs.1).le,hs.2.le⟩
  have h := C.r_strictMono (Ioo_subset_Icc_self C.turn) hc hs.1
  rw [C.r_turn] at h
  rw [min_eq_right (by linarith only [h])]
  change 1-C.V s/C.Y s = C.U s/C.Y s
  have hy := (C.y_pos hc).ne'
  field_simp
  unfold Columns.Y
  ring

end Motion

namespace Motion

theorem finite_bound {f : ℝ → ℝ} {t : ℝ} (hc : ContinuousOn f (Ioo 0 t))
    (hl : FiniteLimit f (𝓝[>] 0)) (hr : FiniteLimit f (𝓝[<] t)) :
    ∃ z, 0 ≤ z ∧ ∀ s ∈ Ioo 0 t, |f s| ≤ z := by
  obtain ⟨L,hL⟩ := hl
  obtain ⟨R,hR⟩ := hr
  obtain ⟨x,hx,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hL.abs.eventually_lt_const (lt_add_one |L|))
  obtain ⟨y,hy,hf⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hR.abs.eventually_lt_const (lt_add_one |R|))
  have hsub : Icc x y ⊆ Ioo 0 t := fun _ hs => ⟨hx.trans_le hs.1,hs.2.trans_lt hy⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn (hc.abs.mono hsub)).bddAbove
  refine ⟨max (|L|+1) (max (|R|+1) M), (by positivity),?_⟩
  intro s hs
  rcases lt_or_ge s x with h | h
  · exact (show |f s| < |L|+1 from he ⟨hs.1,h⟩).le.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rcases lt_or_ge y s with h' | h'
  · exact (show |f s| < |R|+1 from hf ⟨h',hs.2⟩).le.trans (le_max_left _ _)
  · exact (hM ⟨s,⟨h,h'⟩,rfl⟩).trans (le_max_right _ _)

theorem pole_of_scaled (C : Columns) (b : ℝ → ℝ) (hb : ContinuousOn b (Ioo 0 C.t))
    (hl : FiniteLimit (scaled C b) (𝓝[>] 0)) (hr : FiniteLimit (scaled C b) (𝓝[<] C.t)) :
    Nonempty (Pole (C.Z b)) := by
  obtain ⟨K,hK,hbound⟩ := finite_bound (scaled_cont C hb) hl hr
  refine ⟨K,hK,?_⟩
  intro x hx
  have hp := lt_min hx.1 (sub_pos.mpr hx.2)
  have h := hbound _ (C.time_open hx)
  rw [scaled,C.r_time (Ioo_subset_Icc_self hx),abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _)] at h
  rw [Real.rpow_neg hp.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _),mul_comm]
  exact h

variable {M τ : ℝ → ℝ} {E : ℝ} (v : Traversal M τ E)
  (ha : v.a 0 = 0) (hp : deriv v.a 0 ≠ 0)
  (hv : DX v.V (E,v.out v.h) ≠ 0) (hd : 0 < deriv τ E)

include ha hp

/-- The singular endpoint estimate for the actual flight. -/
def pole : Pole ((columns v hv hd).Z (curvature v)) :=
  Classical.choice (pole_of_scaled (columns v hv hd) (curvature v)
    (curvature_cont v hv) (scaled_left v ha hp hv hd) (scaled_right v ha hp hv hd))

/-- Equation (15.4) for the physical kinetic family, including
ordinary integrability. No convergence assumption on nearby
truncated flights is needed. -/
def boundary : Boundary v hv hd :=
  (split v ha hp hv hd).bounds (pole v ha hp hv hd) (rate v hv hd)
    (columns v hv hd).J_cont ((columns v hv hd).Z_cont (curvature_cont v hv))

def flight : SingularFlight (deriv τ E) (iteratedDeriv 2 τ E) :=
  singular v hv hd (boundary v ha hp hv hd)

theorem identity :
    let C := columns v hv hd
    4*(1/2+iteratedDeriv 2 τ E/(deriv τ E)^2) =
      -2*(C.J 0+C.J 1)-deriv (deriv C.J) (1/2) - ∫ r in (0:ℝ)..1, weighted (C.Z (curvature v)) r :=
  (boundary v ha hp hv hd).flight.variation

end Motion

end FourCycles.Jacobi
