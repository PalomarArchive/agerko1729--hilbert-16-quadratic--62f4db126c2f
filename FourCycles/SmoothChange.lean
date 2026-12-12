module

public import FourCycles.Transport
public import FourCycles.Normal
public import FourCycles.ReturnMultiplier
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! # Hyperbolic returns under smooth coordinate changes and reversal of time -/

namespace FourCycles.Conjugacy
open Set Filter
open scoped Topology

variable {F G : Field} (e : Conjugacy F G)

theorem change_velocity {z : ℝ → Plane} {a t : ℝ}
    (h : HasDerivAt z (F.eval (z (e.scale * t + a))) (e.scale * t + a)) :
    HasDerivAt (fun u => e.map (z (e.scale * u + a))) (G.eval (e.map (z (e.scale * t + a)))) t := by
  have hd : HasDerivAt (fun u => e.scale * u + a) e.scale t := by
    simpa using ((hasDerivAt_id t).const_mul e.scale).add_const a
  have hu := (e.df _).hasFDerivAt.comp_hasDerivAt t (h.scomp t hd)
  simpa only [Function.comp_def, map_smul, ← e.velocity] using hu

theorem firstHit {S : Set Plane} {x y : Plane} (hs : 0 < e.scale) (h : F.FirstHit S x y) :
    G.FirstHit (e.map '' S) (e.map x) (e.map y) := by
  obtain ⟨T,hT,z,hx,hy,hz,hn⟩ := h
  have he : e.scale * (T / e.scale) = T := mul_div_cancel₀ _ e.nz
  refine ⟨T / e.scale, div_pos hT hs, fun t => e.map (z (e.scale*t+0)),
    by simp [hx], by simp [he,hy], ?_, ?_⟩
  · intro t ht
    apply e.change_velocity
    rw [add_zero]
    exact hz _ ⟨mul_nonneg hs.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hs.le).trans_eq he⟩
  · rintro t ht ⟨u,hu,eq⟩
    apply hn _ ⟨mul_pos hs ht.1, (mul_lt_mul_of_pos_left ht.2 hs).trans_eq he⟩
    have heq : u = z (e.scale * t) := by simpa using e.map.injective eq
    exact heq ▸ hu

theorem firstHit_reverse {S : Set Plane} {x y : Plane} (hs : e.scale < 0) (h : F.FirstHit S x y) :
    G.FirstHit (e.map '' S) (e.map y) (e.map x) := by
  obtain ⟨T,hT,z,hx,hy,hz,hn⟩ := h
  have he : e.scale * (-T / e.scale) = -T := mul_div_cancel₀ _ e.nz
  refine ⟨-T / e.scale, div_pos_of_neg_of_neg (neg_neg_of_pos hT) hs,
    fun t => e.map (z (e.scale*t+T)), by simp [hy], by simp [he,hx], ?_, ?_⟩
  · intro t ht
    have hlo := mul_le_mul_of_nonpos_left ht.2 hs.le
    have hhi := mul_nonpos_of_nonpos_of_nonneg hs.le ht.1
    exact e.change_velocity (hz _ ⟨by linarith, by linarith⟩)
  · rintro t ht ⟨u,hu,eq⟩
    have hlo := mul_lt_mul_of_neg_left ht.2 hs
    have hhi := mul_neg_of_neg_of_pos hs ht.1
    exact hn (e.scale*t+T) ⟨by linarith, by linarith⟩ (e.map.injective eq ▸ hu)

private theorem wedge_image (A : Plane →L[ℝ] Plane) (v w : Plane) :
    wedge (A v) (A w) = wedge (A (1,0)) (A (0,1)) * wedge v w := by
  have he (x : Plane) : A x = x.1 • A (1,0) + x.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he v, he w]
  dsimp [wedge]
  ring

/-- The section stays transverse even for an orientation-reversing diffeomorphism. -/
theorem transverse {σ : ℝ → Plane} {r : ℝ} (hs : DifferentiableAt ℝ σ r)
    (ht : wedge (deriv σ r) (F.eval (σ r)) ≠ 0) :
    wedge (deriv (e.map ∘ σ) r) (G.eval (e.map (σ r))) ≠ 0 := by
  let L := fderiv ℝ e.map (σ r)
  have hd : deriv (e.map ∘ σ) r = L (deriv σ r) :=
    ((e.df _).hasFDerivAt.comp_hasDerivAt r hs.hasDerivAt).deriv
  have hne : wedge (L (deriv σ r)) (L (F.eval (σ r))) ≠ 0 := by
    intro h
    have he := wedge_image (fderiv ℝ e.map.symm (e.map (σ r))) (L (deriv σ r)) (L (F.eval (σ r)))
    rw [h, mul_zero] at he
    exact ht (by simpa only [L, e.cancel_derivative] using he)
  rw [hd, e.velocity]
  have hid (x y : Plane) : wedge x (e.scale • y) = e.scale * wedge x y := by
    dsimp [wedge]; ring
  rw [hid]
  exact mul_ne_zero e.nz hne

private theorem inverse_germ {P : ℝ → ℝ} {r : ℝ} (hc : ContDiffAt ℝ 3 P r)
    (hf : P r = r) (hd : deriv P r ≠ 0) :
    ∃ Q : ℝ → ℝ, Q r = r ∧ ContDiffAt ℝ 3 Q r ∧
      P ∘ Q =ᶠ[𝓝 r] id ∧ deriv P r * deriv Q r = 1 := by
  have hn : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have he := (hc.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hd
  let Q := hc.localInverse he hn
  have hq : Q r = r := by simpa only [hf] using hc.localInverse_apply_image he hn
  have hQ : ContDiffAt ℝ 3 Q r := by simpa only [hf] using hc.to_localInverse he hn
  have hh : P ∘ Q =ᶠ[𝓝 r] id := by
    have hi := (hc.hasStrictFDerivAt' he hn).eventually_right_inverse
    rw [hf] at hi
    exact hi
  refine ⟨Q,hq,hQ,hh,?_⟩
  have hi := hh.deriv_eq
  rw [deriv_comp r (hq.symm ▸ hc.differentiableAt hn) (hQ.differentiableAt hn), hq, deriv_id] at hi
  exact hi

theorem returnAt {Γ : Orbit} {P : ℝ → ℝ} {r : ℝ} (h : ReturnAt F Γ P r)
    (hc : ContDiff ℝ 3 e.map) :
    ∃ Q, ReturnAt G (e.map '' Γ) Q r ∧
      ((0 < e.scale ∧ Q = P) ∨ (e.scale < 0 ∧ deriv P r * deriv Q r = 1)) := by
  obtain ⟨σ,l,u,hr,hσ,hsm,hinj,htr,hev⟩ := h.chart
  have hm : (e.map ∘ σ) r ∈ e.map '' Γ := mem_image_of_mem _ hσ
  have hsm' : ContDiffOn ℝ 3 (e.map ∘ σ) (Ioo l u) := hc.comp_contDiffOn hsm
  have hinj' : InjOn (e.map ∘ σ) (Ioo l u) :=
    fun _ ha _ hb he => hinj ha hb (e.map.injective he)
  have ht := e.transverse ((hsm.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
    (by norm_num)) htr
  rcases lt_or_gt_of_ne e.nz with hs | hs
  · obtain ⟨Q,hq,hQ,hid,hder⟩ := inverse_germ h.smooth h.fixed h.deriv_pos.ne'
    refine ⟨Q, ⟨e.periodic h.periodic,hq,hQ,e.map ∘ σ,l,u,hr,hm,hsm',hinj',ht,?_⟩,
      .inr ⟨hs,hder⟩⟩
    have he : Tendsto Q (𝓝 r) (𝓝 r) := by simpa only [hq] using hQ.continuousAt.tendsto
    filter_upwards [he.eventually (isOpen_Ioo.mem_nhds hr), he.eventually hev, hid] with x hx hh hi
    refine ⟨hx, ?_⟩
    have ha := e.firstHit_reverse hs hh.2
    change P (Q x) = x at hi
    rw [hi, image_image] at ha
    exact ha
  · refine ⟨P, ⟨e.periodic h.periodic,h.fixed,h.smooth,e.map ∘ σ,l,u,hr,hm,hsm',hinj',ht,?_⟩,
      .inl ⟨hs,rfl⟩⟩
    filter_upwards [hev] with x hx
    have hh := e.firstHit hs hx.2
    rw [image_image] at hh
    exact ⟨hx.1,hh⟩

theorem hyperbolic {Γ : Orbit} (hc : ContDiff ℝ 3 e.map) (h : F.hyperbolic Γ) :
    G.hyperbolic (e.map '' Γ) := by
  obtain ⟨P,r,hp,hne⟩ := h
  obtain ⟨Q,hq,hs⟩ := e.returnAt hp hc
  refine ⟨Q,r,hq,?_⟩
  rcases hs with ⟨_,rfl⟩ | ⟨_,he⟩
  · exact hne
  · intro hd
    rw [hd, mul_one] at he
    exact hne he

theorem hyperbolic_le (a : Plane) (hc : ContDiff ℝ 3 e.map) :
    (F.hyperbolicNest a).encard ≤ (G.hyperbolicNest (e.map a)).encard := by
  have hinj : Function.Injective (fun s : Orbit => e.map '' s) := by
    intro s t he
    have h := congrArg (fun u => e.map ⁻¹' u) he
    simpa only [preimage_image_eq _ e.map.injective] using h
  rw [← hinj.encard_image (F.hyperbolicNest a)]
  apply encard_mono
  rintro _ ⟨Γ,⟨hm,hy⟩,rfl⟩
  exact ⟨e.nest hm,e.hyperbolic hc hy⟩

end FourCycles.Conjugacy
