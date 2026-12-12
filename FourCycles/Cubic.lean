module

public import FourCycles.Response
public import FourCycles.Singular
public import FourCycles.Transfer

@[expose] public section

/-!
# Direct cubic comparisons

The data at a section and the sign formula (4.1) are the same for both
comparisons. In the ordinary comparison the paper subtracts interior from
exterior, in the reflected comparison right from left. The common convention
in `direct_positive` is interior minus exterior or left minus right.

These are conditional forms of Theorems 4.8 and 4.11. The comparison surface
and estimates on its derivative along each arc are explicit inputs. This
module proves propagation through the turn singularity and changes of branch,
section matching, and the cubic sign. It does not construct the models of §4.2
or derive the transport estimates from hypotheses on the two forces.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles
namespace Cubic

/-- Data for a regular excursion. The functions `z,T,G` take elapsed time
from the turn as argument. Only `τ` and `M` take launch energy as argument. -/
structure Arc (M : ℝ → ℝ) (E : ℝ) where
  τ : ℝ → ℝ
  duration_pos : 0 < τ E
  smooth : ContDiffAt ℝ 2 τ E
  energy : deriv M =ᶠ[𝓝 E] fun u => Real.exp (-τ u)
  p : ℝ
  n : ℝ
  n_pos : 0 < n
  p_gt : n < p
  launch : E = p ^ 2 / 2
  terminal : M E = n ^ 2 / 2
  z : ℝ → ℝ
  T : ℝ → ℝ
  G : ℝ → ℝ
  z_eq : z (τ E) = Response.z p n
  T_eq : T (τ E) = Response.T (Response.Q (τ E) p n) (deriv τ E)
  G_eq : G (τ E) = Response.G (Response.Q (τ E) p n) (deriv τ E) (iteratedDeriv 2 τ E)
  z_pos : ∀ t ∈ Ioc 0 (τ E), 0 < z t
  expansion : ∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 (τ E)) ∧
    ∀ t ∈ Ioc 0 (τ E), z t = t / 6 + t ^ 3 * w t
  response : ∀ t ∈ Ioo 0 (τ E), HasDerivAt G (G t / z t + Response.C t (z t)) t

variable {MI MO : ℝ → ℝ} {E : ℝ}

/-- The matched values in (4.1) come from the energy, multiplier and second
derivative. In particular no equality of the section speeds needs to be assumed. -/
theorem section_match (i : Arc MI E) (o : Arc MO E)
    (hi : ContDiffAt ℝ 3 MI E) (ho : ContDiffAt ℝ 3 MO E)
    (h0 : (MI - MO) E = 0) (h1 : deriv (MI - MO) E = 0)
    (h2 : iteratedDeriv 2 (MI - MO) E = 0) :
    i.τ E = o.τ E ∧ i.z (i.τ E) = o.z (o.τ E) ∧ i.T (i.τ E) = o.T (o.τ E) ∧
      iteratedDeriv 3 (MI - MO) E =
        Real.exp (-o.τ E) * (Response.Q (o.τ E) o.p o.n) ^ 2 *
          (o.G (o.τ E) - i.G (i.τ E)) := by
  obtain ⟨ht, hu, hv⟩ := duration_transfer hi ho i.smooth o.smooth i.energy o.energy h1 h2
  change MI E - MO E = 0 at h0
  have hp : i.p = o.p := by
    nlinarith [i.n_pos, i.p_gt, o.n_pos, o.p_gt, i.launch, o.launch]
  have hn : i.n = o.n := by
    nlinarith [i.n_pos, o.n_pos, i.terminal, o.terminal]
  refine ⟨ht, ?_, ?_, ?_⟩
  · rw [i.z_eq, o.z_eq, hp, hn]
  · rw [i.T_eq, o.T_eq, ht, hp, hn, hu]
  · rw [hv, i.G_eq, o.G_eq, ht, hp, hn, hu, mul_assoc,
      Response.G_sub (Response.Q_pos o.n_pos o.p_gt).ne']

/-- Evaluate the instantaneous fit at the measured response data. -/
def Arc.fitted (a : Arc MI E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  K t (a.z t) (a.T t)

/-- The scalar transport residual relative to (4.2), evaluated at smooth points. -/
def Arc.residual (a : Arc MI E) (K : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (a.fitted K) t - (a.fitted K t / a.z t + Response.C t (a.z t))

/-- Positive orientation tests an upper fit, negative orientation a lower fit. -/
def Arc.gap (a : Arc MI E) (K : ℝ → ℝ → ℝ → ℝ) (σ t : ℝ) : ℝ :=
  σ * (a.fitted K t - a.G t)

theorem Arc.gap_deriv (a : Arc MI E) {K : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo 0 (a.τ E)) (hf : DifferentiableAt ℝ (a.fitted K) t) (σ : ℝ) :
    HasDerivAt (a.gap K σ) (1 / a.z t * a.gap K σ t + σ * a.residual K t) t := by
  apply ((hf.hasDerivAt.sub (a.response t ht)).const_mul σ).congr_deriv
  unfold Arc.gap Arc.residual
  ring

/-- The turn estimate and the inequalities on regular branches needed from
Theorem 4.8 or Theorem 4.11. -/
structure Side (a : Arc MI E) (K : ℝ → ℝ → ℝ → ℝ) (σ : ℝ) : Prop where
  cont : ContinuousOn (a.gap K σ) (Ioc 0 (a.τ E))
  initial : ∃ c : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), -c * t ^ 7 ≤ a.gap K σ t
  branches : ∀ l r : ℝ, 0 < l → l < r → r < a.τ E → ∃ J : Finset ℝ,
    ∀ t ∈ Ioo l r, t ∉ J → DifferentiableAt ℝ (a.fitted K) t ∧ 0 ≤ σ * a.residual K t

/-- A nonzero gap anywhere in open time supplies strictness. This form
accommodates the uniqueness argument on the exterior in Theorem 4.8. -/
def Nonidentity (a : Arc MI E) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ t ∈ Ioo 0 (a.τ E), a.fitted K t ≠ a.G t

/-- The strict interior transport inequality in the reflected case also suffices. -/
theorem nonidentity_of_residual (a : Arc MI E) {K : ℝ → ℝ → ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Ioo 0 (a.τ E)) (hr : a.residual K t ≠ 0) : Nonidentity a K := by
  unfold Nonidentity
  by_contra! he
  have hm : a.fitted K =ᶠ[𝓝 t] a.G :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ht) (fun u hu => he u hu)
  exact hr (by rw [Arc.residual, hm.deriv_eq, (a.response t ht).deriv, he t ht, sub_self])

theorem Side.compare {a : Arc MI E} {K : ℝ → ℝ → ℝ → ℝ} {σ : ℝ}
    (h : Side a K σ) (hσ : σ ≠ 0) :
    0 ≤ a.gap K σ (a.τ E) ∧ (Nonidentity a K → 0 < a.gap K σ (a.τ E)) := by
  obtain ⟨w, hc, he⟩ := a.expansion
  have ha := Singular.second_regular_part hc he a.z_pos
  have hy : Singular.Growth 6 (fun t => 1 / a.z t) (a.gap K σ) (a.τ E) := by
    refine ⟨h.cont, h.initial, ?_⟩
    intro l r hl hlr hr
    obtain ⟨J, hJ⟩ := h.branches l r hl hlr hr
    refine ⟨J, ?_⟩
    intro t ht hj
    obtain ⟨hf, hp⟩ := hJ t ht hj
    have hd := a.gap_deriv ⟨hl.trans ht.1, ht.2.trans hr⟩ hf σ
    exact ⟨hd.differentiableAt, hd.deriv.symm ▸ le_add_of_nonneg_right hp⟩
  obtain ⟨hw, hs⟩ := hy.compare a.duration_pos ha
  refine ⟨hw _ ⟨a.duration_pos, le_rfl⟩, ?_⟩
  rintro ⟨t, ht, hn⟩
  exact hs ⟨t, ht, mul_ne_zero hσ (sub_ne_zero.mpr hn)⟩

end Cubic

/-- The direct alternatives of §12.7, stated as analytic comparison data.
The strict side is the exterior in the ordinary case and the left in the
reflected case. Both sides use the same surface. -/
def DirectComparison (MI MO : ℝ → ℝ) (E : ℝ) : Prop :=
  ∃ (i : Cubic.Arc MI E) (o : Cubic.Arc MO E) (K : ℝ → ℝ → ℝ → ℝ),
    Cubic.Side i K 1 ∧ Cubic.Side o K (-1) ∧ (Cubic.Nonidentity i K ∨ Cubic.Nonidentity o K)

/-- Strict cubic sign for the marked minus unmarked energy, using the direct
comparison data of §4.3. No strict inequality at the section is assumed. -/
theorem direct_positive {MI MO : ℝ → ℝ} {E : ℝ}
    (hd : DirectComparison MI MO E)
    (hi : ContDiffAt ℝ 3 MI E) (ho : ContDiffAt ℝ 3 MO E)
    (_hO : 0 < deriv MO E) (h0 : (MI - MO) E = 0) (h1 : deriv (MI - MO) E = 0)
    (h2 : iteratedDeriv 2 (MI - MO) E = 0) :
    0 < iteratedDeriv 3 (MI - MO) E := by
  obtain ⟨i, o, K, hki, hko, hne⟩ := hd
  obtain ⟨ht, hz, hT, hG⟩ := Cubic.section_match i o hi ho h0 h1 h2
  have hk : i.fitted K (i.τ E) = o.fitted K (o.τ E) := by
    rw [Cubic.Arc.fitted, Cubic.Arc.fitted, hz, hT, ht]
  obtain ⟨hwi, hsi⟩ := hki.compare one_ne_zero
  obtain ⟨hwo, hso⟩ := hko.compare (by norm_num)
  simp only [Cubic.Arc.gap, one_mul, neg_mul, hk] at hwi hwo hsi hso
  rw [hG]
  apply mul_pos (mul_pos (Real.exp_pos _) (pow_pos (Response.Q_pos o.n_pos o.p_gt) 2))
  rcases hne with h | h
  · linarith [hsi h]
  · linarith [hso h]

end FourCycles
