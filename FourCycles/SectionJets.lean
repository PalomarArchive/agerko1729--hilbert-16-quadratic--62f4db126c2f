module

public import FourCycles.KineticResponse

@[expose] public section

/-!
# Kinetic energy at nearby regular rows

An implicit crossing time is chosen by nearness to the reference
time. This yields a single analytic germ at every regular crossing,
even if the same row is visited in other parts of the trajectory.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response

noncomputable section
open Flight

variable {Y V : Family} {u s y : ℝ}

private theorem implicit_row (hY : ContDiffAt ℝ ω Y (u,s)) (hy : Y (u,s) = y)
    (hd : DX Y (u,s) ≠ 0) :
    ∃ τ : Family, τ (u,y) = s ∧ ContDiffAt ℝ ω τ (u,y) ∧
      (∀ᶠ q in 𝓝 (u,y), Y (q.1,τ q) = q.2) ∧
      (∀ᶠ w in 𝓝 ((u,y),s), Y (w.1.1,w.2) = w.1.2 → τ w.1 = w.2) := by
  let f := fun w : Plane × ℝ => Y (w.1.1, w.2) - w.1.2
  have hc : ContDiffAt ℝ ω f ((u,y),s) :=
    (hY.comp ((u,y),s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have h₀ : f ((u,y),s) = 0 := sub_eq_zero.mpr hy
  have hh : HasDerivAt (fun t => f ((u,y),t)) (fderiv ℝ f ((u,y),s) (0,1)) s :=
    (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (u,y)).prodMk (hasDerivAt_id s))
  rw [← hh.unique ((derivative_DX hY).sub_const y)] at hd
  have hi : (fderiv ℝ f ((u,y),s) ∘L .inr ℝ Plane ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi, ?_, ?_⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with q hq
    exact sub_eq_zero.mp (hq.trans h₀)
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with w hw he
    exact hw.mp ((sub_eq_zero.mpr he).trans h₀.symm)

/-- Choose the nearest crossing to the specified reference. Existence
of a nearest crossing is only needed near regular rows. -/
def crossing (Y : Family) (t : ℝ → ℝ) (q : Plane) : ℝ :=
  Classical.epsilon (fun s => Y (q.1,s) = q.2 ∧ ∀ r, Y (q.1,r) = q.2 →
    dist s (t q.2) ≤ dist r (t q.2))

variable {t : ℝ → ℝ}

theorem crossing_eq (he : Y (u,t y) = y) : crossing Y t (u,y) = t y := by
  have h : ∃ s, Y (u,s) = y ∧ ∀ r, Y (u,r) = y → dist s (t y) ≤ dist r (t y) :=
    ⟨t y, he, fun x _ => by simp⟩
  have h' := (Classical.epsilon_spec h).2 (t y) he
  rw [dist_self] at h'
  exact dist_eq_zero.mp (h'.antisymm dist_nonneg)

theorem crossing_smooth (hY : ContDiffAt ℝ ω Y (u,t y)) (hy : Y (u,t y) = y)
    (hd : DX Y (u,t y) ≠ 0) (ht : ContinuousAt t y) :
    ContDiffAt ℝ ω (crossing Y t) (u,y) ∧
    (∀ᶠ q in 𝓝 (u,y), Y (q.1,crossing Y t q) = q.2) ∧
    (∀ᶠ w in 𝓝 ((u,y),t y), Y (w.1.1,w.2) = w.1.2 → crossing Y t w.1 = w.2) := by
  obtain ⟨τ, hτ, hc, hh, hu⟩ := implicit_row hY hy hd
  obtain ⟨U, hU, W, hW, hu'⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  have hclose : ∀ᶠ q in 𝓝 (u,y), dist (τ q) (t q.2) + dist (t q.2) (t y) < ε := by
    have ht' : ContinuousAt (fun q : Plane => t q.2) (u,y) := ht.comp continuousAt_snd
    apply ((hc.continuousAt.dist ht').add (ht'.dist continuousAt_const)).eventually_lt_const
    simpa [hτ] using hε
  have he : crossing Y t =ᶠ[𝓝 (u,y)] τ := by
    filter_upwards [hU, hclose, hh] with q hq hc' he
    have hnear (r : ℝ) (hr : Y (q.1,r) = q.2) (hr' : dist r (t q.2) ≤ dist (τ q) (t q.2)) :
        τ q = r := by
      have hdist : dist r (t y) < ε := lt_of_le_of_lt (dist_triangle r (t q.2) (t y))
        (by linarith)
      exact hu' (a := (q,r)) ⟨hq, hεW hdist⟩ hr
    have hex : ∃ s, Y (q.1,s) = q.2 ∧ ∀ r, Y (q.1,r) = q.2 →
        dist s (t q.2) ≤ dist r (t q.2) := by
      refine ⟨τ q, he, fun r hr => ?_⟩
      rcases le_total (dist (τ q) (t q.2)) (dist r (t q.2)) with h | h
      · exact h
      rw [hnear r hr h]
    have h := Classical.epsilon_spec hex
    exact (hnear _ h.1 (h.2 _ he)).symm
  refine ⟨hc.congr_of_eventuallyEq he, ?_, ?_⟩
  · filter_upwards [he, hh] with q hq hq'
    rwa [hq]
  · filter_upwards [continuousAt_fst.eventually he, hu] with w hw hw' h
    exact hw.trans (hw' h)

def energy (V : Family) : Family := fun q => V q ^ 2 / 2

def atRow (Y V : Family) (t : ℝ → ℝ) : Family :=
  fun q => energy V (q.1,crossing Y t q)

theorem atRow_eq (he : Y (u,t y) = y) : atRow Y V t (u,y) = energy V (u,t y) := by
  rw [atRow, crossing_eq he]

/-- For an implicit section time the moving time term cancels.
In particular the variation at a fixed row has a regular limit at
a turn even though the section time need not be differentiable there. -/
theorem row_rates {U τ : Family} {c : ℝ} {q : Plane}
    (hY : ContDiffAt ℝ ω Y (q.1,τ q)) (hU : ContDiffAt ℝ ω U (q.1,τ q))
    (ht : ContDiffAt ℝ ω τ q) (he : ∀ᶠ w in 𝓝 q, Y (w.1,τ w) = w.2)
    (h : DX U (q.1,τ q) = c * DX Y (q.1,τ q)) :
    let f := fun w : Plane => U (w.1,τ w)
    DX f q = c ∧ D f q = D U (q.1,τ q) - c * D Y (q.1,τ q) := by
  let f := fun w : Plane => U (w.1,τ w)
  have hf : ContDiffAt ℝ ω f q := hU.comp q (contDiffAt_fst.prodMk ht)
  have h₁ : (fun x => Y (q.1,τ (q.1,x))) =ᶠ[𝓝 q.2] id :=
    (continuousAt_const.prodMk continuousAt_id).eventually he
  have h₂ : (fun u => Y (u,τ (u,q.2))) =ᶠ[𝓝 q.1] fun _ => q.2 :=
    (continuousAt_id.prodMk continuousAt_const).eventually he
  have hy₁ := (derivative_DX hY).comp q.2 (derivative_DX ht)
  have hy₂ := event_deriv (τ := fun u => τ (u,q.2)) (hY.differentiableAt (by simp))
    (derivative_D ht).differentiableAt
  have hu₁ := (derivative_DX hU).comp q.2 (derivative_DX ht)
  have hu₂ := event_deriv (τ := fun u => τ (u,q.2)) (hU.differentiableAt (by simp))
    (derivative_D ht).differentiableAt
  have hyy := hy₁.unique ((hasDerivAt_id q.2).congr_of_eventuallyEq h₁)
  have hyy' := hy₂.unique ((hasDerivAt_const q.1 q.2).congr_of_eventuallyEq h₂)
  change DX f q = c ∧ D f q = _
  rw [(derivative_DX hf).unique hu₁, (derivative_D hf).unique hu₂]
  constructor
  · rw [h, mul_assoc, hyy, mul_one]
  · change D Y (q.1,τ q) + _ * DX Y (q.1,τ q) = 0 at hyy'
    change D U (q.1,τ q) + _ * DX U (q.1,τ q) = _
    rw [h]
    linear_combination c * hyy'

/-- Physical differential identity in an arbitrary regular time and
ordinate. It involves no division by the damping or by velocity. -/
structure Kinetic (Y V : Family) (a b : ℝ → ℝ) (q : Plane) : Prop where
  position : ContDiffAt ℝ ω Y q
  velocity : ContDiffAt ℝ ω V q
  dynamics : ∀ᶠ w in 𝓝 q,
    DX (energy V) w = (b (Y w) - a (Y w) * V w) * DX Y w

variable {a b : ℝ → ℝ}

/-- The fixed-position variation extends explicitly to zero velocity. -/
def column (Y V : Family) (a b : ℝ → ℝ) : Family :=
  fun w => D (energy V) w - (b (Y w) - a (Y w) * V w) * D Y w

theorem Kinetic.germ (h : Kinetic Y V a b (u,t y))
    (hy : Y (u,t y) = y) (hd : DX Y (u,t y) ≠ 0) (ht : ContinuousAt t y)
    {s : ℝ} (hs : s^2=1) (hv : 0 < s * V (u,t y)) :
    Law (atRow Y V t) (fun y => -s * a y) b (u,y) ∧
    (D (atRow Y V t) =ᶠ[𝓝 (u,y)] fun w => column Y V a b (w.1,crossing Y t w)) := by
  let τ := crossing Y t
  have hτ : τ (u,y) = t y := crossing_eq hy
  obtain ⟨hc, he, _⟩ := crossing_smooth h.position hy hd ht
  let p := fun w : Plane => (w.1,τ w)
  have hp : ContDiffAt ℝ ω p (u,y) := contDiffAt_fst.prodMk hc
  have hp' : p (u,y) = (u,t y) := by unfold p; rw [hτ]
  have hu : ContDiffAt ℝ ω (energy V) (p (u,y)) := by
    rw [hp']; exact (h.velocity.pow 2).div_const 2
  have hpos : 0 < atRow Y V t (u,y) := by
    rw [atRow_eq hy, energy]
    have hn := right_ne_zero_of_mul hv.ne'
    positivity
  have hcont : ContinuousAt (fun w => s * V w) (u,t y) :=
    continuousAt_const.mul h.velocity.continuousAt
  have hh : ∀ᶠ w in 𝓝 (u,y),
      DX (atRow Y V t) w = (-s * a w.2) * speed (atRow Y V t) w + b w.2 ∧
      D (atRow Y V t) w = column Y V a b (p w) := by
    have hp'' : Tendsto p (𝓝 (u,y)) (𝓝 (u,t y)) := hp' ▸ hp.continuousAt
    filter_upwards [hp''.eventually h.dynamics, hp''.eventually (h.position.eventually (by simp)),
      hp.continuousAt.eventually (hu.eventually (by simp)), hc.eventually (by simp),
      he.eventually_nhds, hp''.eventually (hcont.eventually_const_lt hv)] with w hw hy' hu' ht' he' hv'
    obtain ⟨h₁,h₂⟩ := row_rates hy' hu' ht' he' hw
    have heq : Y (p w) = w.2 := he'.self_of_nhds
    have hs' : speed (atRow Y V t) w = s * V (p w) := by
      change Real.sqrt (2*(V (p w)^2/2)) = _
      rw [show 2*(V (p w)^2/2) = (s*V (p w))^2 by rw [mul_pow, hs]; ring, Real.sqrt_sq hv'.le]
    refine ⟨?_, h₂⟩
    change DX (atRow Y V t) w = b (Y (p w)) - a (Y (p w)) * V (p w) at h₁
    rw [h₁, hs', heq]
    linear_combination a w.2 * V (p w) * hs
  exact ⟨⟨hu.comp _ hp, hpos, hh.mono fun _ hw => hw.1⟩, hh.mono fun _ hw => hw.2⟩

theorem Kinetic.row (h : Kinetic Y V a b (u,t y))
    (hy : Y (u,t y) = y) (hd : DX Y (u,t y) ≠ 0) (ht : ContinuousAt t y)
    {s : ℝ} (hs : s^2=1) (hv : 0 < s * V (u,t y)) :
    Law (atRow Y V t) (fun y => -s * a y) b (u,y) ∧
    D (atRow Y V t) (u,y) = column Y V a b (u,t y) := by
  obtain ⟨hf,he⟩ := h.germ hy hd ht hs hv
  exact ⟨hf, by rw [he.eq_of_nhds, crossing_eq hy]⟩

/-- Identify the section germ with a given physical energy passage. -/
theorem atRow_event {τ M : ℝ → ℝ} (hY : ContDiffAt ℝ ω Y (u,t y)) (hy : Y (u,t y) = y)
    (hd : DX Y (u,t y) ≠ 0) (ht : ContinuousAt t y)
    (hτ : ContinuousAt τ u) (he : τ u = t y)
    (hh : ∀ᶠ v in 𝓝 u, Y (v,τ v) = y ∧ energy V (v,τ v) = M v) :
    (fun v => atRow Y V t (v,y)) =ᶠ[𝓝 u] M := by
  obtain ⟨_, _, huniq⟩ := crossing_smooth hY hy hd ht
  have hw : Tendsto (fun v => ((v,y),τ v)) (𝓝 u) (𝓝 ((u,y),t y)) := by
    rw [← he]
    exact (continuousAt_id.prodMk continuousAt_const).prodMk hτ
  filter_upwards [hw.eventually huniq, hh] with v hv hv'
  change energy V (v,crossing Y t (v,y)) = M v
  rw [hv hv'.1, hv'.2]

end
end FourCycles.Response
