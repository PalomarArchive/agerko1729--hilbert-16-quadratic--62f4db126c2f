module

public import FourCycles.FlightCoefficients
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Uniform Taylor division with parameters

A time derivative integrated along a radius gives smooth division
by a time coordinate. Near a regular turn the finite jet on each
parameter slice thus yields a jointly differentiable remainder.
-/

namespace FourCycles.Quarter

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace Joint

section Integral

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {x : E}

def average (f : E × ℝ → F) (x : E) := ∫ s in (0:ℝ)..1, f (x,s)
def rate (f : E × ℝ → F) (u : E × ℝ) := fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ E ℝ

private theorem near {n : ℕ} (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n f (x,s)) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ n f (y,s) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  exact fun s hs => (h s hs).eventually (by simp)

private theorem rateD {n : ℕ} {u : E × ℝ} (h : ContDiffAt ℝ (n+1) f u) :
    ContDiffAt ℝ n (rate f) u :=
  (h.fderiv_right le_rfl).clm_comp contDiffAt_const

private theorem integral_rate (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (x,s)) :
    HasFDerivAt (average f) (average (rate f) x) x := by
  have he : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (y,s) := near (n := 1) h
  have hc (y : E) (hy : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (y,s)) :
      ContinuousOn (fun s => f (y,s)) (Icc (0:ℝ) 1) :=
    fun t ht => ((hy t ht).continuousAt.comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have hr (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ContinuousAt (rate f) (x,s) :=
    ((h s hs).continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const
  have hd : ContinuousOn (fun s => rate f (x,s)) (Icc (0:ℝ) 1) :=
    fun s hs => ((hr _ hs).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hd.norm
  have hh : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0:ℝ) 1, ‖rate f (y,s)‖ < K+1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    exact (hr _ hs).norm.eventually_lt_const ((hK ⟨s,hs,rfl⟩).trans_lt (lt_add_one K))
  have hx := he.and hh
  have hs : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y s => f (y,s))
    (F' := fun y s => rate f (y,s)) (bound := fun _ => K+1) hx
  · filter_upwards [he] with y hy
    exact ((hc y hy).mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact (hc x h).intervalIntegrable_of_Icc zero_le_one
  · exact (hd.mono hs).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s ht
    exact fun _ hy => (hy.2 s (hs ht)).le
  · exact intervalIntegrable_const
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s ht y hy
    have h := ((hy.1 s (hs ht)).differentiableAt (by norm_num)).hasFDerivAt
    exact h.comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const s y))

theorem smooth (h : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ f (x,s)) :
    ContDiffAt ℝ ∞ (average f) x := by
  apply contDiffAt_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    have he := near (n := 1) (fun s hs => contDiffAt_infty.mp (h s hs) 1)
    exact contDiffAt_zero.mpr ⟨_,he,fun _ hy => (integral_rate hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    have he := near (n := 1) (fun s hs => contDiffAt_infty.mp (h s hs) 1)
    refine ⟨average (rate f),⟨_,he,fun _ hy => integral_rate hy⟩,ih ?_⟩
    intro s hs
    apply contDiffAt_infty.mpr
    intro j
    exact rateD (by simpa using contDiffAt_infty.mp (h s hs) (j+1))

end Integral

section Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × E → ℝ} {x : E}

def diff (f : ℝ × E → ℝ) (v : ℝ × E) := fderiv ℝ f v (1,0)

def scaled (u : (ℝ × E) × ℝ) := (u.2*u.1.1,u.1.2)
def divide (f : ℝ × E → ℝ) := average (diff f ∘ scaled)

theorem smooth_diff {v : ℝ × E} (h : ContDiffAt ℝ ∞ f v) : ContDiffAt ℝ ∞ (diff f) v :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem smooth_divide (h : ContDiffAt ℝ ∞ f (0,x)) : ContDiffAt ℝ ∞ (divide f) (0,x) := by
  have hs : ContDiff ℝ ∞ (scaled (E := E)) := (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd
  apply smooth
  intro s _
  have hh : ContDiffAt ℝ ∞ (diff f) (scaled ((0,x),s)) := by simpa [scaled] using smooth_diff h
  exact hh.comp _ hs.contDiffAt

theorem division (h : ContDiffAt ℝ ∞ f (0,x)) :
    ∀ᶠ u in 𝓝 ((0:ℝ),x), f u = f (0,u.2) + u.1*divide f u := by
  have hs : Continuous (scaled (E := E)) := (continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd
  have hn : ∀ᶠ u in 𝓝 ((0:ℝ),x), ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (scaled (u,s)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s _
    have ht : ContDiffAt ℝ 1 f (scaled ((0,x),s)) := by
      simpa [scaled] using contDiffAt_infty.mp h 1
    exact (hs.tendsto _).eventually (ht.eventually (by simp))
  filter_upwards [hn] with u hu
  let F := fun s => f (scaled (u,s))
  let G := fun s => diff f (scaled (u,s))
  have hd (s : ℝ) (hs : s ∈ uIcc 0 1) : HasDerivAt F (u.1 * G s) s := by
    rw [uIcc_of_le zero_le_one] at hs
    have hh := (hu _ hs).differentiableAt (by norm_num)
    have hk : HasDerivAt (fun s => scaled (u,s)) (u.1 • ((1,0) : ℝ × E)) s := by
      simpa [scaled] using ((hasDerivAt_id' s).mul_const u.1).prodMk (hasDerivAt_const s u.2)
    exact (hh.hasFDerivAt.comp_hasDerivAt s hk).congr_deriv (map_smul _ _ _)
  have hc : ContinuousOn G (Icc 0 1) := by
    have hv : Continuous (fun s => scaled (u,s)) := hs.comp (continuous_const.prodMk continuous_id)
    intro t ht
    have he : ContinuousAt (diff f) (scaled (u,t)) :=
      ((hu _ ht).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact (he.comp_of_eq hv.continuousAt rfl).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((hc.intervalIntegrable_of_Icc zero_le_one).const_mul u.1)
  rw [intervalIntegral.integral_const_mul] at hi
  simp only [F,scaled,one_mul,zero_mul] at hi
  change u.1 * divide f u = f u - f (0,u.2) at hi
  linarith only [hi]

/-- Uniform divisibility by a power of time follows from
divisibility of all nearby slices. -/
theorem uniform (n : ℕ) (h : ContDiffAt ℝ ∞ f (0,x))
    (hf : ∀ᶠ y in 𝓝 x, ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧
      ∀ᶠ t in 𝓝[>] 0, f (t,y) = t^n * W t) :
    ∃ R : ℝ × E → ℝ, ContDiffAt ℝ ∞ R (0,x) ∧ ∀ᶠ u in 𝓝 ((0:ℝ),x), f u = u.1^n * R u := by
  induction n generalizing f with
  | zero => exact ⟨f,h,Eventually.of_forall fun _ => by simp⟩
  | succ n ih =>
    have hv := division h
    have hc := (contDiffAt_infty.mp h 1).eventually (by simp)
    have hnear : Tendsto (fun y : E => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
      continuousAt_const.prodMk continuousAt_id
    have hz : ∀ᶠ y in 𝓝 x, f (0,y) = 0 := by
      filter_upwards [hf,hnear.eventually hc] with y hy hh
      obtain ⟨W,hW,hw⟩ := hy
      have hl : ContinuousAt (fun t => f (t,y)) 0 :=
        hh.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
      have hr : ContinuousAt (fun t => t^(n+1)*W t) 0 := (continuousAt_id.pow _).mul hW
      simpa using tendsto_nhds_unique ((hl.tendsto.mono_left nhdsWithin_le_nhds).congr' hw)
        (hr.tendsto.mono_left nhdsWithin_le_nhds)
    have hj : ∀ᶠ u in 𝓝 ((0:ℝ),x), f u = u.1 * divide f u := by
      filter_upwards [hv,(continuous_snd.tendsto _).eventually hz] with u hu hz
      rwa [hz,zero_add] at hu
    have hs : ∀ᶠ y in 𝓝 x, ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧
        ∀ᶠ t in 𝓝[>] 0, divide f (t,y) = t^n*W t := by
      filter_upwards [hf,hnear.eventually hj.eventually_nhds] with y hy hh
      obtain ⟨W,hW,hw⟩ := hy
      refine ⟨W,hW,?_⟩
      have hi : Tendsto (fun t : ℝ => (t,y)) (𝓝[>] 0) (𝓝 (0,y)) :=
        (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [hw,hi.eventually hh,self_mem_nhdsWithin] with t hw he ht
      rw [he,pow_succ',mul_assoc] at hw
      exact mul_left_cancel₀ (show 0 < t from ht).ne' hw
    obtain ⟨R,hR,hr⟩ := ih (smooth_divide h) hs
    refine ⟨R,hR,?_⟩
    filter_upwards [hj,hr] with u hu he
    rw [hu,he,pow_succ',mul_assoc]

end Division
end Joint

namespace Jet

open Taylor

theorem expand {j : Jet} {f : Data → ℝ} {k : Plane} (hd : ContDiffAt ℝ ∞ f (0,k))
    (hs : ∀ᶠ u in 𝓝 k, ∃ (a : Motion) (s : Series) (l : ℝ), a.data = u ∧
      a.terms j s l ∧ s.f =ᶠ[𝓝[>] 0] fun t => f (t,u)) : Nonempty (j.Expansion f k) := by
  let g := fun u => f u - j.value u 0
  have hg : ContDiffAt ℝ ∞ g (0,k) := hd.sub (by unfold value shape; fun_prop)
  have h : ∀ᶠ y in 𝓝 k, ∃ W : ℝ → ℝ, ContinuousAt W 0 ∧
      ∀ᶠ t in 𝓝[>] 0, g (t,y) = t^(j.n+6)*W t := by
    filter_upwards [hs] with y hy
    obtain ⟨a,s,l,ha,ht,he⟩ := hy
    obtain ⟨W,hW,_,hw⟩ := a.remainder ht
    refine ⟨W,hW.continuousAt,?_⟩
    filter_upwards [he,hw.filter_mono nhdsWithin_le_nhds] with t he hw
    rw [ha] at hw
    dsimp only [g]
    rw [←he,hw,value,value,pow_add]
    ring
  obtain ⟨R,hR,hr⟩ := Joint.uniform (j.n+6) hg h
  refine ⟨⟨R,contDiffAt_infty.mp hR 1,?_⟩⟩
  filter_upwards [hr] with u hu _
  simp only [g,value,pow_add] at hu ⊢
  linear_combination hu

end Jet

namespace Models

variable {m : Models} {k : Plane}

/-- Local hypotheses for the extended model. Slope and curvature may
range beyond the physical domain on the extended slices. -/
structure Extended (m : Models) (k : Plane) : Prop where
  domain : ∀ᶠ u in 𝓝 (0,k), 0 < u.1 → u ∈ strict → u ∈ m.domain
  z : ContDiffAt ℝ ∞ m.z (0,k)
  T : ContDiffAt ℝ ∞ m.T (0,k)
  G : ContDiffAt ℝ ∞ m.G (0,k)
  reference : ∀ᶠ u in 𝓝 k, Nonempty (m.Reference u)

theorem Extended.germs (h : m.Extended k) : Nonempty (m.Germs k) := by
  have hz : Nonempty (Jet.z.Expansion m.z k) := by
    apply Jet.expand h.z
    filter_upwards [h.reference] with u hu
    obtain ⟨r⟩ := hu
    exact ⟨r.a,r.a.z,_,r.shape,r.a.z_terms,r.actual.mono fun _ h => h.1⟩
  have hT : Nonempty (Jet.T.Expansion m.T k) := by
    apply Jet.expand h.T
    filter_upwards [h.reference] with u hu
    obtain ⟨r⟩ := hu
    exact ⟨r.a,r.a.T,_,r.shape,r.a.T_terms,r.actual.mono fun _ h => h.2.1⟩
  have hG : Nonempty (Jet.G.Expansion m.G k) := by
    apply Jet.expand h.G
    filter_upwards [h.reference] with u hu
    obtain ⟨r⟩ := hu
    exact ⟨r.a,r.a.G,_,r.shape,r.a.G_terms,r.actual.mono fun _ h => h.2.2⟩
  exact ⟨⟨h.domain,hz.some,hT.some,hG.some⟩⟩

open Taylor.Physical

theorem Extended.short {M τ : ℝ → ℝ} {E σ : ℝ}
    (v : Response.Traversal M τ E) (c : v.Continuation)
    (h : m.Extended (v.slope v.h,row v 2 v.h))
    (hb : 0 < row v 2 v.h) (hl : v.slope v.h ≤ 1/4)
    (he : v.slope v.h = 1/4 → 0 < row v 3 v.h)
    (hs : σ * row v 3 v.h < 0) : Nonempty (m.Short v σ) := by
  obtain ⟨s⟩ := h.reference.self_of_nhds
  obtain ⟨q⟩ := h.germs
  obtain ⟨w⟩ := tested q s v c rfl
  exact w.short hb hl he (by linarith)

end Models

end
end FourCycles.Quarter
