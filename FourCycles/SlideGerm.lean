module

public import FourCycles.EnergyJets
public import FourCycles.StripPersistence

@[expose] public section

/-!
# Analytic germs along a closed parameter interval

The formula defining a clock or another measured quantity need only
agree with a smooth extension on the allowed side of an endpoint.
The open neighborhood in the second coordinate is retained.
-/
namespace FourCycles.Slide
open Set Filter
open scoped Topology ContDiff
noncomputable section

def vertical (f : Plane → ℝ) (q : Plane) := deriv (fun x => f (q.1,x)) q.2

theorem vertical_smooth {f : Plane → ℝ} {q : Plane} (h : AnalyticAt ℝ f q) :
    AnalyticAt ℝ (vertical f) q := by
  apply (Response.smooth_DX h.contDiffAt).analyticAt.congr
  filter_upwards [h.eventually_analyticAt] with y hy
  exact (Response.derivative_DX hy.contDiffAt).deriv.symm

def germ (I : Set ℝ) (f : Plane → ℝ) (p : Plane) : Prop :=
  ∃ g : Plane → ℝ, AnalyticAt ℝ g p ∧ ∀ᶠ q in 𝓝 p, q.1 ∈ I → f q=g q

variable {I : Set ℝ} {f g : Plane → ℝ} {p : Plane}

theorem germ_of_analytic (h : AnalyticAt ℝ f p) : germ I f p :=
  ⟨f,h,Eventually.of_forall (fun _ _ => rfl)⟩

theorem local_slice (h : ∀ᶠ q in 𝓝 p, q.1 ∈ I → f q=g q) (hp : p.1 ∈ I) :
    (fun t => f (p.1,t)) =ᶠ[𝓝 p.2] fun t => g (p.1,t) := by
  have ht : Tendsto (fun t : ℝ => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (ht.eventually h).mono fun _ hu => hu hp

namespace germ

theorem slice (h : germ I f p) (hp : p.1 ∈ I) : AnalyticAt ℝ (fun t => f (p.1,t)) p.2 := by
  obtain ⟨g,hg,he⟩ := h
  have hq : ContDiffAt ℝ ω (fun t : ℝ => (p.1,t)) p.2 := contDiffAt_const.prodMk contDiffAt_id
  exact (hg.contDiffAt.comp p.2 hq).analyticAt.congr (local_slice he hp).symm

theorem vertical (h : germ I f p) : germ I (Slide.vertical f) p := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨_,vertical_smooth hg,?_⟩
  filter_upwards [he.eventually_nhds] with q hq hx
  exact (local_slice hq hx).deriv_eq

theorem sub (h : germ I f p) (k : germ I g p) : germ I (fun x => f x-g x) p := by
  obtain ⟨u,hu,fu⟩ := h
  obtain ⟨v,hv,fv⟩ := k
  refine ⟨fun x => u x-v x,hu.sub hv,?_⟩
  filter_upwards [fu,fv] with x h₁ h₂ hx
  rw [h₁ hx,h₂ hx]

theorem comp (h : germ I f (p.1,g p)) (k : germ I g p) (hp : p.1 ∈ I) :
    germ I (fun x => f (x.1,g x)) p := by
  obtain ⟨u,hu,fu⟩ := h
  obtain ⟨v,hv,fv⟩ := k
  let j := fun x : Plane => (x.1,v x)
  have hs : ContDiffAt ℝ ω j p := contDiffAt_fst.prodMk hv.contDiffAt
  have he : j p=(p.1,g p) := by unfold j; rw [fv.self_of_nhds hp]
  rw [←he] at hu fu
  refine ⟨u ∘ j,(hu.contDiffAt.comp p hs).analyticAt,?_⟩
  filter_upwards [hs.continuousAt.eventually fu,fv] with x hf hg hx
  rw [hg hx]
  exact hf hx

end germ

def clamp (a b x : ℝ) := max a (min b x)
theorem clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩
theorem clamp_eq {a b x : ℝ} (h : x ∈ Icc a b) : clamp a b x=x := by
  rw [clamp,min_eq_right h.2,max_eq_right h.1]

def row (f : Plane → ℝ) (a b s v : ℝ) := f (clamp a b s,v)

theorem germ.cont {a b s x : ℝ} (h : germ (Icc a b) f (s,x)) (hs : s ∈ Icc a b) :
    ContinuousAt (Function.uncurry (row f a b)) (s,x) := by
  obtain ⟨g,hg,he⟩ := h
  let j := fun q : Plane => (clamp a b q.1,q.2)
  have hc : Continuous j := (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hh : j (s,x)=(s,x) := by simp only [j,clamp_eq hs]
  rw [←hh] at hg he
  apply (hg.continuousAt.comp hc.continuousAt).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually he] with t ht
  exact ht (clamp_mem (hs.1.trans hs.2) t.1)

theorem regular_of_germ {a b l r : ℝ}
    (hc : ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, germ (Icc a b) f (s,x))
    (hv : ∀ s ∈ Icc a b, ∀ x ∈ Icc l r, f (s,x)=0 → vertical f (s,x)=0 →
      0 < vertical (vertical f) (s,x)) :
    Strip.Regular (row f a b) a b l r := by
  refine ⟨fun s hs x hx => (hc s hs x hx).cont hs,
    fun s hs x hx _ => (hc s hs x hx).vertical.cont hs,?_⟩
  intro s hs x hx he hd
  refine ⟨(hc s hs x hx).vertical.vertical.cont hs,?_⟩
  change 0 < vertical (vertical f) (clamp a b s,x)
  change vertical f (clamp a b s,x)=0 at hd
  change f (clamp a b s,x)=0 at he
  rw [clamp_eq hs] at he hd ⊢
  exact hv s hs x hx he hd

end
end FourCycles.Slide
