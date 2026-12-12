module

public import FourCycles.AffineVariation
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Neutral variational tours from smooth local flow

Lemma 2.3. Differentiate the two-parameter evolution in the
section coordinate and in the coefficient of the affine perturbation.
Only a neighborhood of the periodic segment is required.
-/

namespace FourCycles.Retention

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

abbrev Arc := ℝ × (ℝ × ℝ) → Plane

/-- Radius and perturbation are the two labels of the arc. -/
structure SmoothTour (F : Field) (a : Affine) (K : Set Plane) (D : Family) (r : ℝ) where
  T : ℝ
  period_pos : 0 < T
  z : Arc
  sectionMap : ℝ → Plane
  time : Family
  base : time (r,0) = T
  dsec : DifferentiableAt ℝ sectionMap r
  dtime : DifferentiableAt ℝ time (r,0)
  ddisp : DifferentiableAt ℝ D (r,0)
  start : ∀ᶠ p in 𝓝 (r,0), z (0,p) = sectionMap p.1
  returns : ∀ᶠ p in 𝓝 (r,0), z (time p,p) = sectionMap (p.1 + D p)
  bounds : ∀ t ∈ Icc 0 T, z (t,r,0) ∈ K
  smooth : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 z (t,r,0)
  ode : ∀ t ∈ Icc 0 T, ∀ᶠ w in 𝓝 (t,r,0),
    HasDerivAt (fun s => z (s,w.2)) ((perturb F a w.2.2).eval (z w)) w.1
  active : ∃ t ∈ Icc 0 T, F.trace (z (t,r,0)) ≠ 0

namespace SmoothTour

variable {F : Field} {a : Affine} {K : Set Plane} {D : Family} {r : ℝ}
variable (h : SmoothTour F a K D r)

def run (t : ℝ) := h.z (t,r,0)
def column (v : Plane) (t : ℝ) := fderiv ℝ h.z (t,r,0) (0,v)
def weight (t : ℝ) := Real.exp (-(∫ s in 0..t, F.trace (h.run s)))
def normal := wedge (F.eval (h.run 0)) (deriv h.sectionMap r)

private def line (r : ℝ) (v : Plane) (t : ℝ) : Plane := (r,0) + t • v

private lemma lineD (v : Plane) : HasDerivAt (line r v) v 0 := by
  simpa only [id_eq,one_smul] using! ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (r,0)

@[simp] private lemma line_zero (v : Plane) : line r v 0 = (r,0) := by simp [line]

private lemma line_lim (v : Plane) : Tendsto (line r v) (𝓝 0) (𝓝 (r,0)) := by
  simpa using (lineD (r := r) v).continuousAt.tendsto

variable {t : ℝ}

theorem solution (ht : t ∈ Icc 0 h.T) : HasDerivAt h.run (F.eval (h.run t)) t := by
  simpa only [perturb_eval,zero_smul,add_zero] using! (h.ode t ht).self_of_nhds

private lemma mixed {w : ℝ × Plane} {ψ : ℝ → ℝ × Plane} {c : ℝ} {u v : ℝ × Plane}
    (hs : ContDiffAt ℝ 2 h.z w) (dψ : HasDerivAt ψ u c) (e : ψ c = w) :
    HasDerivAt (fun t => fderiv ℝ h.z (ψ t) v) (fderiv ℝ (fderiv ℝ h.z) w u v) c := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ h.z) w := hs.fderiv_right (by norm_num)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq c dψ e.symm
  simpa only [Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const c v)

private lemma time_partial (ht : t ∈ Icc 0 h.T) :
    ∀ᶠ w in 𝓝 (t,r,0), fderiv ℝ h.z w (1,0) = (perturb F a w.2.2).eval (h.z w) := by
  filter_upwards [(h.smooth t ht).eventually (by simp),h.ode t ht] with w hw he
  have hv := (hw.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt w.1
    ((hasDerivAt_id w.1).prodMk (hasDerivAt_const w.1 w.2))
  exact hv.unique he

private lemma line_arc (ht : t ∈ Icc 0 h.T) (v : Plane) :
    HasDerivAt (fun s => h.z (t,line r v s)) (h.column v t) 0 :=
  ((h.smooth t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 t).prodMk (lineD v)) (by simp)

theorem columnD (ht : t ∈ Icc 0 h.T) (v : Plane) :
    HasDerivAt (h.column v) (jac F (h.run t) (h.column v t) + v.2 • direction F a (h.run t)) t := by
  let S := fderiv ℝ (fderiv ℝ h.z) (t,r,0)
  have hc := h.smooth t ht
  have hs : IsSymmSndFDerivAt ℝ h.z (t,r,0) := hc.isSymmSndFDerivAt (by simp)
  have hm : HasDerivAt (h.column v) (S (1,0) (0,v)) t :=
    h.mixed hc ((hasDerivAt_id t).prodMk (hasDerivAt_const t (r,0))) rfl
  have hp := (hasDerivAt_const (0:ℝ) t).prodMk (lineD (r := r) v)
  have hn := h.mixed (v := (1,0)) hc hp (by simp)
  have hd := h.line_arc ht v
  have dy : DifferentiableAt ℝ (direction F a) (h.z (t,line r v 0)) := by
    unfold direction Affine.eval
    fun_prop
  have eq : ∀ᶠ s in 𝓝 (0:ℝ), fderiv ℝ h.z (t,line r v s) (1,0) =
      F.eval (h.z (t,line r v s)) + (s*v.2) • direction F a (h.z (t,line r v s)) := by
    have lim : Tendsto (fun s => (t,line r v s)) (𝓝 0) (𝓝 (t,r,0)) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [lim.eventually (h.time_partial ht)] with s he
    simpa [perturb_eval,line] using he
  have hy := dy.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (field_rate F hd).add (((hasDerivAt_id 0).mul_const v.2).smul hy)
  have he := hn.unique (hh.congr_of_eventuallyEq eq)
  simp only [Function.comp_apply,id_eq,zero_mul,one_mul,zero_smul,zero_add,line_zero] at he
  rw [show S (1,0) (0,v) = S (0,v) (1,0) from hs _ _] at hm
  exact he ▸ hm

private lemma mem_start : (0:ℝ) ∈ Icc 0 h.T := ⟨le_rfl,h.period_pos.le⟩
private lemma mem_end : h.T ∈ Icc 0 h.T := ⟨h.period_pos.le,le_rfl⟩

theorem closed (hz : D (r,0) = 0) : h.run h.T = h.run 0 := by
  have he := h.returns.self_of_nhds
  rw [h.base,hz,add_zero] at he
  exact he.trans h.start.self_of_nhds.symm

private lemma line_first (v : Plane) : HasDerivAt (fun t => (line r v t).1) v.1 0 :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := line r v 0)).comp_hasDerivAt 0 (lineD v)

theorem initial (v : Plane) :
    h.column v 0 = v.1 • deriv h.sectionMap r := by
  have hd := h.dsec.hasDerivAt.scomp_of_eq 0 (line_first (r := r) v) (by simp)
  exact (h.line_arc h.mem_start v).unique
    (hd.congr_of_eventuallyEq ((line_lim v).eventually h.start))

theorem terminal (hz : D (r,0) = 0) (v : Plane) :
    h.column v h.T = (v.1 + fderiv ℝ D (r,0) v) • deriv h.sectionMap r +
      (-(fderiv ℝ h.time (r,0) v)) • F.eval (h.run 0) := by
  have dp := lineD (r := r) v
  have dd := h.ddisp.hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have dt := h.dtime.hasFDerivAt.comp_hasDerivAt_of_eq 0 dp (by simp)
  have ds := h.dsec.hasDerivAt.scomp_of_eq 0 ((line_first (r := r) v).add dd) (by simp [hz])
  have dz := ((h.smooth h.T h.mem_end).differentiableAt (by norm_num)).hasFDerivAt
  have dr := dz.comp_hasDerivAt_of_eq 0 (dt.prodMk dp) (by simp [h.base])
  have he := dr.unique (ds.congr_of_eventuallyEq ((line_lim v).eventually h.returns))
  have h₁ : fderiv ℝ h.z (h.T,r,0) (1,0) = F.eval (h.run 0) := by
    have hf := (h.time_partial h.mem_end).self_of_nhds
    simpa only [perturb_eval,zero_smul,add_zero,show h.z (h.T,r,0) = h.run 0 from h.closed hz] using hf
  have ev (u : ℝ) : (u,v) = (0,v) + u • ((1,0) : ℝ × Plane) := by simp
  rw [ev,map_add,map_smul,h₁] at he
  rwa [neg_smul,←sub_eq_add_neg,eq_sub_iff_add_eq]

private lemma flux_cont (ht : t ∈ Icc 0 h.T) :
    ∀ᶠ s in 𝓝 t, ContinuousAt (fun u => F.trace (h.run u)) s := by
  have hf : Continuous F.trace := by unfold Field.trace Poly.dx Poly.dy; fun_prop
  have hv : ContinuousAt (fun u => (u,r,(0:ℝ))) t := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hv.eventually ((h.smooth t ht).eventually (by simp))] with s hs
  have hh : ContinuousAt (fun u => (u,r,(0:ℝ))) s := continuousAt_id.prodMk continuousAt_const
  exact hf.continuousAt.comp (hs.continuousAt.comp_of_eq hh rfl)

theorem weightD (ht : t ∈ Icc 0 h.T) :
    HasDerivAt h.weight (-F.trace (h.run t) * h.weight t) t := by
  have hc := h.flux_cont ht
  obtain ⟨l,u,ht',hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hc
  have hn := ContinuousAt.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (fun s hs => hu hs) t ht'
  have hb : ContinuousOn (fun u => F.trace (h.run u)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hs => (h.flux_cont ⟨hs.1,hs.2.trans ht.2⟩).self_of_nhds.continuousWithinAt
  have ha := (intervalIntegral.integral_hasDerivAt_right hb.intervalIntegrable hn hc.self_of_nhds).neg.exp
  rw [mul_comm]
  exact ha

lemma weight_zero : h.weight 0 = 1 := by simp [weight]

/-- The homogeneous column gives the multiplier identity even before
neutrality is imposed. -/
theorem multiplier (hz : D (r,0) = 0) (hn : h.normal ≠ 0) :
    h.weight h.T * (1 + deriv (slice D 0) r) = 1 := by
  let A := fun t => h.weight t * wedge (F.eval (h.run t)) (h.column (1,0) t)
  have hd (t : ℝ) (ht : t ∈ Icc 0 h.T) : HasDerivAt A 0 t := by
    have dc := h.columnD ht (1,0)
    rw [zero_smul] at dc
    have hh := (h.weightD ht).mul (variation_rate F (h.solution ht) dc)
    convert! hh using 1
    simp [wedge]
    ring
  have he : A h.T = A 0 := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h.T)
      (fun t ht => hd t (by rwa [uIcc_of_le h.period_pos.le] at ht)) intervalIntegrable_const
    simpa only [intervalIntegral.integral_zero,sub_eq_zero] using hi.symm
  have dr : deriv (slice D 0) r = fderiv ℝ D (r,0) (1,0) :=
    (h.ddisp.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r 0))).deriv
  have ek : A h.T = (h.weight h.T * (1 + deriv (slice D 0) r)) * h.normal := by
    simp [A,h.closed hz,h.terminal hz,dr,normal,wedge]
    ring
  have ek₀ : A 0 = h.normal := by simp [A,h.weight_zero,h.initial,normal]
  rw [ek,ek₀] at he
  exact mul_right_cancel₀ hn (by simpa using he)

/-- The inhomogeneous column satisfies the variational equation and
both moving-time boundary conditions of the affine-variation argument. -/
def tour (hz : D (r,0) = 0) (hd : deriv (slice D 0) r = 0) (hn : h.normal ≠ 0) :
    Tour F a K (rate D r) where
  T := h.T
  period_pos := h.period_pos
  z := h.run
  ξ := h.column (0,1)
  w := h.weight
  sec := deriv h.sectionMap r
  dt := -fderiv ℝ h.time (r,0) (0,1)
  closed := h.closed hz
  bounds := h.bounds
  solution := fun _ ht => h.solution ht
  column := fun _ ht => by simpa using h.columnD ht (0,1)
  integrating := fun _ ht => h.weightD ht
  positive := fun _ _ => Real.exp_pos _
  start := h.weight_zero
  neutral := by simpa [hd] using h.multiplier hz hn
  initial := by simpa using h.initial (0,1)
  terminal := by simpa only [rate,zero_add] using h.terminal hz (0,1)
  active := h.active

end SmoothTour

/-- Retention input with the linear variation and endpoint formulas
replaced by smoothness and the nonlinear equation of motion. -/
def SmoothData (F : Field) (mark : Plane) (K : Set Plane) (n : ℕ) : Prop :=
  ∃ (M : Fin n → Mark) (k : ℝ), k ≠ 0 ∧
    ∀ a : Affine, ∃ (D : Fin n → Family) (eq : ℝ → Plane),
      eq 0 = mark ∧ ContinuousAt eq 0 ∧
      (∀ i, AnalyticAt ℝ (D i) ((M i).x,0) ∧ slice (D i) 0 =ᶠ[𝓝 (M i).x] (M i).f ∧
        (deriv (M i).f (M i).x = 0 →
          ∃ h : SmoothTour F a K (D i) (M i).x, 0 < k * h.normal)) ∧
      ∀ᶠ e in 𝓝[>] (0 : ℝ),
        Nonempty ({p : Fin n × ℝ // Simple (M p.1) (D p.1) e p.2} ↪
          (perturb F a e).hyperbolicNest (eq e))

theorem SmoothData.data {F : Field} {mark : Plane} {K : Set Plane} {n : ℕ}
    (hs : SmoothData F mark K n) : Data F mark K n := by
  obtain ⟨M,k,hk,ha⟩ := hs
  refine ⟨M,k,hk,?_⟩
  intro a
  obtain ⟨D,eq,h₀,hc,hd,he⟩ := ha a
  refine ⟨D,eq,h₀,hc,?_,he⟩
  intro i
  obtain ⟨han,hb,hn⟩ := hd i
  refine ⟨han,hb,?_⟩
  intro hi
  obtain ⟨v,hv⟩ := hn hi
  refine ⟨v.tour (hb.self_of_nhds.trans (M i).root) (hb.deriv_eq.trans hi)
    (right_ne_zero_of_mul hv.ne'),hv⟩

end
end FourCycles.Retention
