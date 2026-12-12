module

public import FourCycles.Shrinking
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! # A uniform bound on distinct nearby zeros from analytic order -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology ContDiff
noncomputable section

theorem power_unique {f g : ℝ → ℝ} {m n : ℕ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (hf' : f 0 ≠ 0) (hg' : g 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), x^m * f x = x^n * g x) : m = n := by
  wlog h : m ≤ n generalizing m n f g
  · exact (this hg hf hg' hf' (he.mono (fun _ h => h.symm)) (le_of_not_ge h)).symm
  by_contra! hn
  have hu : 0 < n-m := by omega
  have he' : f =ᶠ[𝓝[>] 0] fun x => x^(n-m)*g x := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hx'
    apply mul_left_cancel₀ (pow_ne_zero m (ne_of_gt (show 0 < x from hx')))
    rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le h]
  have hl := tendsto_nhds_unique (hf.mono_left nhdsWithin_le_nhds)
    (((continuousAt_id.pow _).mul hg).mono_left nhdsWithin_le_nhds |>.congr' he'.symm)
  exact hf' (by simpa [hu.ne'] using hl)

theorem order_by_power {f g : ℝ → ℝ} {n : ℕ} (hf : AnalyticAt ℝ f 0)
    (hg : ContinuousAt g 0) (hn : g 0 ≠ 0)
    (he : ∀ᶠ x in 𝓝 (0:ℝ), f x = x^n * g x) : analyticOrderAt f 0 = n := by
  have h : analyticOrderAt f 0 ≠ ⊤ := by
    intro hh
    have hh' : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
      filter_upwards [(analyticOrderAt_eq_top.mp hh).filter_mono nhdsWithin_le_nhds,
        he.filter_mono nhdsWithin_le_nhds,(hg.eventually_ne hn).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t h₁ h₂ h₃ h₄
      exact mul_ne_zero (pow_ne_zero n (ne_of_gt h₄)) h₃ (h₂.symm.trans h₁)
    exact hh'.exists.choose_spec
  obtain ⟨k,hk,hk',he'⟩ := hf.analyticOrderAt_ne_top.mp h
  rw [← Nat.cast_analyticOrderNatAt h]
  congr 1
  apply power_unique hk.continuousAt hg hk' hn
  filter_upwards [he,he'] with x hx hx'
  simpa using hx'.symm.trans hx

theorem ith_nonzero {f : ℝ → ℝ} {n : ℕ} (hf : AnalyticAt ℝ f 0)
    (he : analyticOrderAt f 0 = n) : iteratedDeriv n f 0 ≠ 0 := by
  intro hn
  have h : (↑(n+1) : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp he.ge i hh
    · exact hn
  rw [he] at h
  have hh : n+1 ≤ n := by exact_mod_cast h
  omega

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def radialJet (f : X × ℝ → ℝ) (n : ℕ) (w : X × ℝ) :=
  iteratedDeriv n (fun t => f (w.1,t)) w.2

theorem radialJet_analytic {f : X × ℝ → ℝ} (n : ℕ) {w : X × ℝ} (hf : AnalyticAt ℝ f w) :
    AnalyticAt ℝ (radialJet f n) w := by
  induction n with
  | zero => simpa [radialJet] using! hf
  | succ n ih =>
    let g := radialJet f n
    have h : AnalyticAt ℝ (fun u => fderiv ℝ g u (0,1)) w :=
      ((ih.fderiv.contDiffAt.clm_apply contDiffAt_const) :
        ContDiffAt ℝ ω (fun u => fderiv ℝ g u (0,1)) w).analyticAt
    apply h.congr
    filter_upwards [ih.eventually_analyticAt] with v hv
    have hd := (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq v.2
      ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)) rfl).deriv
    simp only [radialJet,iteratedDeriv_succ]
    exact hd.symm

theorem rolle_zero {l u : ℝ} (n : ℕ) (f : ℝ → ℝ) (h : AnalyticOnNhd ℝ f (Ioo l u))
    (x : Fin (n+1) → ℝ) (hm : StrictMono x) (hmem : ∀ i, x i ∈ Ioo l u)
    (he : ∀ i, f (x i) = 0) : ∃ r ∈ Ioo l u, iteratedDeriv n f r = 0 := by
  induction n generalizing f with
  | zero => exact ⟨x 0,hmem 0,by simpa using he 0⟩
  | succ n ih =>
    have hr (i : Fin (n+1)) :
        ∃ t ∈ Ioo (x i.castSucc) (x i.succ), deriv f t = 0 :=
      exists_deriv_eq_zero (hm (by exact_mod_cast Nat.lt_succ_self i.val))
        (h.continuousOn.mono fun _ hx =>
          ⟨(hmem _).1.trans_le hx.1,hx.2.trans_lt (hmem _).2⟩) ((he _).trans (he _).symm)
    choose y hy hy' using hr
    have hm' : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans ((hm.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hy j).1)
    obtain ⟨t,ht,ht'⟩ := ih (deriv f) (fun r hr => (h r hr).deriv) y hm'
      (fun i => ⟨(hmem _).1.trans (hy i).1,(hy i).2.trans (hmem _).2⟩) hy'
    exact ⟨t,ht,by simpa [iteratedDeriv_succ'] using ht'⟩

theorem uniform_count {f : X × ℝ → ℝ} {x : X} (hf : AnalyticAt ℝ f (x,0))
    {n : ℕ} (hn : analyticOrderAt (fun r => f (x,r)) 0 = n) :
    ∃ ε > (0:ℝ), ∀ᶠ y in 𝓝 x, ∀ s : Finset ℝ,
      (∀ r ∈ s, |r| < ε ∧ f (y,r) = 0) → s.card ≤ n := by
  have ha {y : X} {r : ℝ} (h : AnalyticAt ℝ f (y,r)) :
      AnalyticAt ℝ (fun t => f (y,t)) r :=
    h.comp (analyticAt_const.prod analyticAt_id)
  have hz : radialJet f n (x,0) ≠ 0 := ith_nonzero (ha hf) hn
  obtain ⟨ε,hε,he⟩ := prod_radius
    (hf.eventually_analyticAt.and ((radialJet_analytic n hf).continuousAt.eventually_ne hz))
  refine ⟨ε,hε,?_⟩
  filter_upwards [he] with y hy s hs
  by_contra! hh
  have hm : n+1 ≤ s.card := hh
  let e := s.orderEmbOfCardLe hm
  have he' (i : Fin (n+1)) := hs _ (s.orderEmbOfCardLe_mem hm i)
  obtain ⟨z,hz,hbad⟩ := rolle_zero (l := -ε) (u := ε) n (fun r => f (y,r))
    (fun r hr => ha (hy r (abs_lt.mpr hr)).1) e e.strictMono
    (fun i => abs_lt.mp (he' i).1) (fun i => (he' i).2)
  exact (hy z (abs_lt.mpr hz)).2 hbad


end
end FourCycles.Confinement
