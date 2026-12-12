module

public import FourCycles.StableMoment
public import FourCycles.StableEntry

@[expose] public section

/-! # Persistence of the descending section along nearby matched returns -/

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace FourCycles.One.Stable
open Flow

private theorem event {f : Data × ℝ → ℝ} {p : Data} {s : ℝ}
    (hf : AnalyticAt ℝ f (p, s)) (hd : deriv (fun t => f (p, t)) s ≠ 0) :
    ∃ τ : Data → ℝ, τ p = s ∧ AnalyticAt ℝ τ p ∧
      (∀ᶠ q in 𝓝 p, f (q, τ q) = f (p, s)) ∧
      (∀ᶠ a in 𝓝 (p, s), f a = f (p, s) ↔ τ a.1 = a.2) := by
  have hc := hf.contDiffAt (n := ω)
  have hh : HasDerivAt (fun t => f (p, t)) (fderiv ℝ f (p, s) (0, 1)) s :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (p, s) ∘L .inr ℝ Data ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩


private theorem crossing {F : Field} (L : Loop F) {a b : Plane}
    (ha : a ∈ range L.z) (hb : b ∈ range L.z) (hd : (F.eval b).2 ≠ 0) :
    ∃ B : Data → Plane, B (coefficients F,a) = b ∧ ContinuousAt B (coefficients F,a) ∧
      ∀ᶠ q in 𝓝 (coefficients F,a), (B q).2 = b.2 ∧
        ∀ M : Loop (field q.1), q.2 ∈ range M.z → B q ∈ range M.z := by
  obtain ⟨s,hs⟩ := ha
  rw [←L.per.image_Icc L.pos (s+1)] at hb
  obtain ⟨t,ht,he⟩ := hb
  let T := t-s
  have hT : 0 < T := by unfold T;linarith [ht.1]
  let z := fun t => L.z (t+s)
  have hz : (field (coefficients F)).Solution z := by
    rw [field_coefficients]
    exact L.ode.shift s
  have h₀ : z 0 = a := by simpa [z] using hs
  have h₁ : z T = b := by simpa [z,T] using he
  obtain ⟨ψ,U,hU,δ,hδ,heq,hψ⟩ := analytic_along (coefficients F) hT.le (fun t _ => hz t)
  rw [h₀] at hU heq
  let q := (coefficients F,a)
  have hm : ψ (q,T) = b := (heq T ⟨hT.le,le_rfl⟩).trans h₁
  have hv := (hψ q (mem_of_mem_nhds hU)).2 T (show T ∈ Ioo (-δ) (T+δ) from ⟨by linarith,by linarith⟩)
  let y := Prod.snd ∘ ψ
  have dy : deriv (fun t => y (q,t)) T ≠ 0 := by
    have hh := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ψ (q,T))).comp_hasDerivAt T hv.2).deriv
    change deriv (fun t => y (q,t)) T = ((field (coefficients F)).eval (ψ (q,T))).2 at hh
    rw [hh,field_coefficients,hm]
    exact hd
  obtain ⟨τ,hτ,hc,hh,_⟩ := event (f := y) (analyticAt_snd.comp hv.1) dy
  let B := fun u => ψ (u,τ u)
  have hB : B q = b := by unfold B;rw [hτ,hm]
  have hb : ContinuousAt B q := hv.1.continuousAt.comp_of_eq
    (continuousAt_id.prodMk hc.continuousAt) (by simp [hτ])
  have hnear : τ q ∈ Ioo 0 (T+δ) := by rw [hτ];exact ⟨hT,lt_add_of_pos_right T hδ⟩
  refine ⟨B,hB,hb,?_⟩
  filter_upwards [hh,hU,hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hnear)] with u hh hu ht
  have ha := hψ u hu
  have sol : (field u.1).ArcODE (fun s => ψ (u,s)) 0 (τ u) := fun s hs =>
    (ha.2 s ⟨by linarith [hs.1],hs.2.trans_lt ht.2⟩).2
  refine ⟨hh.trans (congrArg Prod.snd hm),?_⟩
  intro M h
  exact (M.arc_iff sol (right_mem_Icc.mpr ht.1.le)).mpr (ha.1.symm ▸ h)

theorem Path.speeds_near {g : Drive} {p : Params} (w : Path p g)
    {a : ℝ → Plane} {t r u v : ℝ} (ha : ContinuousAt a t) (z : Cross (g.shift p t) (a t) r)
    (hu : 0 < u) (hz : z.speed (w.range t) ∈ Ioo u v) :
    ∀ᶠ b in 𝓝 (t,r), ∀ c : Cross (g.shift p b.1) (a b.1) b.2, c.speed (w.range b.1) ∈ Ioo u v := by
  let q : Plane → Data := fun b => (coefficients (g.shift p b.1).field,launch (a b.1) b.2)
  have hq : ContinuousAt q (t,r) :=
    ((g.coefficients p).continuous.continuousAt.comp continuousAt_fst).prodMk
      ((ha.comp (x := (t,r)) continuousAt_fst).add (continuousAt_snd.prodMk continuousAt_const))
  obtain ⟨B,hB,hc,he⟩ := crossing z.L z.launch_mem (z.speed_mem (w.range t))
    (entry_down (w.range t) (z.speed_pos (w.range t))).ne
  change B (q (t,r)) = entry p _ at hB
  change ContinuousAt B (q (t,r)) at hc
  let X := fun b => (B (q b)).1
  have hx : ContinuousAt X (t,r) := (hc.comp hq).fst
  have h₀ : X (t,r) ∈ Ioo (entry p v).1 (entry p u).1 := by
    unfold X;rw [hB]
    exact ⟨entry_anti w.H hz.2,entry_anti w.H hz.1⟩
  filter_upwards [hq.eventually he,hx.eventually_mem (isOpen_Ioo.mem_nhds h₀)] with b hb hx
  intro c
  have hy : (B (q b)).2 = p.A := hb.1
  have hm := hb.2
  change ∀ M : Loop (field (coefficients (g.shift p b.1).field)), _ → _ at hm
  rw [field_coefficients] at hm
  have hd : ((g.shift p b.1).field.eval (B (q b))).2 < 0 := by
    have hd := entry_down w.H hu
    rw [Params.field_eval] at hd ⊢
    change X b * (B (q b)).2 + p.A/(1+2*p.q) < 0
    rw [hy]
    exact lt_trans (add_lt_add_left (mul_lt_mul_of_pos_right hx.2 w.H.1) _) hd
  have heq := same_entry c.L (w.range b.1) (hm c.L c.launch_mem) hy hd
    (c.speed_pos (w.range b.1)) (c.speed_mem (w.range b.1))
  change B (q b) = entry p _ at heq
  unfold X at hx
  rw [heq] at hx
  exact ⟨(entry_anti w.H).lt_iff_gt.mp hx.2,(entry_anti w.H).lt_iff_gt.mp hx.1⟩

end FourCycles.One.Stable
end
