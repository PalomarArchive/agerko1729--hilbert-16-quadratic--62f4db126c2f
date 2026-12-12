module

public import FourCycles.ShotIdentity
public import FourCycles.ParabolicCut

@[expose] public section

/-! # Analytic dependence of a transverse passage from a simple turn -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
variable {c : P → Flow.Coeff} {w : P → Plane} {m : P → ℝ} {p : P}

def endpoint (c : P → Flow.Coeff) (w : P → Plane) (m : P → ℝ) (u : P) :=
  terminal (Flow.field (c u)) (w u) (m u)

private theorem continuous_acc {P : Type*} [TopologicalSpace P] {c : P → Flow.Coeff}
    {z : P → Plane} {x : P} (hc : ContinuousAt c x) (hz : ContinuousAt z x) :
    ContinuousAt (fun p => acc (Flow.field (c p)) (z p)) x ∧
    ContinuousAt (fun p => ((Flow.field (c p)).eval (z p)).2) x := by
  have h (i : Fin 6) : ContinuousAt (fun y => c y i) x :=
    (continuous_apply i).continuousAt.comp hc
  unfold acc Flow.field Field.eval Poly.dx Poly.dy Poly.eval
  constructor <;> fun_prop

omit [NormedSpace ℝ P] [CompleteSpace P] in
private theorem forward_near (v : Shot (Flow.field (c p)) (w p) (m p))
    (hc : ContinuousAt c p) (hw : ContinuousAt w p) (hm : ContinuousAt m p)
    (ha : 0 < (m p-(w p).2)*acc (Flow.field (c p)) (w p))
    {f : P × ℝ → Plane} {g : P → ℝ} (hd : g p = v.d) (hg : ContinuousAt g p)
    (hf : ∀ t ∈ Icc 0 v.d, f (p,t)=v.z t ∧ ContinuousAt f (p,t)) :
    ∀ᶠ u in 𝓝 p, ∀ t ∈ Icc 0 (g u),
      0 < (m u-(w u).2)*acc (Flow.field (c u)) (f (u,t)) ∨
      0 < V (m u-(w u).2) (Flow.field (c u)) (f (u,t)) := by
  let k := fun x : P × ℝ => 0 < (m x.1-(w x.1).2)*acc (Flow.field (c x.1)) (f x) ∨
      0 < V (m x.1-(w x.1).2) (Flow.field (c x.1)) (f x)
  have test (t : ℝ) (ht : t ∈ Icc 0 v.d) : ∀ᶠ x in 𝓝 (p,t), k x := by
    obtain ⟨he,hf'⟩ := hf t ht
    obtain ⟨h₁,h₂⟩ := continuous_acc (hc.comp continuousAt_fst) hf'
    have hs : ContinuousAt (fun x : P × ℝ => m x.1-(w x.1).2) (p,t) :=
      (hm.comp (continuousAt_fst : ContinuousAt Prod.fst (p,t))).sub (hw.comp (continuousAt_fst : ContinuousAt Prod.fst (p,t))).snd
    rcases ht.1.eq_or_lt with rfl | hl
    · rw [v.start] at he
      have hu : 0 < (m p-(w p).2)*acc (Flow.field (c p)) (f (p,0)) := he.symm ▸ ha
      exact ((hs.mul h₁).eventually_const_lt hu).mono fun _ h => Or.inl h
    have hu : 0 < (m p-(w p).2)*((Flow.field (c p)).eval (f (p,t))).2 := by
      rw [he]; exact v.forward t ⟨hl,ht.2⟩
    exact ((hs.mul h₂).eventually_const_lt hu).mono fun _ h => Or.inr h
  have h : ∀ᶠ u in 𝓝 p, ∀ t ∈ Icc (0:ℝ) 1, k (u,t*g u) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hbc : ContinuousAt (fun q : P × ℝ => (q.1, q.2*g q.1)) (p,t) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (hg.comp continuousAt_fst))
    exact hbc.tendsto.eventually (test (t*g p) (by
      rw [hd]; exact ⟨mul_nonneg ht.1 v.pos.le,mul_le_of_le_one_left v.pos.le ht.2⟩))
  filter_upwards [h,hg.eventually_const_lt (hd.symm ▸ v.pos)] with u hu hv t ht
  specialize hu (t/g u) ⟨div_nonneg ht.1 hv.le,(div_le_one hv).mpr ht.2⟩
  rwa [div_mul_cancel₀ t hv.ne'] at hu

theorem Shot.tube (v : Shot (Flow.field (c p)) (w p) (m p))
    (hc : AnalyticAt ℝ c p) (hw : AnalyticAt ℝ w p) (hm : AnalyticAt ℝ m p)
    (hr : ∀ᶠ u in 𝓝 p, ((Flow.field (c u)).eval (w u)).2=0)
    (ha : 0 < (m p-(w p).2)*acc (Flow.field (c p)) (w p)) :
    AnalyticAt ℝ (endpoint c w m) p ∧
      ∀ᶠ u in 𝓝 p, Nonempty (Shot (Flow.field (c u)) (w u) (m u)) := by
  obtain ⟨f,U,hU,δ,hδ,he,hf⟩ := Flow.analytic_along (c p) v.pos.le v.ode
  rw [v.start] at hU he
  let ψ := fun q : P × ℝ => f ((c q.1,w q.1),q.2)
  have hψ (t : ℝ) (ht : t ∈ Icc 0 v.d) :
      ψ (p,t)=v.z t ∧ AnalyticAt ℝ ψ (p,t) ∧
        HasDerivAt (fun k => ψ (p,k)) ((Flow.field (c p)).eval (ψ (p,t))) t := by
    obtain ⟨h,ho⟩ := (hf _ (mem_of_mem_nhds hU)).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hh : AnalyticAt ℝ (fun x : P × ℝ => ((c x.1,w x.1),x.2)) (p,t) :=
      (((hc.contDiffAt (n := ω)).comp (p,t) contDiffAt_fst).prodMk
        (hw.contDiffAt.comp (p,t) contDiffAt_fst) |>.prodMk contDiffAt_snd).analyticAt
    exact ⟨he t ht,(h.contDiffAt.comp (p,t) hh.contDiffAt).analyticAt,ho⟩
  obtain ⟨hend,hsm,htr⟩ := hψ v.d ⟨v.pos.le,le_rfl⟩
  let b := fun x : P × ℝ => (ψ x).2-m x.1
  have hb : ContDiffAt ℝ ω b (p,v.d) :=
    hsm.contDiffAt.snd.sub (hm.contDiffAt.comp _ contDiffAt_fst)
  have hb' : b (p,v.d)=0 := by simp only [b,hend,v.endrow,sub_self]
  have hv : HasDerivAt (fun t => (ψ (p,t)).2) ((Flow.field (c p)).eval (v.z v.d)).2 v.d :=
    hend ▸ htr.snd
  have hn := right_ne_zero_of_mul (v.forward v.d ⟨v.pos,le_rfl⟩).ne'
  obtain ⟨g,hd,hg,hh,_⟩ := Quarter.Parabolic.implicit_cut (by simp) hb hb' (hv.sub_const (m p)) hn
  have pos := forward_near v hc.continuousAt hw.continuousAt hm.continuousAt ha hd hg.continuousAt
    (fun t ht => ⟨(hψ t ht).1,(hψ t ht).2.1.continuousAt⟩)
  have hends : ∀ᶠ u in 𝓝 p, endpoint c w m u=(g u,ψ (u,g u)) ∧
      Nonempty (Shot (Flow.field (c u)) (w u) (m u)) := by
    filter_upwards [hr, hh, pos, (hc.continuousAt.prodMk hw.continuousAt).preimage_mem_nhds hU,
      hg.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (hd.symm ▸ v.pos)
        (by rw [hd]; linarith : g p < v.d+δ))] with u hu hh' hp hmem hd'
    let z := fun t => ψ (u,t)
    let F := Flow.field (c u)
    have hs : z 0=w u := (hf _ hmem).1
    have ho : F.ArcODE z 0 (g u) := fun t ht =>
      ((hf _ hmem).2 t ⟨by linarith [ht.1],ht.2.trans_lt hd'.2⟩).2
    let a := m u-(w u).2
    have hzero : (V a F ∘ z) 0=0 := by simp [hs,V,hu,F]
    have hp' (t : ℝ) (ht : t ∈ Ioc 0 (g u)) : 0 < V a F (z t) := by
      have sub : Icc 0 t ⊆ Icc 0 (g u) := Icc_subset_Icc_right ht.2
      apply Excursion.upcross ht.1 (fun k hk => (acc_d (s := a) (ho k (sub hk))).differentiableAt)
        _ hzero.ge
      intro k hk he'
      rw [(acc_d (ho k (sub hk))).deriv]
      exact (hp k (sub hk)).resolve_right (not_lt.mpr he'.le)
    let q : Shot F (w u) (m u) := ⟨z,g u,hd'.1,ho,hs,sub_eq_zero.mp hh',hp'⟩
    exact ⟨q.terminal,⟨q⟩⟩
  rw [←hd] at hsm
  have hxg : ContDiffAt ℝ ω (fun u => (u,g u)) p := contDiffAt_id.prodMk hg
  have hψg : ContDiffAt ℝ ω (ψ ∘ (fun u => (u, g u))) p := by
    apply ContDiffAt.comp p _ hxg
    exact hsm.contDiffAt
  have hc' : AnalyticAt ℝ (fun u => (g u,ψ (u,g u))) p :=
    (hg.prodMk hψg).analyticAt
  exact ⟨hc'.congr (hends.mono fun _ h => h.1.symm),hends.mono fun _ h => h.2⟩

end
end FourCycles.Slide
