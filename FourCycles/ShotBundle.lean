module

public import FourCycles.SlideGraph
public import FourCycles.ShotEnergy
public import FourCycles.ShotSwing

@[expose] public section

/-! # Energy bundle of a pair of monotone shots -/
namespace FourCycles.Slide
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {c : Perko.Chart} {s : Response.Side c} {a : ℝ}

def graph (s : Response.Side c) : Graph := ⟨energy s (-s.e),energy s s.e⟩
def onset (s : Response.Side c) (a : ℝ) := (foot s (-s.e) a).2
def total (s : Response.Side c) (a : ℝ) := s.e*(time s (-s.e) a+time s s.e a)

private theorem signed_eq {F : Field} {a b : ℝ} {u v : ℝ → Plane}
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (F.eval (u t)) t)
    (hv : ∀ t ∈ uIcc a b, HasDerivAt v (F.eval (v t)) t)
    (h : u a=v a) : EqOn u v (uIcc a b) := by
  rcases le_total a b with hl | hl
  · rw [uIcc_of_le hl] at hu hv ⊢
    exact Field.segment_unique hu hv h
  rw [uIcc_of_ge hl] at hu hv ⊢
  exact Field.segment_unique_left hu hv h

namespace Passage
variable (p : Passage s a)
include p

theorem graph_regular (h : Returning s a) : (graph s).Regular a :=
  ⟨sideShot.smooth_energy p.launch h (rev_unit s),sideShot.smooth_energy p.ret h s.unit,
    sideShot.energy_d_pos p.launch h (rev_unit s),sideShot.energy_d_pos p.ret h s.unit⟩

theorem from_eq : onset s a=p.z 0 := by rw [onset,sideShot.foot_eq p.launch,p.start]

theorem total_eq : total s a=p.duration := by
  simp only [total,time,sideShot.foot_eq p.launch,sideShot.foot_eq p.ret,duration]

theorem stage : s.x (p.z 0)=0 ∧ s.v (p.z 0)^2/2=(graph s).E a := by
  rw [p.start]
  constructor
  · simp [Response.Side.x,p.launch.endrow]
  · change _=(velocity s (-s.e) a)^2/2
    rw [sideShot.velocity_eq p.launch]

theorem final : s.x (p.z p.duration)=0 ∧ s.v (p.z p.duration)^2/2=(graph s).N a := by
  rw [p.finish]
  constructor
  · simp [Response.Side.x,p.ret.endrow]
  · change _=(velocity s s.e a)^2/2
    rw [sideShot.velocity_eq p.ret]

theorem near (h : Returning s a) : AnalyticAt ℝ (onset s) a ∧ AnalyticAt ℝ (total s) a ∧
    ∀ᶠ x in 𝓝 a, Nonempty (Passage s x) := by
  obtain ⟨hl,hl'⟩ := sideShot.smooth p.launch h (rev_unit s)
  obtain ⟨hr,hr'⟩ := sideShot.smooth p.ret h s.unit
  refine ⟨hl.contDiffAt.snd.analyticAt,?_,?_⟩
  · exact (contDiffAt_const.mul (hl.contDiffAt.fst.add hr.contDiffAt.fst)).analyticAt
  filter_upwards [hl',hr'] with x hx hy
  exact ⟨⟨hx.some,hy.some⟩⟩

theorem bundle (h : Returning s a) (i : Graph.Local (graph s) a) :
    Nonempty (s.Bundle i.M ((graph s).E a) p.z p.duration) := by
  let E := (graph s).E a
  let α := onset s ∘ i.i
  let ρ := total s ∘ i.i
  obtain ⟨hf,ht,he⟩ := p.near h
  have hfa : AnalyticAt ℝ α E := (by rw [i.value]; exact hf : AnalyticAt ℝ (onset s) (i.i E)).comp i.smooth
  have hta : ContinuousAt ρ E :=
    (by rw [i.value]; exact ht.continuousAt : ContinuousAt (total s) (i.i E)).comp i.smooth.continuousAt
  have he₁ : α E=p.z 0 := by simp only [α,E,Function.comp_apply,i.value,p.from_eq]
  have he₂ : ρ E=p.duration := by simp only [ρ,E,Function.comp_apply,i.value,p.total_eq]
  obtain ⟨v⟩ := Return.exists_window (n := ω) he₁.symm (fun _ hh => p.ode hh)
    (hfa.eventually_analyticAt.mono fun _ h => h.contDiffAt)
  have hd := ordConnected_Ioo.uIcc_subset v.zero v.stop
  have hv := v.near.self_of_nhds
  have hlim : Tendsto i.i (𝓝 E) (𝓝 a) := by
    simpa only [i.value] using i.smooth.continuousAt.tendsto
  have hh : ∀ᶠ x in 𝓝 E, (s.x (v.flow (x,0))=0 ∧ s.v (v.flow (x,0))^2/2=x) ∧
      (s.x (v.flow (x,ρ x))=0 ∧ s.v (v.flow (x,ρ x))^2/2=i.M x) := by
    have hn : Ioo v.lo v.hi ∈ 𝓝 (ρ E) := by rw [he₂]; exact isOpen_Ioo.mem_nhds v.stop
    filter_upwards [hlim.eventually he,i.right,hta.eventually_mem hn,v.near] with x hx hi hr hv
    obtain ⟨q⟩ := hx
    have he₁ : v.flow (x,0)=q.z 0 := hv.1.trans q.from_eq
    have he₂ : ρ x=q.duration := q.total_eq
    rw [he₂] at hr
    have sub := ordConnected_Ioo.uIcc_subset v.zero hr
    have ho := signed_eq (u := fun t => v.flow (x,t)) (fun _ ht => (hv.2 _ (sub ht)).2)
      (fun _ ht => q.ode ht) he₁
    rw [he₁,he₂,show v.flow (x,q.duration)=q.z q.duration from ho right_mem_uIcc]
    exact ⟨⟨q.stage.1,q.stage.2.trans hi⟩,q.final⟩
  refine ⟨⟨v.flow,ρ,he₂,hta,?_,fun t hh => (hv.2 _ (hd hh)).1,?_,
    hh.mono fun _ h => h.1,hh.mono fun _ h => h.2⟩⟩
  · exact signed_eq (u := fun t => v.flow (E,t)) (fun _ ht => (hv.2 _ (hd ht)).2)
      (fun _ ht => p.ode ht) (hv.1.trans he₁)
  intro t hh
  filter_upwards [prod_mem_nhds v.near (isOpen_Ioo.mem_nhds (hd hh))] with q hq
  exact (hq.1.2 _ hq.2).2

def data (h : Returning s a) (i : Graph.Local (graph s) a) (hk : s.k=1)
    (hy : ∀ x ∈ Icc 0 a, 0 < s.y x) (hd : ∀ x ∈ Ioc 0 a, 0 < s.a x) :
    s.Data i.M i.τ ((graph s).E a) a :=
  Response.Side.data (p.swing h.pos hk hy h.restoring hd) (p.bundle h i).some
    (i.analytic (p.graph_regular h)).2.contDiffAt (i.energy (p.graph_regular h))

end Passage
end
end FourCycles.Slide
