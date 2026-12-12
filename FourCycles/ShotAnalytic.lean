module

public import FourCycles.SlidePanel

@[expose] public section

/-!
# Joint analyticity of duration and asymmetry

Restoring force is required at the turn only. The choice of section,
coefficients, and turning displacement may all vary.
-/
namespace FourCycles.Slide
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {c : ℝ → Perko.Chart} {u x : ℝ} {s : (v : ℝ) → Response.Side (c v)}

structure Shape (s : (v : ℝ) → Response.Side (c v)) (u : ℝ) : Prop where
  q : AnalyticAt ℝ (fun v => (c v).q) u
  g : AnalyticAt ℝ (fun v => (c v).g) u
  m : AnalyticAt ℝ (fun v => (s v).m) u
  coeff : ∀ k : ℝ, k^2=1 → AnalyticAt ℝ (fun v => Flow.coefficients (oriented (c v).field k)) u
  e : ∀ᶠ v in 𝓝 u, (s v).e=(s u).e
  norm : ∀ᶠ v in 𝓝 u, (s v).k=1

theorem Shape.energy (q : Shape s u) (h : Returning (s u) x) {k : ℝ} (hk : k^2=1)
    (p : sideShot (s u) k x) :
    AnalyticAt ℝ (fun v : Plane => Slide.energy (s v.1) k v.2) (u,x) := by
  let pc := fun v : Plane => Flow.coefficients (oriented (c v.1).field k)
  let w := fun v : Plane => turning (s v.1) v.2
  let m := fun v : Plane => (s v.1).m
  let y := fun v : Plane => (s v.1).y v.2
  have smooth {f : ℝ → ℝ} (hf : AnalyticAt ℝ f u) :
      ContDiffAt ℝ ω (fun v : Plane => f v.1) (u,x) := hf.contDiffAt.comp (u,x) contDiffAt_fst
  have hm : ContDiffAt ℝ ω m (u,x) := smooth q.m
  have he : AnalyticAt ℝ (fun v => (s v).e) u := analyticAt_const.congr (q.e.mono fun _ h => h.symm)
  have hy : ContDiffAt ℝ ω y (u,x) := hm.add ((smooth he).mul contDiffAt_snd)
  have hg := smooth q.g
  have hw : ContDiffAt ℝ ω w (u,x) := (hg.neg.div hy h.high.ne').prodMk hy
  have hc : ContDiffAt ℝ ω pc (u,x) := (q.coeff k hk).contDiffAt.comp (u,x) contDiffAt_fst
  have hr : ∀ᶠ v in 𝓝 (u,x), ((Flow.field (pc v)).eval (w v)).2=0 := by
    filter_upwards [hy.continuousAt.eventually_const_lt h.high] with v hv
    change ((oriented (c v.1).field k).eval (turn (c v.1) (y v))).2=0
    rw [orient_eval hk]
    change k*((c v.1).field.eval (turn (c v.1) (y v))).2=0
    rw [turn_rest _ hv,mul_zero]
  have ht := Shot.tube (c := pc) (m := m) (w := w) (p := (u,x)) p
    hc.analyticAt hw.analyticAt hm.analyticAt hr (h.turn_acc hk)
  have hl : ContDiffAt ℝ ω (fun v : Plane => landing (s v.1) k v.2) (u,x) :=
    ht.1.contDiffAt.snd.fst
  have hn : AnalyticAt ℝ (fun v => (s v).k) u :=
    analyticAt_const.congr (q.norm.mono fun _ h => h.symm)
  have ha := (smooth hn).mul (((smooth q.q).neg.mul (hm.log h.positive.ne')).exp)
  exact (((ha.mul (hl.add (hg.div hm h.positive.ne'))).pow 2).div_const 2).analyticAt

theorem Shape.energies (q : Shape s u) (h : Returning (s u) x) (p : Passage (s u) x) :
    AnalyticAt ℝ (fun v : Plane => (graph (s v.1)).E v.2) (u,x) ∧
      AnalyticAt ℝ (fun v : Plane => (graph (s v.1)).N v.2) (u,x) := by
  have he : ∀ᶠ v : Plane in 𝓝 (u,x), (s v.1).e=(s u).e := (continuousAt_fst : ContinuousAt Prod.fst (u,x)).tendsto.eventually q.e
  constructor
  · apply (q.energy h (Passage.rev_unit (s u)) p.launch).congr
    filter_upwards [he] with v hv
    change Slide.energy (s v.1) (-(s u).e) v.2=Slide.energy (s v.1) (-(s v.1).e) v.2
    rw [hv]
  apply (q.energy h (s u).unit p.ret).congr
  filter_upwards [he] with v hv
  change Slide.energy (s v.1) (s u).e v.2=Slide.energy (s v.1) (s v.1).e v.2
  rw [hv]

theorem Graph.coordinates {g : ℝ → Graph} (hx : (g u).Regular x)
    (hp : 0 < (g u).E x) (hn : 0 < (g u).N x)
    (hE : AnalyticAt ℝ (fun v : Plane => (g v.1).E v.2) (u,x))
    (hN : AnalyticAt ℝ (fun v : Plane => (g v.1).N v.2) (u,x)) :
    AnalyticAt ℝ (fun v : Plane => (g v.1).path.t v.2) (u,x) ∧
    AnalyticAt ℝ (fun v : Plane => (g v.1).path.z v.2) (u,x) := by
  have he : ContDiffAt ℝ ω (fun v : Plane => deriv (g v.1).E v.2) (u,x) :=
    (vertical_smooth hE).contDiffAt
  have hv : ContDiffAt ℝ ω (fun v : Plane => deriv (g v.1).N v.2) (u,x) :=
    (vertical_smooth hN).contDiffAt
  have h₁ : ContDiffAt ℝ ω (fun v : Plane => speed ((g v.1).E v.2)) (u,x) :=
    (contDiffAt_const.mul hE.contDiffAt).sqrt (by dsimp; positivity)
  have h₂ : ContDiffAt ℝ ω (fun v : Plane => speed ((g v.1).N v.2)) (u,x) :=
    (contDiffAt_const.mul hN.contDiffAt).sqrt (by dsimp; positivity)
  have hh : speed ((g u).E x)+speed ((g u).N x) ≠ 0 := by unfold speed; positivity
  exact ⟨((hv.div he hx.e.ne').log (div_pos hx.n hx.e).ne').neg.analyticAt,
    ((h₁.sub h₂).div (h₁.add h₂) hh).analyticAt⟩

theorem Shape.coordinates (q : Shape s u) (h : Active (s u) x) :
    AnalyticAt ℝ (fun v : Plane => (graph (s v.1)).path.t v.2) (u,x) ∧
    AnalyticAt ℝ (fun v : Plane => (graph (s v.1)).path.z v.2) (u,x) := by
  obtain ⟨he,hn⟩ := q.energies h.toReturning h.shots.some
  have hx := h.datum.arc.n_pos
  have hy := hx.trans h.datum.arc.p_gt
  have h₁ : 0 < (graph (s u)).E x := by rw [h.datum.arc.launch]; positivity
  have h₂ : 0 < (graph (s u)).N x := by rw [← h.index.M_eq,h.datum.arc.terminal]; positivity
  exact Graph.coordinates (g := fun u => graph (s u)) h.regular h₁ h₂ he hn

end
end FourCycles.Slide
