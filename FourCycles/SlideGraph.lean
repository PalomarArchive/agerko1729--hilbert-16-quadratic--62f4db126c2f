module

public import FourCycles.SlideClock
public import FourCycles.SlideArc

@[expose] public section

/-! # Using the turn as a coordinate for signed duration and both energies -/
namespace FourCycles.Slide
open Filter
open scoped Topology ContDiff
noncomputable section

structure Graph where
  E : ℝ → ℝ
  N : ℝ → ℝ

namespace Graph
variable (g : Graph) {a : ℝ}
def duration (a : ℝ) := -Real.log (deriv g.N a/deriv g.E a)
def diff (f : ℝ → ℝ) (a : ℝ) := deriv f a/deriv g.E a
def Q (a : ℝ) := Response.Q (g.duration a) (speed (g.E a)) (speed (g.N a))
def path : Path :=
  ⟨g.duration,fun x => Response.z (speed (g.E x)) (speed (g.N x)),
    fun x => Response.T (g.Q x) (g.diff g.duration x),
    fun x => Response.G (g.Q x) (g.diff g.duration x) (g.diff (g.diff g.duration) x),
    fun x => deriv g.E x*g.Q x⟩

structure Regular (a : ℝ) : Prop where
  E : AnalyticAt ℝ g.E a
  N : AnalyticAt ℝ g.N a
  e : 0 < deriv g.E a
  n : 0 < deriv g.N a

variable {g}
theorem Regular.near (h : g.Regular a) : ∀ᶠ b in 𝓝 a, g.Regular b := by
  filter_upwards [h.E.eventually_analyticAt,h.N.eventually_analyticAt,
    h.E.deriv.continuousAt.eventually_const_lt h.e,h.N.deriv.continuousAt.eventually_const_lt h.n]
    with b hb hc hd he
  exact ⟨hb,hc,hd,he⟩

theorem Regular.τ (h : g.Regular a) : AnalyticAt ℝ g.duration a :=
  ((h.N.deriv.div h.E.deriv h.e.ne').contDiffAt.log (div_pos h.n h.e).ne').neg.analyticAt

/-- The local inverse from launch energy to turn. -/
structure Local (g : Graph) (a : ℝ) where
  i : ℝ → ℝ
  value : i (g.E a)=a
  smooth : AnalyticAt ℝ i (g.E a)
  left : i ∘ g.E =ᶠ[𝓝 a] id
  right : g.E ∘ i =ᶠ[𝓝 (g.E a)] id

theorem Regular.exists_local (h : g.Regular a) : Nonempty (Local g a) := by
  have hc := h.E.contDiffAt (n := ω)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have he := h.E.differentiableAt.hasDerivAt.hasFDerivAt_equiv h.e.ne'
  exact ⟨⟨hc.localInverse he hn,hc.localInverse_apply_image he hn,(hc.to_localInverse he hn).analyticAt,
    (hc.hasStrictFDerivAt' he hn).eventually_left_inverse,
    (hc.hasStrictFDerivAt' he hn).eventually_right_inverse⟩⟩

namespace Local
variable (q : Local g a)
def M := g.N ∘ q.i
def τ := g.duration ∘ q.i

theorem analytic (h : g.Regular a) : AnalyticAt ℝ q.M (g.E a) ∧ AnalyticAt ℝ q.τ (g.E a) := by
  have h₁ : AnalyticAt ℝ g.N (q.i (g.E a)) := by rw [q.value]; exact h.N
  have h₂ : AnalyticAt ℝ g.duration (q.i (g.E a)) := by rw [q.value]; exact h.τ
  exact ⟨h₁.comp q.smooth,h₂.comp q.smooth⟩

theorem M_eq : q.M (g.E a)=g.N a := congrArg g.N q.value
theorem τ_eq : q.τ (g.E a)=g.duration a := congrArg g.duration q.value

theorem chain (h : g.Regular a) {F : ℝ → ℝ} (hF : AnalyticAt ℝ F a) :
    deriv (F ∘ q.i) =ᶠ[𝓝 (g.E a)] (g.diff F ∘ q.i) := by
  have hc : Tendsto q.i (𝓝 (g.E a)) (𝓝 a) := by
    simpa only [q.value] using q.smooth.continuousAt.tendsto
  filter_upwards [q.right.eventually_nhds,hc.eventually h.near,hc.eventually hF.eventually_analyticAt,
    q.smooth.eventually_analyticAt] with b hb hr hf hi
  have hd := HasDerivAt.of_local_left_inverse hi.continuousAt hr.E.differentiableAt.hasDerivAt hr.e.ne' hb
  exact (hf.differentiableAt.hasDerivAt.comp b hd).deriv

theorem energy (h : g.Regular a) : deriv q.M =ᶠ[𝓝 (g.E a)] fun E => Real.exp (-q.τ E) := by
  have hc : Tendsto q.i (𝓝 (g.E a)) (𝓝 a) := by
    simpa only [q.value] using q.smooth.continuousAt.tendsto
  filter_upwards [q.chain h h.N,hc.eventually h.near] with E he hr
  dsimp only [M,τ,Function.comp_apply,duration]
  rw [neg_neg,Real.exp_log (div_pos hr.n hr.e)]
  exact he

theorem responses (h : g.Regular a) :
    let p := Slide.path q.M q.τ
    ∀ᶠ x in 𝓝 a, g.path.t x=p.t (g.E x) ∧ g.path.z x=p.z (g.E x) ∧
      g.path.u x=p.u (g.E x) ∧ g.path.g x=p.g (g.E x) ∧ g.path.f x=deriv g.E x*p.f (g.E x) := by
  have hd : AnalyticAt ℝ (g.diff g.duration) a := h.τ.deriv.div h.E.deriv h.e.ne'
  have h₁ := q.chain h h.τ
  have h₂ := h₁.deriv.trans (q.chain h hd)
  filter_upwards [q.left,h.E.continuousAt.eventually h₁,h.E.continuousAt.eventually h₂]
    with x hx hu hv
  change q.i (g.E x)=x at hx
  simp only [path,Slide.path,M,τ,Q,hx,Function.comp_apply,hu,hv,and_self]

end Local
end Graph
end
end FourCycles.Slide
