module

public import FourCycles.ThreeDirections
public import FourCycles.PhysicalRetention

@[expose] public section

/-! # Free variation in the scalar chart (§§7 and 10) -/

namespace FourCycles
open Perko Filter Set
open scoped Topology
noncomputable section

theorem scalar_strongFour {F : Field} (hf : F.strongFour) :
    ∃ c : Chart, c.field.strongFour := by
  obtain ⟨G,⟨e⟩,hx⟩ := Horizontal.exists_horizontal F
  by_cases hh : G.Y.xy = 0
  · let X (t : ℝ) : Field := { G with Y := { G.Y with xy := t } }
    have he : X 0 = G := by dsimp [X]; rw [← hh]
    have hc : Continuous (fun t => Flow.coefficients (X t)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [Flow.coefficients,X] <;> (try apply And.intro) <;> fun_prop
    have hev := Retention.eventually_strongFour (e.strongFour hf) he hc.continuousAt
    obtain ⟨t,ht,h₄⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually hev).exists
    let v := Horizontal.scalarChange (X t) hx ht.ne'
    exact ⟨_,v.strongFour h₄⟩
  exact ⟨_, (Horizontal.scalarChange G hx hh).strongFour (e.strongFour hf)⟩

namespace Perko.Chart
variable (c : Chart)

/-- A single endpoint off all of the algebraic exceptional sets. -/
def line (t : ℝ) : Chart :=
  ⟨(1-t)*c.q + 2*t, (1-t)*c.B + t, (1-t)*c.C + t,
    (1-t)*c.d + t, c.e, c.j, (1-t)*c.g + t⟩

@[simp] theorem line_zero : c.line 0 = c := by simp [line]

def regularChart : Prop :=
  c.q ≠ 0 ∧ c.q ≠ -1 ∧ c.q ≠ 1 ∧ c.C ≠ 0 ∧ c.B ≠ 0 ∧
    (1+2*c.q)*c.g ≠ 0 ∧ c.d^2+4*c.B*(1+2*c.q)*c.g ≠ 0 ∧
    c.field.discT ≠ 0 ∧ c.field.discH ≠ 0

private def exceptionalProduct :=
  c.q * ((c.q - (-1)) * ((c.q-1) * (c.C * (c.B * (((1+2*c.q)*c.g) *
    ((c.d^2 + 4*c.B*(1+2*c.q)*c.g) * (c.field.discT*c.field.discH)))))))

theorem regular_frequently : ∃ᶠ t in 𝓝 (0:ℝ), (c.line t).regularChart := by
  let g := fun t => (c.line t).exceptionalProduct
  have ha : AnalyticOnNhd ℝ g univ := by
    intro x _
    dsimp only [g,exceptionalProduct,Field.discT,Field.discH,Field.hXX,Field.hXY,Field.hYY,field,line]
    fun_prop
  have h₁ : g 1 ≠ 0 := by
    norm_num [g,exceptionalProduct,Field.discT,Field.discH,Field.hXX,Field.hXY,Field.hYY,field,line]
  have hn : ∃ᶠ t in 𝓝 (0:ℝ), g t ≠ 0 := by
    by_contra hh
    have he : g =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := by simpa using! not_frequently.mp hh
    exact h₁ (congrFun (ha.eq_of_eventuallyEq analyticOnNhd_const he) 1)
  simpa only [g,exceptionalProduct,regularChart,mul_ne_zero_iff,sub_ne_zero] using hn

theorem line_persists (hf : c.field.strongFour) :
    ∀ᶠ t in 𝓝 (0:ℝ), (c.line t).field.strongFour := by
  have hc : Continuous (fun t => Flow.coefficients (c.line t).field) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Flow.coefficients,line,field] <;> (try apply And.intro) <;> fun_prop
  exact Retention.eventually_strongFour hf (by simp) hc.continuousAt

/-- The alternatives of Part II, before normalizing the damping zeros. -/
def useful : Prop := c.gap < 0 ∨ (-(1/2) < c.q ∧ c.q < 1 ∧ 0 < c.score)

theorem strict_score (hf : c.field.strongFour) (hq : -(1/2) < c.q)
    (hk : c.q < 1) (hs : 0 ≤ c.score) :
    ∃ v : Chart, v.field.strongFour ∧ v.useful := by
  let d := fun t : ℝ => { c with C := c.C+t }
  have he : d 0 = c := by simp [d]
  have hc : Continuous (fun t => Flow.coefficients (d t).field) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Flow.coefficients,d,field] <;> (try apply And.intro) <;> fun_prop
  have hev := Retention.eventually_strongFour (X := fun t => (d t).field) hf
    (congrArg field he) hc.continuousAt
  obtain ⟨t,ht,h₄⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually hev).exists
  refine ⟨d t,h₄,.inr ⟨hq,hk,?_⟩⟩
  have hp : 0 < 1+2*c.q := by linarith
  have hinc : 0 < (1-c.q)*(1+2*c.q)^2*t := by positivity
  dsimp only [d,score] at hs ⊢
  linarith only [hs,hinc]

theorem useful_near (hu : c.useful) : ∀ᶠ t in 𝓝 (0 : ℝ), (c.line t).useful := by
  rcases hu with hg | ⟨hl,hu,hs⟩
  · have hc : Continuous (fun t => (c.line t).gap) := by unfold gap line; fun_prop
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (c.line t).gap < 0 :=
      hc.continuousAt.eventually_lt continuousAt_const (by simpa using hg)
    exact hn.mono (fun _ h => Or.inl h)
  have hq : Continuous (fun t => (c.line t).q) := by unfold line; fun_prop
  have hc : Continuous (fun t => (c.line t).score) := by unfold score line; fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), -(1/2) < (c.line t).q :=
    continuousAt_const.eventually_lt hq.continuousAt (by simpa using hl)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), (c.line t).q < 1 :=
    hq.continuousAt.eventually_lt continuousAt_const (by simpa using hu)
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (c.line t).score :=
    continuousAt_const.eventually_lt hc.continuousAt (by simpa using hs)
  filter_upwards [hn,hm,hp] with t h₁ h₂ h₃
  exact .inr ⟨h₁,h₂,h₃⟩

end Perko.Chart

theorem scalar_useful {F : Field} {a : Plane} (h : 4 ≤ (F.nest a).encard) :
    ∃ c : Chart, c.regularChart ∧ c.field.strongFour ∧ c.useful := by
  obtain ⟨G,hG⟩ := Retention.generic F a h
  obtain ⟨t,ht⟩ := hG.exists
  obtain ⟨v,hv⟩ := scalar_strongFour ht
  obtain ⟨u,hu,h₄⟩ := (v.regular_frequently.and_eventually (v.line_persists hv)).exists
  let c := v.line u
  have hd : c.field.discT ≠ 0 ∧ c.field.discH ≠ 0 := hu.2.2.2.2.2.2.2
  rcases lt_or_gt_of_ne hd.1 with hn | hp
  · have hh := c.one_direction_angle hn
    exact ⟨c,hu,h₄,.inl (by unfold Chart.gap; linarith only [hh])⟩
  obtain ⟨w,hw,hq,hk,hs⟩ := c.three h₄ hp hd.2
  obtain ⟨s,hf,hs⟩ := w.strict_score hw hq hk hs
  obtain ⟨x,hx,hy,hz⟩ := (s.regular_frequently.and_eventually
    ((s.line_persists hf).and (s.useful_near hs))).exists
  exact ⟨s.line x,hx,hy,hz⟩
end
end FourCycles
