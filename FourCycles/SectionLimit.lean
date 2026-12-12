module

public import FourCycles.RegularBand
public import FourCycles.LimitBand
public import FourCycles.Selection

@[expose] public section

/-! # The regular limiting section at a negative-trace maximum -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section
variable {p : Params}

theorem OrderedFour.sink (q : OrderedFour p) (hf : p.four) :
    p.field.attractingFocus q.b := by
  obtain ⟨a,ha,hs,_⟩ := hf
  obtain ⟨z,hz,hm,⟨T,hT,hper⟩,he⟩ := q.per 3
  let L : Loop p.field := ⟨z,hz,hm,T,hT,hper⟩
  have hg := enclosed_good (L := L) (he.symm ▸ q.inside 3) q.eqn
  have heq : q.b = a := by
    by_contra hne
    have h := good_opposite hg hs.1 hne
    have hr : q.b.2 * a.2 < 0 := by simpa [Params.field,Poly.dx] using h
    exact hr.not_ge (mul_pos q.pos.1 ha).le
  rw [heq]
  exact hs

def sectionFamily (p : Params) (a : Plane → Plane) (u : ℝ × Plane) :=
  delta (p.vary u.2).field (a u.2) u.1

theorem section_smooth {a : Plane → Plane} (ha : AnalyticAt ℝ a 0)
    {x : ℝ} (hr : HasRay p.field (a 0) x) (he : p.field.eval (a 0) = 0) :
    AnalyticAt ℝ (sectionFamily p a) (x,0) := by
  let g (u : ℝ × Plane) := ((Flow.coefficients (p.vary u.2).field,a u.2),u.1)
  have hg : AnalyticAt ℝ g (x,0) := by
    have h₁ : AnalyticAt ℝ (fun u : Plane => (Flow.coefficients (p.vary u).field,a u)) 0 :=
      (analytic_vary p).contDiffAt.analyticAt.prod ha
    exact (h₁.comp (f := Prod.snd) (x := (x,0)) analyticAt_snd).prod analyticAt_fst
  have heq : g (x,0) = ((Flow.coefficients p.field,a 0),x) := by simp [g]
  have h := (hr.family he).1
  rw [← heq] at h
  exact h.comp hg

theorem Outer.section_data (A : Outer p) (hα : 0 < p.α) :
    ∃ s : LimitSection p, ∃ a : Plane → Plane,
      a 0 = A.b ∧ AnalyticAt ℝ a 0 ∧ s.D = sectionFamily p a ∧
      (∀ᶠ u in 𝓝 (0:Plane), (p.vary u).field.eval (a u) = 0) ∧
      (∀ r ∈ Icc s.L s.R, HasRay p.field (a 0) r) := by
  obtain ⟨B⟩ := A.sink_band hα
  obtain ⟨a,h₀,ha,hs⟩ := analytic_sink A.bounds.bounds A.pos.1 (A.sink hα)
  let D := sectionFamily p a
  have he : Restoration.slice D 0 = A.gap := by
    ext r
    simp [Restoration.slice,D,sectionFamily,h₀,Outer.gap]
  have hR : ∀ r ∈ Icc B.L B.R, HasRay p.field (a 0) r := by rw [h₀]; exact B.ray
  have hsm : ∀ r ∈ Icc B.L B.R, ContDiffAt ℝ 3 D (r,0) := fun r hr =>
    (section_smooth ha (hR r hr) (h₀.symm ▸ A.good.1)).contDiffAt
  have ht : Tendsto (fun u => (Flow.coefficients (p.vary u).field,a u)) (𝓝 0)
      (𝓝 (Flow.coefficients p.field,A.b)) := by
    simpa [h₀] using ((analytic_vary p).continuous.continuousAt.prodMk ha.continuousAt).tendsto
  have hphys : ∀ᶠ u in 𝓝 0, Nonempty (RegularSection (p.vary u) (Restoration.slice D u) B.L B.R) := by
    filter_upwards [hs,ht.eventually B.nearby] with u hu hv
    exact regular_section hu.1 hu.2 (fun x hx => (hv x hx).1)
  obtain ⟨φ,hφ,hjet,hreg,hcovers⟩ := B.jets
  have hsections (n : ℕ) :
      Nonempty (RegularSection (slice p (A.v (φ n))) (A.gaps (φ n)) B.L B.R) :=
    regular_section ((A.Q (φ n)).sink (A.comp (φ n)).2) (A.Q (φ n)).pos.1 (hreg n)
  have hzeros (n : ℕ) (i : Fin 4) :
      Restoration.ZeroAt (A.gaps (φ n)) B.L B.R ((A.Q (φ n)).x i) :=
    ⟨hcovers n i (Fin.zero_le _),A.fixed (φ n) i⟩
  let S : LimitSection p := {
    L := B.L
    R := B.R
    D := D
    admissible := A.admissible hα
    smooth := hsm
    left := by rw [he]; exact B.signs hα
    right := by rw [he]; exact B.right
    physical := hphys
    v := A.v ∘ φ
    competitors := fun n => A.comp (φ n)
    tends := A.converges.comp hφ.tendsto_atTop
    g := A.gaps ∘ φ
    approximating := hsections
    zeros := fun n => ⟨_,_,_,_,(A.Q (φ n)).ordered (by decide : (0:Fin 4)<1),
      (A.Q (φ n)).ordered (by decide : (1:Fin 4)<2),(A.Q (φ n)).ordered (by decide : (2:Fin 4)<3),
      hzeros n 0,hzeros n 1,hzeros n 2,hzeros n 3⟩
    jets := by rw [he]; exact hjet }
  exact ⟨S,a,h₀,ha,rfl,hs.mono (fun _ h => h.1.1.1),hR⟩


end
end FourCycles.Confinement
