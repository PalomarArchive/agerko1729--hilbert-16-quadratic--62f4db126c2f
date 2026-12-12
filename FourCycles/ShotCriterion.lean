module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import FourCycles.ShotLength

@[expose] public section

/-! # A sufficient criterion for existence of a monotone ODE leg -/
namespace FourCycles.Slide
open Set
noncomputable section

def Y (s : ℝ) (z : Plane) := s*z.2
def V (s : ℝ) (F : Field) (z : Plane) := s*(F.eval z).2

variable {F : Field} {s m ε H : ℝ} {w : Plane} {W : Plane → ℝ}

theorem row_d {z : ℝ → Plane} {u : ℝ} (h : HasDerivAt z (F.eval (z u)) u) :
    HasDerivAt (Y s ∘ z) ((V s F ∘ z) u) u := by
  have ht : HasDerivAt (fun t => (z t).2) (F.eval (z u)).2 u := h.snd
  exact ht.const_mul s

structure Corridor (F : Field) (s : ℝ) (w : Plane) (m : ℝ) (W : Plane → ℝ)
    (ε H : ℝ) : Prop where
  forward : Y s w < s*m
  eps : 0 < ε
  high : 0 < H
  rest : V s F w=0
  start : W w=0
  velocity : ∀ u, Y s u ∈ Icc (Y s w) (s*m) → 0 ≤ V s F u →
    0 ≤ W u ∧ W u ≤ H*V s F u
  accel : ∀ (z : ℝ → Plane) t, HasDerivAt z (F.eval (z t)) t → Y s (z t) ∈ Icc (Y s w) (s*m) →
    V s F (z t)=0 → 0 < deriv (V s F ∘ z) t
  drive : ∀ (z : ℝ → Plane) t, HasDerivAt z (F.eval (z t)) t → Y s (z t) ∈ Icc (Y s w) (s*m) →
    0 ≤ V s F (z t) → DifferentiableAt ℝ (W ∘ z) t ∧
      ε-H*V s F (z t) ≤ deriv (W ∘ z) t ∧ deriv (W ∘ z) t ≤ H+H*V s F (z t)
  compact : ∀ L > 0, ∃ K : Set Plane, IsCompact K ∧
    ∀ u, Y s u ∈ Icc (Y s w) (s*m) → W u ∈ Icc 0 L → u ∈ K

namespace Corridor
variable (c : Corridor F s w m W ε H) {z : ℝ → Plane} {t : ℝ}
include c

theorem nz : s ≠ 0 := by
  intro h
  have he := c.forward
  simp [Y,h] at he

theorem agrees {v : ℝ} : 0 < (m-w.2)*v ↔ 0 < s*v := by
  have he : 0 < s*(m-w.2) := by have hh := c.forward; unfold Y at hh; linarith
  rcases mul_pos_iff.mp he with ⟨hs,hv⟩ | ⟨hs,hv⟩
  · simp [hs,hv]
  · simp [mul_pos_iff,hs,hv,hs.not_gt,hv.not_gt]

theorem run (ht : 0 ≤ t) (hz : z 0=w) (h : F.ArcODE z 0 t)
    (hm : ∀ u ∈ Icc 0 t, Y s (z u) ≤ s*m) :
    (∀ u ∈ Ioc 0 t, 0 < V s F (z u)) ∧
      Run (Y s ∘ z) (V s F ∘ z) (W ∘ z) ε H (s*m-Y s w) t := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivAt (Y s ∘ z) ((V s F ∘ z) u) u := row_d (h u hu)
  have hv (u : ℝ) (hu : u ∈ Icc 0 t) : DifferentiableAt ℝ (V s F ∘ z) u := by
    have ha := (F.smooth.differentiable (by norm_num) (z u)).comp u (h u hu).differentiableAt
    exact ha.snd.const_mul s
  have hp := outgoing ht hd hv (show (V s F ∘ z) 0=0 by simp [hz,c.rest])
    (fun u hu he => c.accel z u (h u hu) ⟨by simpa [hz] using he,hm u hu⟩)
  have hp' (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ V s F (z u) := by
    rcases hu.1.eq_or_lt with rfl | h'
    · rw [hz,c.rest]
    exact (hp u ⟨h',hu.2⟩).le
  have hinc : MonotoneOn (Y s ∘ z) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [(hd u (interior_subset hu)).deriv]
    exact hp' u (interior_subset hu)
  have hi (u : ℝ) (hu : u ∈ Icc 0 t) : Y s (z u) ∈ Icc (Y s w) (s*m) :=
    ⟨by simpa only [Function.comp_apply,hz] using hinc ⟨le_rfl,ht⟩ hu hu.1,hm u hu⟩
  have hw (u : ℝ) (hu : u ∈ Icc 0 t) := c.drive z u (h u hu) (hi u hu) (hp' u hu)
  refine ⟨hp,ht,c.eps,c.high,hd,fun u hu => (hw u hu).1,by simp [hz,c.start],?_,
    fun u hu => c.velocity _ (hi u hu) (hp' u hu),fun u hu => (hw u hu).2⟩
  intro u hu
  simp only [Function.comp_apply,hz,sub_nonneg,sub_le_sub_iff_right]
  exact hi u hu

theorem crosses (ht : 0 ≤ t) (hz : z 0=w) (h : F.ArcODE z 0 t)
    (he : s*m ≤ Y s (z t)) : Nonempty (Shot F w m) := by
  obtain ⟨u,hu,hm,hfirst⟩ := first_bad (f := fun u => s*m-Y s (z u)) ht
    (fun k hk => ((row_d (s := s) (h k hk)).const_sub (s*m)).continuousAt.continuousWithinAt)
    (by rw [hz]; exact sub_pos.mpr c.forward) (sub_nonpos.mpr he)
  have ho : F.ArcODE z 0 u := fun k hk => h k ⟨hk.1,hk.2.trans hu.2⟩
  have he : Y s (z u)=s*m := (sub_eq_zero.mp hm).symm
  refine ⟨⟨z,u,hu.1,ho,hz,mul_left_cancel₀ c.nz he,?_⟩⟩
  have hp : ∀ k ∈ Icc 0 u, Y s (z k) ≤ s*m := by
    intro k hk
    rcases hk.2.lt_or_eq with hv | rfl
    · exact (sub_pos.mp (hfirst k ⟨hk.1,hv⟩)).le
    exact he.le
  exact fun v hv => c.agrees.mpr ((c.run hu.1.le hz ho hp).1 v hv)

theorem reaches : Nonempty (Shot F w m) := by
  by_contra hn
  let B := s*m-Y s w
  have hb : 0 < B := sub_pos.mpr c.forward
  have hp := c.high
  have hv := c.eps
  let t := 2+4*H*B/ε
  have ht : 0 < t := by unfold t; positivity
  have hrun (u : ℝ) (hu : 0 ≤ u) (z : ℝ → Plane) (hz : z 0=w) (h : F.ArcODE z 0 u) :
      Run (Y s ∘ z) (V s F ∘ z) (W ∘ z) ε H B u := by
    apply (c.run hu hz h ?_).2
    intro k hk
    by_contra! he
    exact hn (c.crosses hk.1 hz (fun v hv => h v ⟨hv.1,hv.2.trans hk.2⟩) he.le)
  obtain ⟨K,hK,cover⟩ := c.compact (H*(t+B)) (by positivity)
  have hw := cover w ⟨le_rfl,c.forward.le⟩ ⟨c.start.ge,by rw [c.start]; positivity⟩
  have stay (u : ℝ) (hu : u ∈ Icc 0 t) (z : ℝ → Plane) (hz : z 0=w) (h : F.ArcODE z 0 u) :
      z u ∈ K := by
    have q := hrun u hu.1 z hz h
    have hu' : u ∈ Icc 0 u := ⟨hu.1,le_rfl⟩
    have hq := q.bound u hu'
    simp only [Function.comp_apply,hz,B,sub_nonneg,sub_le_sub_iff_right] at hq
    apply cover _ hq
    exact ⟨(q.speed u hu').1,(q.bounds hu').2.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hp.le)⟩
  obtain ⟨z,hz,h⟩ := prolong F w ht hK hw stay
  have hd := (hrun t ht.le z hz h).bounded
  unfold t at hd
  linarith

end Corridor
end
end FourCycles.Slide
