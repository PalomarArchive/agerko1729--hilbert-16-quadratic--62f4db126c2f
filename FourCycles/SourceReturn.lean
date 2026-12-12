module

public import FourCycles.SourceWaves

@[expose] public section

/-! # Neutral return test at high-index sources (§11.2) -/

noncomputable section
open Set
namespace FourCycles.Saddle
namespace Waves
variable {p : Params} {l n m r : ℝ} (a : Waves p l n r) (hr : SourceRows p l n m)
    (s : Source p)
include hr

theorem exterior_d {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) :
    HasDerivAt a.e.S (s.curvature (left p u)) u := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  obtain ⟨hv,hy,_,hd⟩ := Saddle.left_spec p hp hr.low.1 hr.low.2 (a.he ▸ hu)
  have hy' := hr.low.1.trans_le hv
  rw [a.se]
  simpa only [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy' hy.ne),mul_one] using
    (s.slope_deriv hy' hy.ne).comp u hd

theorem interior_d {u : ℝ} (hu : u ∈ Ioc 0 (a.i.U 0)) :
    HasDerivAt a.i.S (s.curvature (right p u)) u := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  obtain ⟨hy,_,_,hd⟩ := Saddle.right_spec p hp hr.high (a.hi ▸ hu)
  have hy' := s.hp.1.trans hy
  rw [a.si]
  simpa only [mul_assoc,mul_inv_cancel₀ (heightD_ne p hy' hy.ne'),mul_one] using
    (s.slope_deriv hy' hy.ne').comp u hd

include s
theorem curved : a.i.Curved a.e p.γ := by
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have hL {u : ℝ} (hu : u ∈ Ioc 0 (a.e.U 0)) : left p u ∈ Ioo 0 p.A := by
    obtain ⟨h₁,h₂⟩ := a.left_spec hr hp hu
    exact ⟨hr.low.1.trans_le h₁,h₂⟩
  have hm : StrictMonoOn a.e.S (Ioc 0 (a.e.U 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun _ hx => (a.exterior_d hr s hx).continuousAt.continuousWithinAt)
    intro x hx
    have hu := interior_subset hx
    rw [(a.exterior_d hr s hu).deriv]
    exact (s.left (hL hu)).2
  refine ⟨(gamma_pos p s.hp).le,(p.gamma_lt_quarter hp.2.2.2).le,hm.monotoneOn,?_,
    fun _ hx => (a.interior_d hr s hx).differentiableAt,
    fun _ hx => (a.exterior_d hr s hx).differentiableAt,?_⟩
  · intro x hx
    rw [a.se,Function.comp_apply]
    exact (s.left (hL hx)).1.le
  intro x hx _ hs
  rw [(a.interior_d hr s hx).deriv]
  rw [a.si,Function.comp_apply] at hs
  exact s.right_concave (a.right_spec hr hp hx).1 hs

theorem no_bad_of_equal_slope
    (he : ∀ {x y : ℝ}, x ∈ Ioo 0 p.A → p.A < y → 0 < W p y → 0 < W p x →
      slope p y = slope p x → W p y*s.curvature y < W p x*s.curvature x)
    (i j μ : ℝ) : ¬ a.i.Bad a.e i j μ := by
  intro b
  have hp := p.saddleRange_of_cases (.inl s.hp)
  have h₁ := a.left_spec hr hp b.right
  have h₂ := a.right_spec hr hp b.left
  have hpos := a.exterior_pos hr hp b.right
  have hforce := b.force
  rw [a.wi,a.we,Function.comp_apply,Function.comp_apply] at hforce
  rw [a.we,Function.comp_apply] at hpos
  have hs := b.eqn
  rw [a.si,a.se,Function.comp_apply,Function.comp_apply] at hs
  have hd := he ⟨hr.low.1.trans_le h₁.1,h₁.2⟩ h₂.1 (hforce.symm ▸ mul_pos b.pos hpos) hpos hs
  have hle := b.curvature
  rw [(a.interior_d hr s b.left).deriv,(a.exterior_d hr s b.right).deriv] at hle
  rw [hforce] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left hle hpos.le]

end Waves

theorem source_nonpositive_return {p : Params} (hp : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hA : p.k/(1+p.q) ≤ p.A) {m : Plane} {r : ℝ}
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hr : 0 < r)
    (hf : p.field.FirstHit (markRay m) (launch m r) (launch m r))
    (hn : deriv (rayReturn p.field m) r = 1) : 0 < iteratedDeriv 2 (rayReturn p.field m) r := by
  have H := p.saddleRange_of_cases (.inl hp)
  have hq' : p.q ≠ -1 := by linarith
  obtain ⟨d⟩ := ray_data p H hm hy hr hf
  have hmat := d.is_match hm hy
  obtain ⟨s⟩ := source_of_match hp ha hmat (.inl hq)
  let a := d.waves hq' hn
  have hrows := d.rows hm hy ha
  exact d.weighted hq' hn hm hy ha (a.curved hrows s) (a.no_bad_of_equal_slope hrows s
    (fun hx hy hpos _ he => s.equal_slope hmat hq hA hx hy hpos he))

end FourCycles.Saddle
