module

public import FourCycles.BelowExpansion

@[expose] public section

/-!
# Keeping the inactive residue nonnegative

A continuous test of the restoring term at the upper root allows
us to stop the radial variation at the first zero of V, if this
precedes the weak mark. No periodic orbit can occur there.
-/

namespace FourCycles.DoubleParams.Below
open Set
noncomputable section
variable (p : DoubleParams) (a : Plane)

def lastRoot (t : ℝ) :=
  let c := p.expanded a t
  (c.d+Real.sqrt (c.d^2-4*(1+2*c.q)*c.g))/2

def testV (t : ℝ) :=
  let y := lastRoot p a t
  let c := p.expanded a t
  (-(c.C*y^4+c.e*y^3+(c.j+c.g)*y^2-c.d*c.g*y+c.q*c.g^2))

theorem test_cont : Continuous (testV p a) := by
  unfold testV lastRoot expanded
  dsimp
  fun_prop

theorem initial (hp : p.regular) : testV p a 0 = p.V*(p.K-1)*p.K^2 := by
  have hc : p.expanded a 0 = p.chart := by simp [expanded,chart]
  have ht : lastRoot p a 0 = p.K := by
    rw [lastRoot,hc]
    change (1+p.K+Real.sqrt ((1+p.K)^2-4*(1+2*p.q)*(p.K/(1+2*p.q))))/2 = p.K
    rw [show (1+p.K)^2-4*(1+2*p.q)*(p.K/(1+2*p.q)) = (p.K-1)^2 by
      rw [mul_assoc,mul_div_cancel₀ _ hp.2.2.2.2]; ring,Real.sqrt_sq (sub_nonneg.mpr hp.1.le)]
    ring
  have hK := zero_lt_one.trans hp.1
  rw [testV,hc,ht,V,div_mul_cancel₀ _ (sub_pos.mpr hp.1).ne',R_eq _ hK.ne']
  change -(p.C*p.K^4+p.e*p.K^3+(p.j+p.chart.g)*p.K^2-(1+p.K)*p.chart.g*p.K+p.q*p.chart.g^2) = _
  field_simp
  ring

variable {p a} {t : ℝ} (w : (p.expanded a t).BothRoots)

theorem last_eq : lastRoot p a t = w.s := by
  have h₁ : (p.expanded a t).d = w.r+w.s := by rw [w.sum]; change -(-1)*_ = _; ring
  have h₂ : (1+2*(p.expanded a t).q)*(p.expanded a t).g = w.r*w.s := by
    rw [w.prod]; change -(-1)*_*_ = _; ring
  unfold lastRoot
  dsimp only
  rw [h₁,mul_assoc 4,h₂,show (w.r+w.s)^2-4*(w.r*w.s)=(w.s-w.r)^2 by ring,
    Real.sqrt_sq (sub_nonneg.mpr w.hrs.le)]
  ring

theorem test_eq : testV p a t = w.params.V*(w.params.K-1)*w.r^2*w.s^2 := by
  let c := p.expanded a t
  have hb : c.B = -1 := rfl
  have hs := (w.hr.trans w.hrs).ne'
  have hr := w.hr.ne'
  have he : w.params.R w.params.K = c.R w.s / w.r^2 := by
    let z : Plane := (-c.g/w.s,w.s)
    have hx : w.matrix.apply z = (-w.params.chart.g/(w.s/w.r),w.s/w.r) := by
      have hb := w.B_ne
      have hp := w.P_ne
      apply Prod.ext
      · dsimp only [Perko.Chart.BothRoots.matrix,Perko.Chart.BothRoots.params,DoubleParams.chart,
          Perko.Mat.apply,z,c]
        field_simp
        linear_combination w.prod
      · simp [Perko.Chart.BothRoots.matrix,Perko.Mat.apply,z,div_eq_mul_inv,mul_comm]
    have hg := congrArg Prod.fst (w.velocity z)
    rw [hx] at hg
    change w.params.R w.params.K = _ at hg
    rw [hg]
    change (-c.B*w.r)⁻¹*((-c.B*w.r)⁻¹*c.R w.s+0*_) = _
    rw [hb]
    ring
  have hK : w.params.K-1 ≠ 0 := (sub_pos.mpr ((one_lt_div w.hr).mpr w.hrs)).ne'
  rw [testV,last_eq w,V,div_mul_cancel₀ _ hK,he,neg_mul,div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  simp only [Perko.Chart.R,Perko.Chart.field,Poly.eval,hb]
  dsimp only [c]
  field_simp
  ring

theorem test_sign : (0 ≤ testV p a t ↔ 0 ≤ w.params.V) ∧ (testV p a t = 0 ↔ w.params.V = 0) := by
  have hK : 0 < w.params.K-1 := sub_pos.mpr ((one_lt_div w.hr).mpr w.hrs)
  have h := mul_pos (mul_pos hK (sq_pos_of_pos w.hr)) (sq_pos_of_pos (w.hr.trans w.hrs))
  rw [test_eq w,show w.params.V*(w.params.K-1)*w.r^2*w.s^2 =
    w.params.V*((w.params.K-1)*w.r^2*w.s^2) by ring]
  simp only [mul_nonneg_iff_of_pos_right h,mul_eq_zero,h.ne',or_false,and_self,iff_self]

private theorem truncation {f : ℝ → ℝ} (hf : Continuous f) (hi : 0 ≤ f 0) {b : ℝ} (hb : 0 ≤ b) :
    ∃ c ∈ Icc 0 b, (∀ t ∈ Icc 0 c, 0 ≤ f t) ∧ (c ≠ b → f c = 0) := by
  let K := Icc 0 b ∩ f ⁻¹' {0}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hbefore (t : ℝ) (ht : t ∈ Icc 0 b) (h : f t < 0) : ∃ s ∈ K, s < t := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' ht.1 hf.continuousOn ⟨h.le,hi⟩
    exact ⟨s,⟨⟨hs.1,hs.2.trans ht.2⟩,he⟩,hs.2.lt_of_ne (fun e => h.ne (e ▸ he))⟩
  by_cases hn : K.Nonempty
  · obtain ⟨c,hc,hmin⟩ := hc.exists_isMinOn hn continuous_id.continuousOn
    refine ⟨c,hc.1,fun t ht => ?_,fun _ => hc.2⟩
    by_contra! h
    obtain ⟨s,hs,hlt⟩ := hbefore t ⟨ht.1,ht.2.trans hc.1.2⟩ h
    exact (hlt.trans_le ht.2).not_ge (hmin hs)
  refine ⟨b,⟨hb,le_rfl⟩,fun t ht => ?_,fun h => (h rfl).elim⟩
  by_contra! h
  obtain ⟨s,hs,_⟩ := hbefore t ht h
  exact hn ⟨s,hs⟩

theorem admissible_count (hp : p.regular) (hq : 1 < p.q) (hL : 0 < p.L)
    (hv : 0 ≤ p.V) (hy : 0 < a.2) (hm : a.2 < 1)
    (H : ∀ v : DoubleParams, v.regular → v.q = p.q → v.L = p.L → 0 ≤ v.V → HitTest v) :
    (p.field.nest a).encard ≤ 2 := by
  apply reduce hp hq hy hm
  intro D
  have h₀ : 0 ≤ testV p a 0 := by rw [initial p a hp]; exact mul_nonneg (mul_nonneg hv (sub_nonneg.mpr hp.1.le)) (sq_nonneg _)
  obtain ⟨c,hc,hv,he⟩ := truncation (test_cont p a) h₀ D.time_pos.le
  apply D.expand hc
  · exact fun t ht w => H _ (D.regular w) rfl (Disk.score w) ((test_sign w).1.mp (hv t ht))
  intro hn w m _ hm hg
  obtain ⟨g⟩ := hg
  have hv := (test_sign w).2.mp (he hn)
  have hp := D.regular w
  have hr := g.below_ratio hp hq ((Disk.score w).symm ▸ hL) hv.ge hm
  obtain ⟨_,h⟩ := g.low_active hp.1 hm
  have hu := g.U_neg hp.1 hm (h.stop.trans_le h.top).le
  rw [hv] at hr
  exact hr.not_ge (mul_pos_of_neg_of_neg (neg_neg_of_pos (zero_lt_one.trans hp.1)) hu).le

end
end FourCycles.DoubleParams.Below
