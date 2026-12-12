module

public import FourCycles.AffinePhase
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section

/-! # Initial data of the affine response at the ordinary turn -/

namespace FourCycles.Response.Order.Affine
open Real Set Filter
open scoped Topology
noncomputable section
variable (k : ℝ)

theorem power_lim {f g : ℝ → ℝ} {a : ℝ} (n : ℕ) (hf : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : Tendsto (fun t => g t/t^n) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun t => f t/t^(n+1)) (𝓝[>] 0) (𝓝 (a/(n+1))) := by
  have he (t : ℝ) : HasDerivAt (fun t => t^(n+1)) ((n+1)*t^n) t := by
    simpa using! (hasDerivAt_id t).pow (n+1)
  apply HasDerivAt.lhopital_zero_right_on_Ioo (show (0:ℝ) < 1 by norm_num)
    (fun t _ => hd t) (fun t _ => he t) (fun t ht => by have := ht.1; positivity)
  · simpa only [hf] using ((hd 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · simpa using ((he 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  apply (hg.div_const (n+1)).congr'
  exact .of_forall (by intro t; dsimp; rw [div_div,mul_comm])

theorem d1 : Tendsto (fun t => d k t/t) (𝓝[>] 0) (𝓝 (1/2)) := by
  have h : Tendsto (fun t => (c k t/2)/t^0) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa using ((cd k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const 2
  simpa using power_lim 0 (at_zero k).2.1 (dd k) h

theorem R1 : Tendsto (fun t => R k t/t) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t => (L k t/2)/t^0) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Ld k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div_const 2
  simpa using power_lim 0 (at_zero k).2.2.2 (Rd k) h

theorem L2 : Tendsto (fun t => L k t/t^2) (𝓝[>] 0) (𝓝 (lam k/2)) := by
  have h : Tendsto (fun t => (R k t/2+2*lam k*d k t)/t^1) (𝓝[>] 0) (𝓝 (lam k)) := by
    convert! ((R1 k).div_const 2).add ((d1 k).const_mul (2*lam k)) using 1
    · funext t; ring
    congr 1; ring
  convert! power_lim 1 (at_zero k).2.2.1 (Ld k) h using 1; norm_num

theorem R3 : Tendsto (fun t => R k t/t^3) (𝓝[>] 0) (𝓝 (lam k/12)) := by
  have h : Tendsto (fun t => (L k t/2)/t^2) (𝓝[>] 0) (𝓝 ((lam k/2)/2)) := by
    apply ((L2 k).div_const 2).congr'; exact .of_forall (by intro t; ring)
  convert! power_lim 2 (at_zero k).2.2.2 (Rd k) h using 1; congr 1; ring

theorem c2 : Tendsto (fun t => (c k t-1)/t^2) (𝓝[>] 0) (𝓝 (-k^2/2)) := by
  have h : Tendsto (fun t => (-2*k^2*d k t)/t^1) (𝓝[>] 0) (𝓝 (-k^2)) := by
    convert! (d1 k).const_mul (-2*k^2) using 1
    · funext t; ring
    congr 1; ring
  convert! power_lim 1 (by simp) (fun t => (cd k t).sub_const 1) h using 1; norm_num

theorem d3 : Tendsto (fun t => (d k t-t/2)/t^3) (𝓝[>] 0) (𝓝 (-k^2/12)) := by
  have h : Tendsto (fun t => (c k t/2-1/2)/t^2) (𝓝[>] 0) (𝓝 ((-k^2/2)/2)) := by
    apply ((c2 k).div_const 2).congr'; exact .of_forall (by intro t; ring)
  convert! power_lim 2 (by simp) (fun t => (dd k t).sub ((hasDerivAt_id t).div_const 2)) h
    using 1; congr 1; ring

def coefficient := lam k/96-lam k*k^2/24

theorem L4 : Tendsto (fun t => (L k t-lam k*t^2/2)/t^4) (𝓝[>] 0) (𝓝 (coefficient k)) := by
  have hd (t : ℝ) : HasDerivAt (fun t => L k t-lam k*t^2/2)
      (R k t/2+2*lam k*(d k t-t/2)) t := by
    convert! (Ld k t).sub ((((hasDerivAt_id t).pow 2).const_mul (lam k)).div_const 2) using 1
    dsimp; ring
  have h : Tendsto (fun t => (R k t/2+2*lam k*(d k t-t/2))/t^3) (𝓝[>] 0)
      (𝓝 ((lam k/12)/2+2*lam k*(-k^2/12))) := by
    apply (((R3 k).div_const 2).add ((d3 k).const_mul (2*lam k))).congr'
    exact .of_forall (by intro t; ring)
  convert! power_lim 3 (by simp) hd h using 1; congr 1; unfold coefficient; ring

theorem R5 : Tendsto (fun t => (R k t-lam k*t^3/12)/t^5) (𝓝[>] 0) (𝓝 (coefficient k/10)) := by
  have hd (t : ℝ) : HasDerivAt (fun t => R k t-lam k*t^3/12)
      ((L k t-lam k*t^2/2)/2) t := by
    convert! (Rd k t).sub ((((hasDerivAt_id t).pow 3).const_mul (lam k)).div_const 12) using 1
    dsimp; ring
  have h : Tendsto (fun t => ((L k t-lam k*t^2/2)/2)/t^4) (𝓝[>] 0) (𝓝 (coefficient k/2)) := by
    apply ((L4 k).div_const 2).congr'; exact .of_forall (by intro t; ring)
  convert! power_lim 4 (by simp) hd h using 1; congr 1; ring

end
end FourCycles.Response.Order.Affine
