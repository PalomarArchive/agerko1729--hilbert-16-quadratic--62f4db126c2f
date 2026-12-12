module

public import FourCycles.AffineInitial

@[expose] public section

/-! # Affine flights as solutions with the singular initial data at the turn -/

namespace FourCycles.Response.Order.Affine
open Real Set Filter
open scoped Topology
noncomputable section

variable (k : ℝ)
private theorem tid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem Z1 : Tendsto (fun t => Z k t/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  have hp := lam_pos k
  have h := (R3 k).div (L2 k) (by positivity)
  rw [show lam k/12/(lam k/2) = 1/6 by field_simp; norm_num] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hl := L_pos k ht
  dsimp [Z]; field_simp

theorem Z0 : Tendsto (Z k) (𝓝[>] 0) (𝓝 0) := by
  have h := (Z1 k).mul tid
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_mul_cancel₀ _ ht.ne'

def zeta := (coefficient k/10-coefficient k/6)/(lam k/2)

theorem Z3 : Tendsto (fun t => (Z k t-t/6)/t^3) (𝓝[>] 0) (𝓝 (zeta k)) := by
  have hp := lam_pos k
  apply (((R5 k).sub ((L4 k).div_const 6)).div (L2 k) (by positivity)).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hl := L_pos k ht
  dsimp [Z]; field_simp; ring

theorem G0 : Tendsto (fun t => 1-(Z k t)^2) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((Z0 k).pow 2)

theorem Slim : Tendsto (fun t => S k t-1/t) (𝓝[>] 0) (𝓝 0) := by
  have hp := lam_pos k
  have h := (tid.mul ((((d3 k).const_mul (lam k)).sub (L4 k)).add
    ((L2 k).mul ((Z1 k).pow 2)))).div ((L2 k).mul (G0 k)) (by positivity)
  rw [zero_mul,zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(G0 k).eventually_ne (by norm_num : (1:ℝ) ≠ 0)]
    with t (ht : 0 < t) hz
  have hl := L_pos k ht
  dsimp [S]; field_simp; ring

theorem Dlim : Tendsto (fun t => (D k t-2/3*t^2)/t^3) (𝓝[>] 0) (𝓝 0) := by
  have h := (tid.mul (((((Z3 k).mul (d1 k)).add ((d3 k).div_const 6)).const_mul 8).add
    (((Z1 k).pow 2).const_mul (2/3)))).div (G0 k) one_ne_zero
  rw [zero_mul,zero_div] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(G0 k).eventually_ne (by norm_num : (1:ℝ) ≠ 0)]
    with t (ht : 0 < t) hz
  dsimp [D]; field_simp; ring

def model {r : ℝ} (hk : 0 ≤ k) (hr : k*r ≤ π) : Varying r where
  z := Z k
  σ := S k
  input := fun _ => lam k
  T := D k
  zmem _ ht := Zmem hk ht.1 ((mul_le_mul_of_nonneg_left ht.2 hk).trans hr)
  zcont _ ht := (Zd k ht.1).continuousAt.continuousWithinAt
  zd _ ht := Z_deriv ht.1 (Zmem hk ht.1 ((mul_le_mul_of_nonneg_left ht.2.le hk).trans hr))
  σd _ ht := S_deriv ht.1 (Zmem hk ht.1 ((mul_le_mul_of_nonneg_left ht.2.le hk).trans hr))
  Tcont _ ht := (D_deriv ht.1 (Zmem hk ht.1
    ((mul_le_mul_of_nonneg_left ht.2 hk).trans hr))).continuousAt.continuousWithinAt
  Td _ ht := D_deriv ht.1 (Zmem hk ht.1 ((mul_le_mul_of_nonneg_left ht.2.le hk).trans hr))
  zlim := Z1 k
  σlim := Slim k
  Tlim := Dlim k
  zexp := by
    let w := fun t => (Z k t-t/6)/t^3
    have h : ContinuousOn w (Ioc 0 r) := by
      intro t ht
      exact (((Zd k ht.1).continuousAt.sub (continuousAt_id.div_const 6)).div
        (continuousAt_id.pow 3) (pow_ne_zero 3 ht.1.ne')).continuousWithinAt
    refine ⟨Function.update w 0 (zeta k),extend h (Z3 k),?_⟩
    intro t ht
    rw [Function.update_of_ne ht.1.ne']
    have hp := ht.1
    dsimp [w]; field_simp; ring

def star (r : ℝ) := model 0 (r := r) le_rfl (by simpa using pi_pos.le)

end
end FourCycles.Response.Order.Affine
