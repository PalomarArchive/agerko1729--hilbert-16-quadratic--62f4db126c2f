module

public import FourCycles.ResponseVarying

@[expose] public section

/-!
# Comparison data for the signed middle segment

The zero of partial duration can be a regular point or an exceptional
turn. In both cases the ratio and transformed input initially dominate
those of any ordinary excursion while the first variation is negative.
-/

namespace FourCycles.Response.Order
open Set Filter
open scoped Topology
noncomputable section

structure Signed (r : ℝ) where
  z : ℝ → ℝ
  σ : ℝ → ℝ
  input : ℝ → ℝ
  zmem : ∀ t ∈ Ioc 0 r, z t ∈ Ioo 0 1
  zcont : ContinuousOn z (Ioc 0 r)
  zd : ∀ t ∈ Ioo 0 r, HasDerivAt z ((1-(z t)^2)*(1/2-2*z t*σ t)) t
  σd : ∀ t ∈ Ioo 0 r, HasDerivAt σ (-(1+3*(z t)^2)*(σ t)^2+z t*σ t-input t/4) t
  T : ℝ → ℝ
  Tcont : ContinuousOn T (Ioc 0 r)
  Td : ∀ t ∈ Ioo 0 r, HasDerivAt T (T t/(2*z t)-B t (z t)) t
  Tneg : ∀ t ∈ Ioc 0 r, T t < 0
  start : ∀ᶠ t in 𝓝[>] 0, t/4 < z t ∧ σ t < 1/(2*t)

namespace Signed
variable {r t : ℝ} (p : Signed r)

def a (t : ℝ) := -p.σ t-j (p.z t)

@[simp] theorem V_eq : V (p.z t) (p.a t) = p.σ t := by unfold V a; ring

theorem zda (ht : t ∈ Ioo 0 r) : HasDerivAt p.z (F (p.z t) (p.a t)) t := by
  rw [F,p.V_eq]; exact p.zd t ht

theorem ad (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.a (M (p.z t) (p.a t)+p.input t/4) t := by
  have hz := p.zmem t (Ioo_subset_Ioc_self ht)
  convert! (p.σd t ht).neg.sub ((jd hz.1).comp t (p.zda ht)) using 1
  rw [M,p.V_eq]; ring

theorem initial (q : Varying r) (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] 0, q.z t < p.z t ∧ q.toCurve.a t < p.a t ∧ p.T t < q.T t := by
  have hz := q.zlim.eventually (eventually_lt_nhds (show (1:ℝ)/6 < 1/4 by norm_num))
  have hs := q.σlim.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))
  have hT := q.Tlim.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (show (0:ℝ)<1/4 by norm_num),
    p.start,hz,hs,hT] with t ht ht' h₁ h₂ h₃ h₄
  have h := Ioo_subset_Ioc_self ht
  refine ⟨lt_trans ?_ h₁.1,?_,(p.Tneg t h).trans ?_⟩
  · linarith only [(div_lt_iff₀ ht.1).mp h₂]
  · have hv : 2 < 1/(2*t) := (lt_div_iff₀ (mul_pos zero_lt_two ht.1)).mpr (by linarith [ht'.2])
    have he : 1/t = 2*(1/(2*t)) := by ring
    rw [he] at h₃
    unfold a Curve.a
    linarith only [hv,h₃,h₁.2,(j_bounds (p.zmem t h)).2,(j_bounds (q.zmem t h)).1]
  · have hp := (lt_div_iff₀ (pow_pos ht.1 3)).mp h₄
    linarith only [hp,mul_pos (sq_pos_of_pos ht.1) (show 0 < 2/3-t by linarith [ht'.2])]

end Signed
end
end FourCycles.Response.Order
