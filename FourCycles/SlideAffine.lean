module

public import FourCycles.SlideArc
public import FourCycles.CubicOuterLocation

@[expose] public section

/-!
# Sliding the exterior section at constant duration

The affine profile matched in speed ratio and duration has
a larger first energy response. Its ratio changes at the same
rate whether the turn or the section is varied. This gives a
strict inequality for the two rates of an ordinary exterior.
-/

namespace FourCycles.Slide
open Set Filter Cubic Response.Order ModelFlight
open scoped Topology
noncomputable section

private theorem affine_algebra {t z P N a b c T : ℝ} (hp : 0 < P) (hn : 0 < N)
    (hd : P^2-N^2=1) (hz : z=(P-N)/(P+N)) (hT : 0 < T)
    (hb : b=P*N*(P-N)*T)
    (hl : a+b*P+c*P^2=(e t)⁻¹) (hr : a-b*N+c*N^2=e t) :
    ((1-z^2)/2-2*z*(a/b)/(P+N))*T=A t z := by
  have hgt : N < P := by nlinarith only [hp,hn,hd]
  have he := e_pos t
  have hleft : ((1-z^2)/2-2*z*(a/b)/(P+N))*T =
      2*((P*N)^2*T-a)/((P+N)^2*P*N) := by
    rw [hz,hb]
    field_simp [(sub_pos.mpr hgt).ne']; ring
  have hr1 : (1-z)/(1+z)=N/P := by
    rw [hz,show 1+(P-N)/(P+N)=2*P/(P+N) by field_simp; ring]
    field_simp; ring
  have hr2 : (1+z)/(1-z)=P/N := by
    rw [← inv_div,hr1,inv_div]
  have hright : A t z=2*(P^2-N^2)*(N^2*(e t)⁻¹-P^2*e t)/((P+N)^2*P*N) := by
    rw [A,mul_div_assoc ((e t)^2),hr1,hr2,hz]
    field_simp; ring
  have hx : N^2*(e t)⁻¹-P^2*e t=(P^2-N^2)*((P*N)^2*T-a) := by
    linear_combination -(N^2)*hl + P^2*hr + P*N*(P+N)*hb
  rw [hleft,hright,hx,hd,one_mul,mul_one]

theorem affine_rate {t z T : ℝ} (m : Datum t z T) (hd : m.poly.d=0) :
    m.wave.k t*T=A t z := by
  have ha : m.c.coeff.a₃=0 := hd
  have hh := Affine.coeff_one m.toMatch ha
  have hp := (m.toMatch.affine_signs ha).1
  have hv : 0 < T := pos_of_mul_pos_right (hh ▸ hp) m.c.mu_pos.le
  rw [m.c.mu_eq,Closure.Coordinates.α] at hh
  obtain ⟨hl,hr⟩ := Affine.quad_ends m.toMatch ha
  simp only [Closure.Quadratic.E,Closure.Quadratic.M,Closure.Quadratic.f,Affine.quad,
    mul_neg,neg_sq,←sub_eq_add_neg] at hl hr
  rw [show Real.exp (t/2)=(e t)⁻¹ by rw [e,neg_div,Real.exp_neg,inv_inv]] at hl
  rw [Ordinary.Model.k_end,Closure.Motion.speed m.toMatch,Closure.Coordinates.speed,
    Closure.Coordinates.force]
  exact affine_algebra m.c.p_pos m.c.n_pos m.c.normalized_energy.1 m.asymmetry.symm hv hh hl hr

theorem exterior_limit {t γ k : ℝ} {v : Profile t} (ht : 0 < t)
    (hv : Ordinary.Exterior v.toWave γ) (hw : Tendsto v.toWave.k (𝓝[<] t) (𝓝 k)) :
    k < A t (v.z t)/v.T t := by
  have hb : t ∈ Ioc 0 t := ⟨ht,le_rfl⟩
  have hstar := hv.above hb
  have hz : v.z t ∈ Ioo 0 (zStar t) := ⟨(v.zmem _ hb).1,hstar.1⟩
  have hs := hz.1.trans hz.2
  have hp : 0 < TStar t := by unfold TStar; positivity
  have hu := hp.trans hstar.2
  obtain ⟨m,hm⟩ := Ordinary.Model.affine (Cubic.Strip.ordinary_hits ht hz).1
  obtain ⟨μ,hμ⟩ := Ordinary.Model.constant_input hm
  have hT := hv.affine hb m.varying hμ m.readings.1.le
  have hT' := hT.trans_eq m.readings.2.1
  have hA := A_at_star ht hz.1 hz.2.le
  have hm' := (m.toMatch.affine_signs hm).1
  have hc := (hv.region hb ((m.sign ht).1.mpr hz.2)).order (Wave.full m.wave)
  have hk : k ≤ m.wave.k t := by
    by_contra! hn
    have hu : ∀ᶠ x in 𝓝[<] t, m.wave.k x < (v.take hb).toWave.k x := by
      have hv := (m.wave.k_lim ht (Ordinary.Model.Wc hm')).eventually_lt hw hn
      filter_upwards [hv] with x hx
      change _ < (v.toWave.take hb).k x
      rwa [Wave.k_take]
    exact hT.not_gt (Ordinary.against_rate (p := v.take hb) (q := Ordinary.measuredModel m)
      hc (Profile.low_take hb hv.low) ht m.readings.1.symm hu)
  have he := affine_rate m hm
  have hr : 0 < m.wave.k t := pos_of_mul_pos_left (he.symm ▸ hA) (hu.trans hT').le
  exact hk.trans_lt ((lt_div_iff₀ hu).mpr ((mul_lt_mul_of_pos_left hT' hr).trans_eq he))

theorem exterior_rate {t γ : ℝ} {v : Profile t} (ht : 0 < t)
    (hv : Ordinary.Exterior v.toWave γ) (hw : ContinuousAt v.W 0) :
    v.toWave.k t < A t (v.z t)/v.T t :=
  exterior_limit ht hv (v.toWave.k_lim ht hw)

end
end FourCycles.Slide
