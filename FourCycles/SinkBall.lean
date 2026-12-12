module

public import FourCycles.Blowup

@[expose] public section

/-! # A uniform hole in nearby periodic orbits at a hyperbolic sink

For a stable matrix A of size two, apply the quadratic form
‖adj(A)u‖₂² + det(A)‖u‖₂². Its derivative along Au is
2 det(A) tr(A) ‖u‖₂², including at a repeated real eigenvalue.
-/

namespace FourCycles.Confinement
open Set Filter
open Retention (jac)
open scoped Topology
noncomputable section

def adj (F : Field) (a u : Plane) : Plane :=
  (F.Y.dy a * u.1 - F.X.dy a * u.2, F.X.dx a * u.2 - F.Y.dx a * u.1)

def dot (u v : Plane) := u.1*v.1 + u.2*v.2

def energy (F : Field) (a u : Plane) :=
  Rotation.square (adj F a u) + F.det a * Rotation.square u

def rate (F : Field) (a u v : Plane) :=
  2 * (dot (adj F a u) (adj F a v) + F.det a * dot u v)

theorem energy_bound (F : Field) (a u : Plane) (hd : 0 ≤ F.det a) :
    F.det a * ‖u‖^2 ≤ energy F a u := by
  refine (mul_le_mul_of_nonneg_left (norm_sq_le u) hd).trans (le_add_of_nonneg_left ?_)
  unfold Rotation.square
  positivity

theorem rate_jac (F : Field) (a u : Plane) :
    rate F a u (jac F a u) = 2 * F.det a * F.trace a * Rotation.square u := by
  unfold rate dot adj jac Field.trace Field.det Rotation.square
  ring

theorem rate_scale (F : Field) (a u v : Plane) (r : ℝ) :
    rate F a (r • u) (r • v) = r^2 * rate F a u v := by
  simp [rate,adj,dot]
  ring

theorem energy_deriv (F : Field) (a : Plane) {t : ℝ} {z : ℝ → Plane} {v : Plane}
    (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => energy F a (z s)) (rate F a (z t) v) t := by
  have hx : HasDerivAt (fun s => (z s).1) v.1 t := hz.fst
  have hy : HasDerivAt (fun s => (z s).2) v.2 t := hz.snd
  have h := ((((hx.const_mul (F.Y.dy a)).fun_sub (hy.const_mul (F.X.dy a))).fun_pow 2).fun_add
    (((hy.const_mul (F.X.dx a)).fun_sub (hx.const_mul (F.Y.dx a))).fun_pow 2)).fun_add
      (((hx.fun_pow 2).fun_add (hy.fun_pow 2)).const_mul (F.det a))
  convert! h using 1
  simp [rate,adj,dot]
  ring

theorem uniform_rate {F : Field} {a : Plane} (hd : 0 < F.det a) (ht : F.trace a < 0) :
    ∃ ε > (0 : ℝ), ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → ∀ u : Plane, u ≠ 0 → ‖u‖ < ε →
        rate F a u ((Flow.field d.1).eval (d.2+u)) < 0 := by
  let f (w : (Flow.Data × ℝ) × Plane) :=
    rate F a w.2 ((Flow.field (zoomCoeff w.1)).eval w.2)
  have hf : Continuous f := by
    have h : Continuous (fun w : Plane × Plane => rate F a w.1 w.2) := by
      unfold rate dot adj
      fun_prop
    exact h.comp (continuous_snd.prodMk zoom_data_smooth.continuous)
  have h : ∀ᶠ v in 𝓝 ((Flow.coefficients F,a),(0:ℝ)),
      ∀ u ∈ Metric.sphere (0 : Plane) 1, f (v,u) < 0 := by
    apply (isCompact_sphere 0 1).eventually_forall_of_forall_eventually
    intro u hu
    apply hf.continuousAt.eventually_lt continuousAt_const
    have hn : u ≠ 0 := by rintro rfl; simp at hu
    change rate F a u ((zoom F a 0).eval u) < 0
    rw [zoom_zero,rate_jac]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ht)
      (Rotation.square_pos hn)
  obtain ⟨U,hU,V,hV,hneg⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε,he,?_⟩
  filter_upwards [hU] with d hdu heq u hu hε
  obtain ⟨v,hv,huv⟩ := normalized_vector u hu
  have rv : ‖u‖ ∈ V := hh (by simpa using hε)
  have hn : rate F a v ((zoom (Flow.field d.1) d.2 ‖u‖).eval v) < 0 :=
    hneg (show (d,‖u‖) ∈ U ×ˢ V from ⟨hdu,rv⟩) v hv
  rw [huv,zoom_eval,heq,zero_add,rate_scale]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hu)) hn

/-- All nonconstant periodic trajectories of nearby quadratic fields
with an equilibrium near a miss a common ball about a. -/
theorem sink_hole {F : Field} {a : Plane} (hd : 0 < F.det a) (ht : F.trace a < 0) :
    ∃ r > (0 : ℝ), ∀ᶠ d : Flow.Data in 𝓝 (Flow.coefficients F,a),
      (Flow.field d.1).eval d.2 = 0 → ∀ Γ, (Flow.field d.1).PeriodicOrbit Γ →
        ∀ x ∈ Γ, r ≤ dist x a := by
  obtain ⟨ε,he,hu⟩ := uniform_rate hd ht
  have hc : Continuous (fun w : Flow.Data × Plane => energy F a (w.2-w.1.2)) := by
    unfold energy Rotation.square adj
    fun_prop
  have hsmall : ∀ᶠ w in 𝓝 ((Flow.coefficients F,a),a),
      energy F a (w.2-w.1.2) < F.det a * ε^2 := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa [energy,adj,Rotation.square] using (mul_pos hd (sq_pos_of_pos he))
  obtain ⟨U,hU,V,hV,hbound⟩ := mem_nhds_prod_iff.mp hsmall
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r,hr,?_⟩
  filter_upwards [hu,hU] with d hneg hdu heq Γ hΓ x hx
  obtain ⟨z,hz,hm,⟨T,hT,hp⟩,rfl⟩ := hΓ
  let L : Loop (Flow.field d.1) := ⟨z,hz,hm,T,hT,hp⟩
  let E (w : Plane) := energy F a (w-d.2)
  obtain ⟨t,ht⟩ := Frame.Loop_min L E (hc.comp (continuous_const.prodMk continuous_id))
  have hl : IsLocalMin (fun s => E (z s)) t := Eventually.of_forall ht
  have hzero := hl.hasDerivAt_eq_zero (energy_deriv F a ((hz t).sub_const d.2))
  have hne : z t - d.2 ≠ 0 := by
    intro h
    have hn := L.regular t
    exact hn ((congrArg (Flow.field d.1).eval (sub_eq_zero.mp h)).trans heq)
  have hbig : ε ≤ ‖z t - d.2‖ := by
    by_contra! hn
    have hn' := hneg heq _ hne hn
    rw [show d.2 + (z t - d.2) = z t by abel] at hn'
    exact hn'.ne hzero
  have hmin : F.det a * ε^2 ≤ E (z t) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hbig 2) hd.le).trans
      (energy_bound F a _ hd.le)
  by_contra! hh
  have hz' := hbound (show (d,x) ∈ U ×ˢ V from ⟨hdu,hball hh⟩)
  obtain ⟨s,rfl⟩ := hx
  exact (hmin.trans (ht s)).not_gt hz'

/-- A common hole also puts the limiting mark in the bounded component. -/
theorem shared_disk {a b : Plane} {Γ : Orbit} {r : ℝ}
    (hs : Surrounds Γ b) (hb : dist b a < r) (hh : ∀ z ∈ Γ, r ≤ dist z a) :
    Surrounds Γ a ∧ Metric.ball a r ⊆ connectedComponentIn Γᶜ a := by
  have hr : 0 < r := dist_nonneg.trans_lt hb
  have ha : a ∈ Metric.ball a r := Metric.mem_ball_self hr
  have hsub : Metric.ball a r ⊆ Γᶜ := fun z hz hn => (hh z hn).not_gt hz
  have hinside := (convex_ball a r).isPreconnected.subset_connectedComponentIn ha hsub
  have he := connectedComponentIn_eq (hinside hb)
  exact ⟨⟨hsub ha,by rw [he]; exact hs.2⟩,hinside⟩


end
end FourCycles.Confinement
