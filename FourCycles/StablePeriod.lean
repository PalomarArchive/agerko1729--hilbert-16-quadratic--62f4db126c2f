module

public import FourCycles.StableSection
public import FourCycles.Shrinking

@[expose] public section

/-!
# Period bounds away from the only equilibrium

Since the descending speeds stay away from zero, none of the
orbits can shrink to an equilibrium. Integrating a multiple of the
vertical velocity on each monotone arc then bounds the period.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Confinement
variable {p : Params} {g : Drive} {t u v : ℝ} {a : Plane}

private theorem c_entry : Continuous (entry p) := by unfold entry;fun_prop

theorem hole (w : Path p g) (hu : 0 < u) (hd : 0 < (g.shift p t).field.det a)
    (ht : (g.shift p t).field.trace a ≤ 0) (he : (g.shift p t).field.eval a = 0) :
    ∃ δ > 0, ∀ᶠ q in 𝓝 (t,a), ∀ r (c : Cross (g.shift p q.1) q.2 r),
      c.speed (w.range q.1) ∈ Icc u v → range c.L.z ⊆ (Metric.ball a δ)ᶜ := by
  let D := fun q : ℝ × Plane => (Flow.coefficients (g.shift p q.1).field,q.2)
  have hD : Continuous D := ((g.coefficients p).continuous.comp continuous_fst).prodMk continuous_snd
  rcases ht.lt_or_eq with hneg|hzero
  · obtain ⟨δ,hδ,hh⟩ := sink_hole hd hneg
    change ∀ᶠ q in 𝓝 (D (t,a)), _ at hh
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hD.continuousAt.eventually hh] with q hh
    simp only [D,Flow.field_coefficients] at hh
    intro r c _ z hz
    exact (hh c.zero _ c.periodic _ hz).not_gt
  have out : a ∉ entry p '' Icc u v := by
    rintro ⟨s,hs,h⟩
    have h₁ := entry_down (w.range t) (hu.trans_le hs.1)
    rw [entry_shift,h,he] at h₁
    exact h₁.false
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((isCompact_Icc.image c_entry).isClosed.isOpen_compl.mem_nhds out)
  obtain ⟨δ,hδ,hh⟩ := shrinks (⟨hzero,hd⟩ : ZeroTrace (g.shift p t).field a) (half_pos hε)
  change ∀ᶠ q in 𝓝 (D (t,a)), _ at hh
  refine ⟨δ,hδ,?_⟩
  have hm : ∀ᶠ q : ℝ × Plane in 𝓝 (t,a), dist q.2 a < ε/2 :=
    (continuousAt_snd : ContinuousAt Prod.snd (t,a)).eventually_mem (Metric.ball_mem_nhds a (half_pos hε))
  filter_upwards [hD.continuousAt.eventually hh,hm] with q hh hm
  simp only [D,Flow.field_coefficients] at hh
  intro r c hs z hz he
  have hv := hh (horiz _) c.zero _ c.periodic c.surrounds ⟨z,hz,he⟩ (c.speed_mem (w.range q.1))
  let b := entry p (c.speed (w.range q.1))
  have hb : dist b q.2 < ε/2 := hv
  apply hball (show b ∈ Metric.ball a ε from ?_) ⟨_,hs,rfl⟩
  exact (dist_triangle b q.2 a).trans_lt (by linarith)

private def mag (c : Params) (z : Plane) :=
  let v := c.field.eval z
  z.2*v.1^2 + v.2^2

private def corr (c : Params) (z : Plane) :=
  let v := c.field.eval z
  z.1*v.1 + (Retention.jac c.field z v).1 - v.2

private def product {c : Params} (L : Loop c.field) (t : ℝ) :=
  (c.field.eval (L.z t)).1 * (c.field.eval (L.z t)).2

private theorem product_rate {c : Params} (L : Loop c.field) (t : ℝ) :
    HasDerivAt (product L)
      (mag c (L.z t) + corr c (L.z t) * (c.field.eval (L.z t)).2) t := by
  have hd := Retention.field_rate c.field (L.ode t)
  let V := fun s => c.field.eval (L.z s)
  let J := Retention.jac c.field (L.z t) (V t)
  have hx : HasDerivAt (fun s => (V s).1) J.1 t := hd.fst
  have hy : HasDerivAt (fun s => (V s).2) J.2 t := hd.snd
  have hJ : J.2 = (L.z t).2*(V t).1 + (L.z t).1*(V t).2 := by
    simp [J,Retention.jac,Params.field,Poly.dx,Poly.dy]
  refine (hx.mul hy).congr_deriv ?_
  rw [hJ]
  dsimp [mag,corr,V,J]
  ring

private theorem arc_bound {c : Params} (L : Loop c.field) {d M u v : ℝ}
    (hu : product L u = 0) (hv : product L v = 0) (huv : u ≤ v)
    (hm : ∀ t, d ≤ mag c (L.z t))
    (hb : ∀ t ∈ Ioo u v, 0 ≤ (corr c (L.z t)+M)*(c.field.eval (L.z t)).2) :
    d*(v-u) ≤ M*((L.z v).2-(L.z u).2) := by
  let A := fun t => product L t + M*(L.z t).2 - d*t
  have hd (t : ℝ) : HasDerivAt A
      (mag c (L.z t) - d + (corr c (L.z t)+M)*(c.field.eval (L.z t)).2) t := by
    have hy : HasDerivAt (fun s => (L.z s).2) (c.field.eval (L.z t)).2 t := (L.ode t).snd
    refine (((product_rate L t).add (hy.const_mul M)).sub ((hasDerivAt_id t).const_mul d)).congr_deriv ?_
    ring
  have mono : MonotoneOn A (Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]
    exact fun t h => (hd t).deriv.symm ▸ add_nonneg (sub_nonneg.mpr (hm t)) (hb t h)
  have hh := mono (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  unfold A at hh
  rw [hu,hv] at hh
  linarith only [hh]


theorem periods (w : Path p g) {K : Set Plane} (hK : IsCompact K) (hN : K.Nonempty)
    (hy : ∀ z ∈ K, 0 ≤ z.2) (hO : ∀ z ∈ K, (g.shift p t).field.eval z ≠ 0) :
    ∃ S, ∀ᶠ s in 𝓝 t, ∀ m r (a : Cross (g.shift p s) m r), range a.L.z ⊆ K → a.L.T ≤ S := by
  let A := fun v : ℝ × Plane => mag (g.shift p v.1) v.2
  let C := fun v : ℝ × Plane => |corr (g.shift p v.1) v.2|
  have ha : Continuous A := by
    dsimp [A,mag,Drive.shift,Params.field,Field.eval,Poly.eval]
    fun_prop
  have hb : Continuous C := by
    dsimp [C,corr,Retention.jac,Drive.shift,Params.field,Field.eval,Poly.eval,Poly.dx,Poly.dy]
    fun_prop
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn (f := fun z => A (t,z)) hN
    (ha.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hd : 0 < A (t,z) := by
    have hy' := hy z hz
    have hn := hO z hz
    change 0 < z.2*((g.shift p t).field.eval z).1^2 + ((g.shift p t).field.eval z).2^2
    by_cases h : ((g.shift p t).field.eval z).2 = 0
    · have hx : ((g.shift p t).field.eval z).1 ≠ 0 := fun he => hn (Prod.ext he h)
      have ht : 0 < z.2 := hy'.lt_of_ne (by
        intro e
        rw [Params.field_eval] at h
        change z.1*z.2+p.A/(1+2*p.q) = 0 at h
        rw [←e,mul_zero,zero_add] at h
        exact div_ne_zero w.H.1.ne' w.H.2.2.2 h)
      positivity
    positivity
  let d := A (t,z)/2
  have hpos : 0 < d := half_pos hd
  have hlo : ∀ᶠ s in 𝓝 t, ∀ x ∈ K, d ≤ A (s,x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have he : d < A (t,x) := (half_lt_self hd).trans_le (hmin hx)
    exact (ha.continuousAt.eventually_mem (Ioi_mem_nhds he)).mono fun _ h => h.le
  obtain ⟨M,hM⟩ := (((isCompact_Icc : IsCompact (Icc (t-1) (t+1))).prod hK).image hb).bddAbove
  obtain ⟨H,hH⟩ := (hK.image continuous_snd).bddAbove
  have hp : 0 ≤ M := (abs_nonneg _).trans (hM ⟨(t,z),⟨⟨by simp,by simp⟩,hz⟩,rfl⟩)
  refine ⟨2*M*H/d,?_⟩
  filter_upwards [hlo,Icc_mem_nhds (by linarith : t-1 < t) (by linarith : t < t+1)] with b hlo ht
  intro m r a hL
  let L := a.L
  let s := a.arcs (w.range b)
  have h₁ (u : ℝ) : d ≤ mag (g.shift p b) (L.z u) := hlo _ (hL (mem_range_self _))
  have h₂ (u : ℝ) : |corr (g.shift p b) (L.z u)| ≤ M := hM ⟨(b,L.z u),⟨ht,hL (mem_range_self _)⟩,rfl⟩
  have h₃ : (L.z s.b).2 ≤ H := hH ⟨_,hL (mem_range_self _),rfl⟩
  have h₄ : 0 ≤ (L.z s.a).2 := hy _ (hL (mem_range_self s.a))
  have za : product L s.a = 0 := by unfold product L;rw [s.turn_a,mul_zero]
  have zb : product L s.b = 0 := by unfold product L;rw [s.turn_b,mul_zero]
  have zc : product L s.c = 0 := by simpa only [product,L,s.closed] using za
  have hu := arc_bound L (M := M) za zb s.ab.le h₁ (by
    intro u hu
    exact mul_nonneg (by linarith only [(abs_le.mp (h₂ u)).1]) (s.rising u hu).le)
  have hv := arc_bound L (M := -M) zb zc s.bc.le h₁ (by
    intro u hu
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [(abs_le.mp (h₂ u)).2]) (s.falling u hu).le)
  rw [show L.z s.c = L.z s.a from s.closed] at hv
  rw [←s.period_eq a.visit.hno,le_div_iff₀ hpos]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h₃ hp,mul_nonneg hp h₄]

end FourCycles.One.Stable
end
