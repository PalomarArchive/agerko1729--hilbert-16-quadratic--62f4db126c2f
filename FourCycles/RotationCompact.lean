module

public import FourCycles.RotationSeparation
public import FourCycles.RotationVariation
public import FourCycles.RegularLimit

@[expose] public section

/-!
# Compactness in a band under quadratic rotation

The product of the two velocities has derivative yX² + Y² + bY.
Away from equilibria the first two terms have a positive lower
bound. Integrating on the two monotone branches bounds the period
uniformly by the projection length times a constant.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.DoubleParams

open Perko.Chart (frame height)

variable {p : DoubleParams} {a : Plane}

private def mag (c : Perko.Chart) (z : Plane) :=
  let v := c.field.eval z
  z.2*v.1^2 + v.2^2

private def corr (c : Perko.Chart) (z : Plane) :=
  let v := c.field.eval z
  z.1*v.1 + (Retention.jac c.field z v).1 - v.2

private def product {c : Perko.Chart} (L : Loop c.field) (t : ℝ) :=
  (c.field.eval (L.z t)).1 * (c.field.eval (L.z t)).2

private theorem product_rate {c : Perko.Chart} (L : Loop c.field) (t : ℝ) :
    HasDerivAt (product L)
      (mag c (L.z t) + corr c (L.z t) * (c.field.eval (L.z t)).2) t := by
  have hd := Retention.field_rate c.field (L.ode t)
  let V := fun s => c.field.eval (L.z s)
  let J := Retention.jac c.field (L.z t) (V t)
  have hx : HasDerivAt (fun s => (V s).1) J.1 t := hd.fst
  have hy : HasDerivAt (fun s => (V s).2) J.2 t := hd.snd
  have hJ : J.2 = (L.z t).2*(V t).1 + (L.z t).1*(V t).2 := by
    simp [J,Retention.jac,Perko.Chart.field,Poly.dx,Poly.dy]
  refine (hx.mul hy).congr_deriv ?_
  rw [hJ]
  dsimp [mag,corr,V,J]
  ring

private theorem arc_bound {c : Perko.Chart} (L : Loop c.field) {d M u v : ℝ}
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

namespace Band
variable (B : Band p a)

theorem nonempty : B.K.Nonempty := by
  refine ⟨launch a B.h.r,frame.orbit_subset_chords _ B.h.hit,?_⟩
  exact fun h => B.lt.not_ge ((B.l.interval _ B.h.pos.le).mp h.1)

theorem period_bound {u v : ℝ} (huv : u ≤ v) :
    ∃ S : ℝ, ∀ t ∈ Icc u v, ∀ L : Loop (p.twist t).field,
      range L.z ⊆ B.K → (∀ s ∈ Ioo 0 L.T, L.z s ≠ L.z 0) → L.T ≤ S := by
  let K := Icc u v ×ˢ B.K
  let A := fun v : ℝ × Plane => mag (p.twist v.1) v.2
  let C := fun v : ℝ × Plane => |corr (p.twist v.1) v.2|
  have hc : IsCompact K := isCompact_Icc.prod B.compact
  have ha : Continuous A := by
    dsimp [A,mag,twist,Perko.Chart.field,Field.eval,Poly.eval]
    fun_prop
  have hb : Continuous C := by
    dsimp [C,corr,Retention.jac,twist,Perko.Chart.field,Field.eval,Poly.eval,Poly.dx,Poly.dy]
    fun_prop
  obtain ⟨w,hw,hmin⟩ := hc.exists_isMinOn ((nonempty_Icc.mpr huv).prod B.nonempty) ha.continuousOn
  have hd : 0 < A w := by
    have hy := B.height_pos hw.2
    have hn := mt (p.twist_stationary w.1 w.2).mp (B.no_equilibrium hw.2)
    unfold A mag
    by_cases h : ((p.twist w.1).field.eval w.2).1 = 0
    · have h' : ((p.twist w.1).field.eval w.2).2 ≠ 0 := fun he => hn (Prod.ext h he)
      positivity
    positivity
  obtain ⟨M,hM⟩ := (hc.image hb).bddAbove
  obtain ⟨H,hH⟩ := (B.compact.image continuous_snd).bddAbove
  have hp : 0 ≤ M := (abs_nonneg _).trans (hM ⟨w,hw,rfl⟩)
  refine ⟨2*M*H/A w,?_⟩
  intro t ht L hL hno
  obtain ⟨s⟩ := frame.nonempty_span L (p.twist t).hor_T
  have h₁ (u : ℝ) := hmin (a := (t,L.z u)) ⟨ht,hL (mem_range_self _)⟩
  have h₂ (u : ℝ) : |corr (p.twist t) (L.z u)| ≤ M := hM ⟨(t,L.z u),⟨ht,hL (mem_range_self _)⟩,rfl⟩
  have h₃ : (L.z s.b).2 ≤ H := hH ⟨_,hL (mem_range_self _),rfl⟩
  have h₄ := B.height_pos (hL (mem_range_self s.a))
  have za : product L s.a = 0 := by unfold product; rw [← height,s.bottom,mul_zero]
  have zb : product L s.b = 0 := by unfold product; rw [← height,s.top,mul_zero]
  have zc : product L s.c = 0 := by simpa only [product,s.closed] using za
  have hu := arc_bound L (M := M) za zb s.ab.le h₁ (by
    intro u hu
    exact mul_nonneg (by linarith only [(abs_le.mp (h₂ u)).1]) (by simpa using (s.up u hu).le))
  have hv := arc_bound L (M := -M) zb zc s.bc.le h₁ (by
    intro u hu
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [(abs_le.mp (h₂ u)).2])
      (by simpa using (s.down u hu).le))
  rw [s.closed] at hv
  rw [←span_period_eq s hno,le_div_iff₀ hd]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h₃ hp,mul_nonneg hp h₄.le]

theorem limiting_twist_hit {u v : ℝ} {x : ℕ → Plane} {y : Plane} (hxy : Tendsto x atTop (𝓝 y))
    (hx : ∀ n, x n ∈ Icc u v ×ˢ Icc B.l.r B.h.r) (hne : ∀ n, (x n).1 ≠ 0)
    (hh : ∀ n, (p.twist (x n).1).field.FirstHit (markRay a) (launch a (x n).2) (launch a (x n).2)) :
    (p.twist y.1).field.FirstHit (markRay a) (launch a y.2) (launch a y.2) := by
  have hxy₁ : Tendsto (fun n => (x n).1) atTop (𝓝 y.1) := continuous_fst.continuousAt.tendsto.comp hxy
  have hxy₂ : Tendsto (fun n => (x n).2) atTop (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp hxy
  have he (t : ℝ) := (p.twist_stationary t _).mpr B.stationary
  have hy : 0 < y.2 := B.l.pos.trans_le
    (ge_of_tendsto hxy₂ (Eventually.of_forall fun n => (hx n).2.1))
  choose L hr hs hno hd using fun n =>
    Perko.Chart.hit_loop (he _) B.positive (B.l.pos.trans_le (hx n).2.1) (hh n)
  have hsub (n : ℕ) := (B.trapped_of_ne (hne n) (hx n).2 (L n) (hs n) (hr n)).2
  obtain ⟨S,hS⟩ := B.period_bound ((hx 0).1.1.trans (hx 0).1.2)
  have hb (n : ℕ) : (L n).T ∈ Icc 0 S :=
    ⟨(L n).pos.le,hS _ (hx n).1 (L n) (hsub n) (hno n)⟩
  obtain ⟨T,hT,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  choose u hu using hr
  let f (n : ℕ) (s : ℝ) := (L (ψ n)).z ((L (ψ n)).T*s + u (ψ n))
  have hstart (n : ℕ) : f n 0 = launch a (x (ψ n)).2 := by simp [f,hu]
  have hf (n : ℕ) : Function.Periodic (f n) 1 := by
    intro s
    unfold f
    rw [mul_add,mul_one,add_right_comm,(L (ψ n)).per]
  have hK (n : ℕ) (s : ℝ) : f n s ∈ B.K := hsub _ (mem_range_self _)
  let G := fun v : Plane × Plane => v.1.2 • (p.twist v.1.1).field.eval v.2
  have hG : Continuous G := by
    dsimp [G,twist,Perko.Chart.field,Field.eval,Poly.eval]
    fun_prop
  have hg (n : ℕ) (s : ℝ) : HasDerivAt (f n) (G (((x (ψ n)).1,(L (ψ n)).T),f n s)) s := by
    have dt := ((hasDerivAt_id' s).const_mul (L (ψ n)).T).add_const (u (ψ n))
    simpa only [Function.comp_def,mul_one] using ((L (ψ n)).ode _).scomp s dt
  have h₁ := (hxy₁.comp hψ.tendsto_atTop).prodMk_nhds hlim
  obtain ⟨z,φ,hφ,hz,hper,hode⟩ := Confinement.compact_ode B.compact hK hf h₁ hG hg
  have h₀ : z 0 = launch a y.2 := by
    have ht := (launch_deriv a y.2).continuousAt.tendsto.comp
      ((hxy₂.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique (hz.tendsto_at 0)
      (ht.congr' (Eventually.of_forall fun n => (hstart (φ n)).symm))
  have hneg (n : ℕ) : ∃ t, (f n t).1 ≤ a.1 := by
    obtain ⟨r,hr,s,he⟩ := NestAnnulus.ray_hit (L (ψ n)) (hs (ψ n)) (-1) (by norm_num)
    refine ⟨(s-u (ψ n))/(L (ψ n)).T,?_⟩
    unfold f
    rw [mul_div_cancel₀ _ (L (ψ n)).pos.ne',sub_add_cancel,he,NestAnnulus.launch_x]
    linarith
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  obtain ⟨t,ht⟩ := Confinement.limit_meets (fun n => hf (φ n)) hc hz
    (isClosed_le continuous_fst continuous_const) (fun n => hneg (φ n))
  have hn : z 0 ≠ z t := by
    intro e
    change (z t).1 ≤ a.1 at ht
    rw [←e,h₀,NestAnnulus.launch_x] at ht
    linarith
  have hTp : 0 < T := by
    refine hT.1.lt_of_ne ?_
    intro e
    have hv : ∀ s, deriv z s = 0 := by
      intro s
      rw [(hode s).deriv]
      simp [G,←e]
    exact hn (is_const_of_deriv_eq_zero (fun x => (hode x).differentiableAt) hv 0 t)
  let g := fun u => z (u/T)
  have hsol : (p.twist y.1).field.Solution g := by
    intro u
    have h := (hode (u/T)).scomp (h := fun s => s/T) u ((hasDerivAt_id' u).div_const T)
    simpa only [Function.comp_def,G,smul_smul,div_mul_cancel₀ _ hTp.ne',one_smul] using h
  have hm : ∃ u v, g u ≠ g v :=
    ⟨0,t*T,by simpa [g,hTp.ne'] using hn⟩
  have hp : Function.Periodic g T := by
    intro u
    unfold g
    rw [add_div,div_self hTp.ne',hper]
  let M : Loop (p.twist y.1).field := ⟨g,hsol,hm,T,hTp,hp⟩
  have hmem : launch a y.2 ∈ range M.z := ⟨0,by simpa [M,g] using h₀⟩
  have hproj : Surrounds (range M.z) a :=
    frame.projected_enclosed (p.twist y.1).hor_T M (he _) ⟨0,by simp [M,g,h₀]⟩
  have hM : (p.twist y.1).field.PeriodicOrbit (range M.z) := ⟨g,hsol,hm,⟨T,hTp,hp⟩,rfl⟩
  have hv := (Confinement.disk_return hM hproj (he _) (p.twist y.1).hor_T hy hmem y.2 ⟨hy,le_rfl⟩).hit
  rwa [Confinement.periodic_fixed hM hproj (he _) (p.twist y.1).hor_T hy hmem] at hv

/-- The returns with a prescribed weak multiplier sign with parameter bounded away from zero. -/
def signedReturns (s u v : ℝ) : Set Plane :=
  {y ∈ Icc u v ×ˢ Icc B.l.r B.h.r |
    (p.twist y.1).field.FirstHit (markRay a) (launch a y.2) (launch a y.2) ∧
      0 ≤ s * fderiv ℝ (p.twistGap a) y (0,1)}

theorem compact_signed {s u v : ℝ} (h : 0 ∉ Icc u v) :
    IsCompact (B.signedReturns s u v) := by
  have hc : IsCompact (Icc u v ×ˢ Icc B.l.r B.h.r) := isCompact_Icc.prod isCompact_Icc
  refine hc.of_isClosed_subset ?_ (fun _ h => h.1)
  apply IsSeqClosed.isClosed
  intro x y hx hxy
  have hy := hc.isClosed.mem_of_tendsto hxy (Eventually.of_forall fun n => (hx n).1)
  have hr := B.limiting_twist_hit hxy (fun n => (hx n).1)
    (fun n he => h (he ▸ (hx n).1.1)) (fun n => (hx n).2.1)
  have hs := twist_ray_of_hit B.stationary B.positive (B.l.pos.trans_le hy.2.1) hr
  have hd : AnalyticAt ℝ (p.twistGap a) y := (twist_regular_ray B.stationary hs).1
  have hd' : ContinuousAt (fun z => fderiv ℝ (p.twistGap a) z (0,1)) y :=
    hd.fderiv.continuousAt.clm_apply continuousAt_const
  exact ⟨hy,hr,ge_of_tendsto ((hd'.const_mul s).tendsto.comp hxy) (Eventually.of_forall fun n => (hx n).2.2)⟩

def returns (u v : ℝ) : Set Plane :=
  {y ∈ Icc u v ×ˢ Icc B.l.r B.h.r |
    (p.twist y.1).field.FirstHit (markRay a) (launch a y.2) (launch a y.2) ∧
      0 ≤ fderiv ℝ (p.twistGap a) y (0,1)}

theorem compact_returns {u v : ℝ} (hu : 0 < u) (_hv : v ≤ 1) :
    IsCompact (B.returns u v) := by
  have hc := B.compact_signed (s := 1) (u := u) (v := v) (fun h => hu.not_ge h.1)
  simpa [signedReturns,returns] using hc

end Band

end FourCycles.DoubleParams
