module

public import FourCycles.StableBox
public import FourCycles.StablePeriod
public import FourCycles.RegularLimit

@[expose] public section

/-!
# Closedness of the constrained set of ray returns

Normalize the primitive period to one and pass to a limit of actual
solutions. The two transverse sections force the limit to move.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Confinement
variable {p : Params} {g : Drive} {t r u v : ℝ} {m : Plane}
    {b : ℕ → ℝ} {a : ℕ → Plane} {x : ℕ → ℝ} {up : Bool}

private theorem differential (z : Cross p m r) :
    fderiv ℝ rayDisp ((Flow.coefficients p.field,m),r) (0,1) = deriv (delta p.field m) r := by
  have h := (z.ray.family z.zero).1.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r (Flow.coefficients p.field,m)).prodMk (hasDerivAt_id r))
  simpa only [Function.comp_def,rayDisp,Flow.field_coefficients,id_eq] using h.deriv.symm

private theorem sign_closed (hb : Tendsto b atTop (𝓝 t)) (ha : Tendsto a atTop (𝓝 m))
    (hx : Tendsto x atTop (𝓝 r)) (z : ∀ n, Cross (g.shift p (b n)) (a n) (x n))
    (hs : ∀ n, Good up (delta (g.shift p (b n)).field (a n)) (x n)) (c : Cross (g.shift p t) m r) :
    Good up (delta (g.shift p t).field m) r := by
  have hw := ((((g.coefficients p).continuous.continuousAt.tendsto.comp hb).prodMk_nhds ha).prodMk_nhds hx)
  have hd : ContinuousAt (fun q => fderiv ℝ rayDisp q (0,1)) ((Flow.coefficients (g.shift p t).field,m),r) :=
    (c.ray.family c.zero).1.fderiv.continuousAt.clm_apply continuousAt_const
  have h := hd.tendsto.comp hw
  simp only [Function.comp_def,differential c,differential (z _)] at h
  cases up
  · exact le_of_tendsto h (Eventually.of_forall hs)
  exact ge_of_tendsto h (Eventually.of_forall hs)

private theorem orbit_closed (w : Path p g) {K : Set Plane} (hK : IsCompact K)
    (hb : Tendsto b atTop (𝓝 t)) (ha : Tendsto a atTop (𝓝 m)) (hx : Tendsto x atTop (𝓝 r))
    (he : (g.shift p t).field.eval m = 0) (hm : 0 < m.2) (hu : 0 < u)
    (z : ∀ n, Cross (g.shift p (b n)) (a n) (x n))
    (hs : ∀ n, (z n).speed (w.range (b n)) ∈ Icc u v)
    (hr : ∀ n, range (z n).L.z ⊆ K) {R : ℝ} (hR : ∀ n, (z n).L.T ≤ R) :
    ∃ c : Cross (g.shift p t) m r, c.speed (w.range t) ∈ Icc u v := by
  have hpos := ge_of_tendsto hx (Eventually.of_forall fun n => (z n).ray.pos.le)
  let L := fun n => (z n).L
  have hbound (n) : (L n).T ∈ Icc 0 R := ⟨(L n).pos.le,hR n⟩
  obtain ⟨T,hT,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq hbound
  choose i hi using fun n => (z n).launch_mem
  let f (n : ℕ) (s : ℝ) := (L (ψ n)).z ((L (ψ n)).T*s + i (ψ n))
  have hstart (n : ℕ) : f n 0 = launch (a (ψ n)) (x (ψ n)) := by simp [f,L,hi]
  have hf (n : ℕ) : Function.Periodic (f n) 1 := by
    intro s
    unfold f
    rw [mul_add,mul_one,add_right_comm,(L (ψ n)).per]
  have hrange (n : ℕ) (s : ℝ) : f n s ∈ K := hr _ (mem_range_self _)
  let G := fun v : Plane × Plane => v.1.2 • (g.shift p v.1.1).field.eval v.2
  have hG : Continuous G := by
    dsimp [G,Drive.shift,Params.field,Field.eval,Poly.eval]
    fun_prop
  have hg (n : ℕ) (s : ℝ) : HasDerivAt (f n) (G ((b (ψ n),(L (ψ n)).T),f n s)) s := by
    have dt := ((hasDerivAt_id' s).const_mul (L (ψ n)).T).add_const (i (ψ n))
    simpa only [Function.comp_def,mul_one] using ((L (ψ n)).ode _).scomp s dt
  have h₁ := (hb.comp hψ.tendsto_atTop).prodMk_nhds hlim
  obtain ⟨y,φ,hφ,hy,hper,hode⟩ := compact_ode hK hrange hf h₁ hG hg
  have h₀ : y 0 = launch m r := by
    have ht : Tendsto (fun n => launch (a n) (x n)) atTop (𝓝 (launch m r)) :=
      ha.add (hx.prodMk_nhds tendsto_const_nhds)
    exact tendsto_nhds_unique (hy.tendsto_at 0)
      (((ht.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop).congr'
        (Eventually.of_forall fun n => (hstart (φ n)).symm))
  have hneg (n : ℕ) : ∃ t, f n t ∈ entry p '' Icc u v := by
    obtain ⟨s,he⟩ := (z (ψ n)).speed_mem (w.range (b (ψ n)))
    refine ⟨(s-i (ψ n))/(L (ψ n)).T,_,hs (ψ n),?_⟩
    unfold f
    rw [mul_div_cancel₀ _ (L (ψ n)).pos.ne',sub_add_cancel]
    exact he.symm
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hode t).continuousAt
  obtain ⟨s,j,hj,hh⟩ := limit_meets (fun n => hf (φ n)) hc hy
    (isCompact_Icc.image (show Continuous (entry p) by unfold entry;fun_prop)).isClosed (fun n => hneg (φ n))
  have hdown := entry_down (w.range t) (hu.trans_le hj.1)
  have hup : 0 ≤ ((g.shift p t).field.eval (launch m r)).2 := by
    change 0 ≤ ((Saddle.chart (g.shift p t)).field.eval (launch m r)).2
    rw [Perko.Chart.launch_vertical (c := Saddle.chart (g.shift p t)) he]
    exact mul_nonneg hpos hm.le
  have hn : y 0 ≠ y s := by
    intro e
    rw [entry_shift,hh,←e,h₀] at hdown
    exact hdown.not_ge hup
  have hTp : 0 < T := by
    refine hT.1.lt_of_ne ?_
    intro e
    have hv : ∀ s, deriv y s = 0 := by
      intro s
      rw [(hode s).deriv]
      simp [G,←e]
    exact hn (is_const_of_deriv_eq_zero (fun x => (hode x).differentiableAt) hv 0 s)
  let k := fun u => y (u/T)
  have hsol : (g.shift p t).field.Solution k := by
    intro u
    have h := (hode (u/T)).scomp (h := fun s => s/T) u ((hasDerivAt_id' u).div_const T)
    simpa only [Function.comp_def,G,smul_smul,div_mul_cancel₀ _ hTp.ne',one_smul] using h
  have hmoves : ∃ u v, k u ≠ k v := ⟨0,s*T,by simpa [k,hTp.ne'] using hn⟩
  have hp : Function.Periodic k T := by
    intro u
    unfold k
    rw [add_div,div_self hTp.ne',hper]
  let M : Loop (g.shift p t).field := ⟨k,hsol,hmoves,T,hTp,hp⟩
  have hmem : launch m r ∈ range M.z := ⟨0,by simpa [M,k] using h₀⟩
  have hproj : Surrounds (range M.z) m :=
    Perko.Chart.frame.projected_enclosed (horiz _) M he ⟨0,by simp [M,k,h₀]⟩
  have hr : 0 < r := hpos.lt_of_ne (fun e => hproj.1 (by
    rw [←e,show launch m 0 = m by ext <;> simp] at hmem
    exact hmem))
  have hM : (g.shift p t).field.PeriodicOrbit (range M.z) := ⟨k,hsol,hmoves,⟨T,hTp,hp⟩,rfl⟩
  let c : Cross (g.shift p t) m r :=
    ⟨he,hm,disk_return hM hproj he (horiz _) hr hmem r ⟨hr,le_rfl⟩,
      periodic_fixed hM hproj he (horiz _) hr hmem⟩
  have hj' : entry (g.shift p t) j ∈ range c.L.z := by
    rw [c.periodic.eq_of_mem hM c.launch_mem hmem,entry_shift,hh]
    exact ⟨s*T,by simp [M,k,hTp.ne']⟩
  exact ⟨c,(c.speed_eq (w.range t) (hu.trans_le hj.1) hj') ▸ hj⟩

private theorem limiting (w : Path p g) {B : Positive.Profile} (h : Positive.Represents p B)
    (S : Saddle.Flights p) (H : Conditions p) (ht : t ∈ Icc 0 1)
    {K : Set Plane} (hK : IsCompact K) (hupper : ∀ z ∈ K, 0 ≤ z.2) (hu : 0 < u)
    (hb : Tendsto b atTop (𝓝 t)) (ha : Tendsto a atTop (𝓝 m)) (hx : Tendsto x atTop (𝓝 r))
    (z : ∀ n, Cross (g.shift p (b n)) (a n) (x n))
    (hs : ∀ n, (z n).speed (w.range (b n)) ∈ Icc u v) (hr : ∀ n, range (z n).L.z ⊆ K) :
    ∃ c : Cross (g.shift p t) m r, c.speed (w.range t) ∈ Icc u v := by
  have hm : 0 ≤ m.2 := ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp ha)
    (Eventually.of_forall (fun n => (z n).pos.le))
  have hh := hb.prodMk_nhds ha
  have he : (g.shift p t).field.eval m = 0 := by
    have hv : Continuous (fun q : ℝ × Plane => (g.shift p q.1).field.eval q.2) := by
      dsimp [Drive.shift,Params.field,Field.eval,Poly.eval]
      fun_prop
    have hlim := (hv.tendsto (t,m)).comp hh
    change Tendsto (fun n => (g.shift p (b n)).field.eval (a n)) atTop
      (𝓝 ((g.shift p t).field.eval m)) at hlim
    have hh₀ : (fun n => (g.shift p (b n)).field.eval (a n)) = fun _ => (0 : Plane) := funext (fun n => (z n).zero)
    rw [hh₀] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨hm',hd,hd'⟩ := w.mark_bounds h S H ht hm he
  obtain ⟨δ,hδ,hnear⟩ := hole (v := v) w hu hd hd' he
  let U := K \ Metric.ball m δ
  have hU : IsCompact U := hK.diff Metric.isOpen_ball
  have hlim : ∀ᶠ n in atTop, range (z n).L.z ⊆ U := by
    filter_upwards [hh.eventually hnear] with n hn y hy
    exact ⟨hr n hy,hn _ (z n) (hs n) hy⟩
  obtain ⟨n,hn⟩ := hlim.exists
  have hne : U.Nonempty := ⟨_,hn (z n).launch_mem⟩
  have hO (y) (hy : y ∈ U) : (g.shift p t).field.eval y ≠ 0 := by
    intro e
    have hv := w.marks_equal h S H ht (hupper y hy.1) hm e he
    exact hy.2 (by rw [hv];exact Metric.mem_ball_self hδ)
  obtain ⟨R,hR⟩ := periods w hU hne (fun y hy => hupper y hy.1) hO
  have bounds : ∀ᶠ n in atTop, (z n).L.T ≤ R := by
    filter_upwards [hlim,hb.eventually hR] with n hn hR
    exact hR _ _ (z n) hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 bounds
  let j := fun n : ℕ => N+n
  have hj : StrictMono j := fun _ _ h => Nat.add_lt_add_left h _
  exact orbit_closed w hK (hb.comp hj.tendsto_atTop) (ha.comp hj.tendsto_atTop) (hx.comp hj.tendsto_atTop)
    he hm'.1 hu (fun n => z (j n)) (fun n => hs (j n)) (fun n => hr (j n)) (fun n => hN _ (Nat.le_add_right _ _))

namespace Path
variable (w : Path p g)

def occupied (up : Bool) (u v : ℝ) : Set ℝ :=
  {t ∈ Icc (0:ℝ) 1 | ∃ m r, ∃ a : Cross (g.shift p t) m r,
    Good up (delta (g.shift p t).field m) r ∧ a.speed (w.range t) ∈ Icc u v}

theorem compact {B : Positive.Profile} (h : Positive.Represents p B)
    (S : Saddle.Flights p) (H : Conditions p) (hu : 0 < u) : IsCompact (w.occupied up u v) := by
  refine (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).of_isClosed_subset ?_ (fun _ h => h.1)
  apply IsSeqClosed.isClosed
  intro b t hmem hb
  have ht := isClosed_Icc.mem_of_tendsto hb (Eventually.of_forall fun n => (hmem n).1)
  choose a x z hd hs using fun n => (hmem n).2
  obtain ⟨K,hK,hy,R,hR⟩ := w.box S v
  have hc (n) := hR _ (hmem n).1 _ _ (z n) (hs n).2
  obtain ⟨y,_,j,hj,hconv⟩ := (hK.prod isCompact_Icc).tendsto_subseq
    (show ∀ n, (a n,x n) ∈ K ×ˢ Icc 0 R from fun n => (hc n).2)
  have ha : Tendsto (a ∘ j) atTop (𝓝 y.1) := continuous_fst.continuousAt.tendsto.comp hconv
  have hx : Tendsto (x ∘ j) atTop (𝓝 y.2) := continuous_snd.continuousAt.tendsto.comp hconv
  obtain ⟨c,hc⟩ := limiting w h S H ht hK hy hu (hb.comp hj.tendsto_atTop) ha hx
    (fun n => z (j n)) (fun n => hs (j n)) (fun n => (hc (j n)).1)
  exact ⟨ht,y.1,y.2,c,sign_closed (hb.comp hj.tendsto_atTop) ha hx
    (fun n => z (j n)) (fun n => hd (j n)) c,hc⟩

end Path
end FourCycles.One.Stable
end
