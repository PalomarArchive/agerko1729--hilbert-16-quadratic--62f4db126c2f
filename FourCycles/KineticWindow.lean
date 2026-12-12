module

public import FourCycles.CutSample
public import FourCycles.SignedSegment

@[expose] public section

/-!
# Cutting analytic trajectories at equal speeds

For a folded clock the equal-speed cut lies beyond zero signed
remaining time. The two energy variations give individual
branch clocks, including their limiting values at the turn.
-/

namespace FourCycles.Response
open Set Filter Flight DoubleParams
open scoped Topology
noncomputable section
variable {M τ : ℝ → ℝ} {E l : ℝ} {test : ℝ → Prop}

structure Window (v : Traversal M τ E test) (X : ℝ → ℝ) where
  c : ℝ
  bound : c ∈ Ioc 0 v.h
  pos : ∀ x ∈ Ioo 0 c, 0 < v.a x
  stop : v.f (E,c) = v.g (E,c)
  time : v.t c ≤ 0
  labels : ∀ x ∈ Icc 0 c, 0 < v.U x ∧ 0 < v.R x
  initial : v.t 0 = τ E
  inside : MapsTo X (Ioo 0 (τ E)) (Ioo 0 c)
  endpoint : X (τ E) = 0
  cont : ContinuousOn X (Ioc 0 (τ E))
  inv : ∀ t ∈ Ioc 0 (τ E), v.t (X t) = t
  speeds : ∀ t ∈ Ioc 0 (τ E), 0 < speed v.g (E,X t) ∧ speed v.g (E,X t) < speed v.f (E,X t)

def Traversal.window (v : Traversal M τ E) : Window v v.X where
  c := v.h
  bound := ⟨v.pos,le_rfl⟩
  pos _ ht := v.damping _ (Ioo_subset_Ioc_self ht)
  stop := by
    have h := right_mem_Icc.mpr v.pos.le
    rw [v.energy_f h,v.energy_g h,v.turn]
  time := v.stop.le
  labels _ hx := v.labels hx
  initial := v.start
  inside _ ht := v.X_interior ht
  endpoint := by rw [← v.start,v.XT (left_mem_Icc.mpr v.pos.le)]
  cont := v.X_cont.mono Ioc_subset_Icc_self
  inv _ ht := v.TX (Ioc_subset_Icc_self ht)
  speeds _ ht := v.velocities ht

namespace Trial.Segment
variable {w : Trial M τ E} (v : Trial.Segment w l)

theorem crossing : ∃ s ∈ Icc v.h l, w.f (E,s) = w.g (E,s) := by
  rcases v.edge with he | hl
  · exact ⟨v.h,⟨le_rfl,v.bound.2⟩,by rw [he,Trial.rest_f,Trial.rest_g]⟩
  have hc : ContinuousOn (Trial.gap w) (Icc 0 w.h) := w.energies.1.sub w.energies.2
  have hm : MonotoneOn (Trial.gap w) (Icc l w.h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc.mono (Icc_subset_Icc_left v.fold.pos.le))
    · rw [interior_Icc]
      exact fun x hx => (Trial.gap_eq w ⟨(v.fold.pos.trans hx.1).le,hx.2⟩).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    have hh : x ∈ Ico 0 w.h := ⟨(v.fold.pos.trans hx.1).le,hx.2⟩
    rw [(Trial.gap_eq w hh).deriv]
    exact (mul_pos (neg_pos.mpr (v.fold.after _ hx))
      (add_pos (w.left hh).1.positive (w.right hh).1.positive)).le
  have he := hm ⟨le_rfl,v.fold.end_le⟩ ⟨v.fold.end_le,le_rfl⟩ v.fold.end_le
  have hz : Trial.gap w w.h = 0 := by rw [Trial.gap,Trial.rest_f,Trial.rest_g,sub_self]
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' v.bound.2
    (hc.mono (Icc_subset_Icc v.pos.le v.fold.end_le)) ⟨he.trans_eq hz,hl.2.le⟩
  exact ⟨s,hs,sub_eq_zero.mp he⟩

def window : Window w v.X := by
  let c := v.crossing.choose
  have hc := v.crossing.choose_spec.1
  have hpos : 0 < c := v.pos.trans_le hc.1
  have htop : c ≤ w.h := hc.2.trans v.fold.end_le
  exact ⟨c,⟨hpos,htop⟩,fun x hx => v.fold.before x ⟨hx.1,hx.2.trans_le hc.2⟩,
    v.crossing.choose_spec.2,
    (v.fold.falling.antitoneOn (Ioc_subset_Icc_self v.bound) ⟨hpos.le,hc.2⟩ hc.1).trans_eq v.stop,
    fun _ hx => v.fold.labels ⟨hx.1,hx.2.trans htop⟩,Trial.start w,
    fun t ht => ⟨(v.X_interior ht).1,(v.X_interior ht).2.trans_le hc.1⟩,
    by rw [←Trial.start w,v.XT (left_mem_Icc.mpr v.pos.le)],
    v.X_cont.mono Ioc_subset_Icc_self,fun _ ht => v.TX (Ioc_subset_Icc_self ht),fun _ ht => v.velocities ht⟩

theorem window_le : v.window.c ≤ l := v.crossing.choose_spec.1.2

end Trial.Segment

namespace Window
variable {v : Traversal M τ E test} {X : ℝ → ℝ} (w : Window v X)

theorem sub : Icc 0 w.c ⊆ Icc 0 v.h := Icc_subset_Icc_right w.bound.2
theorem closed : MapsTo X (Ioc 0 (τ E)) (Icc 0 w.c) := by
  intro x hx
  rcases hx.2.lt_or_eq with hh | rfl
  · exact Ioo_subset_Icc_self (w.inside ⟨hx.1,hh⟩)
  rw [w.endpoint]
  exact left_mem_Icc.mpr w.bound.1.le

structure Height where
  H : ℝ → ℝ
  zero : H 0 = 0
  cont : ContinuousOn H (Icc 0 w.c)
  deriv : ∀ x ∈ Ioo 0 w.c, HasDerivAt H (v.a x) x

namespace Height
variable {w} (g : Height w)

theorem inc : StrictMonoOn g.H (Icc 0 w.c) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) g.cont
  rw [interior_Icc]
  exact fun x hx => (g.deriv x hx).deriv.symm ▸ w.pos x hx

theorem pos : 0 < g.H w.c := g.zero.symm.trans_lt
  (g.inc (left_mem_Icc.mpr w.bound.1.le) (right_mem_Icc.mpr w.bound.1.le) w.bound.1)

def inv : Pullback g.H 0 w.c 0 (g.H w.c) :=
  Classical.choice (Pullback.of_mono w.bound.1.le g.cont g.inc g.zero rfl)

def W (s : ℝ) := -v.b (g.inv.x s)/v.a (g.inv.x s)

theorem ideriv {x : ℝ} (hx : x ∈ Ioo 0 (g.H w.c)) :
    HasDerivAt g.inv.x (v.a (g.inv.x x))⁻¹ x :=
  g.inv.deriv hx (g.deriv _ (g.inv.interior hx)) (w.pos _ (g.inv.interior hx)).ne'

theorem i₀ : g.inv.x 0 = 0 := (congrArg g.inv.x g.zero.symm).trans (g.inv.left _ (left_mem_Icc.mpr w.bound.1.le))
theorem i₁ : g.inv.x (g.H w.c) = w.c := g.inv.left _ (right_mem_Icc.mpr w.bound.1.le)

def leg (ε : ℝ) (hs : ε^2 = 1) (f : Family) (A U : ℝ → ℝ)
    (ha : ∀ x, A x = ε*v.a x)
    (hl : ∀ x ∈ Ioo 0 w.c, Law f A v.b (E,x) ∧ D f (E,x) = U x)
    (hc : ContinuousOn (fun x => f (E,x)) (Icc 0 w.c))
    (hu : ContinuousOn U (Icc 0 w.c)) (hp : ∀ x ∈ Icc 0 w.c, 0 < U x) :
    Excursion.Leg 0 (g.H w.c) ε g.W where
  speed x := speed f (E,g.inv.x x)
  clock x := ε*(Real.log (U (g.inv.x x))-Real.log (U 0))
  cont := (continuousOn_const.mul (hc.comp g.inv.cont g.inv.closed)).sqrt
  ctime := continuousOn_const.mul (((hu.log (fun x hx => (hp _ hx).ne')).comp g.inv.cont g.inv.closed).sub
    continuousOn_const)
  pos _ hx := (hl _ (g.inv.interior hx)).1.positive
  energy x hx := by
    have h := (hl _ (g.inv.interior hx)).1
    have hd := h.kinetic.comp x (g.ideriv hx)
    have he : (fun t => speed f (E,g.inv.x t)^2/2) =ᶠ[𝓝 x] fun t => f (E,g.inv.x t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [(hl _ (g.inv.interior ht)).1.square]
      ring
    refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
    have hp := w.pos _ (g.inv.interior hx)
    rw [ha]
    dsimp [W]
    field_simp
    ring
  time x hx := by
    let y := g.inv.x x
    have hy := g.inv.interior hx
    obtain ⟨h,hu⟩ := hl _ hy
    have hpos := hp _ (Ioo_subset_Icc_self hy)
    have he : U =ᶠ[𝓝 y] fun s => D f (E,s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with s ht
      exact (hl _ ht).2.symm
    have hd := ((h.label.congr_of_eventuallyEq he).log hpos.ne').comp x (g.ideriv hx)
    refine ((hd.sub_const (Real.log (U 0))).const_mul ε).congr_deriv ?_
    have hp := w.pos _ hy
    have hn := h.positive
    simp only [ha,hu]
    field_simp
    exact hs

def flight : Excursion.CutFlight g.W where
  h := g.H w.c
  h_pos := g.pos
  p := g.leg (-1) (by norm_num) v.f (-v.a) v.U (by simp)
    (fun _ hx => v.left ⟨hx.1.le,hx.2.trans_le w.bound.2⟩)
    (v.energies.1.mono w.sub) (v.continuous_U.mono w.sub) (fun _ hx => (w.labels _ hx).1)
  n := g.leg 1 (by norm_num) v.g v.a v.R (by simp)
    (fun _ hx => v.right ⟨hx.1.le,hx.2.trans_le w.bound.2⟩)
    (v.energies.2.mono w.sub) (v.continuous_R.mono w.sub) (fun _ hx => (w.labels _ hx).2)
  p_zero := by simp [leg,g.i₀]
  n_zero := by simp [leg,g.i₀]

theorem elapsed {x : ℝ} (hx : x ∈ Icc 0 w.c) :
    g.flight.elapsed (g.H x) = τ E-v.t x := by
  have h₀ := w.labels _ (left_mem_Icc.mpr w.bound.1.le)
  have h₁ := w.labels _ hx
  simp only [Excursion.CutFlight.elapsed,flight,leg,g.inv.left _ hx,←w.initial,Traversal.t,
    Real.log_div h₁.1.ne' h₁.2.ne',Real.log_div h₀.1.ne' h₀.2.ne']
  ring

theorem duration : g.flight.duration = τ E-v.t w.c := g.elapsed (right_mem_Icc.mpr w.bound.1.le)

theorem cut : g.flight.loss g.flight.h = 0 := by simp [Excursion.CutFlight.loss,flight,leg,g.i₁,speed,w.stop]

theorem rest (he : w.c = v.h) : g.flight.n.speed g.flight.h = 0 ∧ g.flight.p.speed g.flight.h = 0 := by
  have h := right_mem_Icc.mpr v.pos.le
  simp only [flight,leg,g.i₁,speed]
  rw [he,v.energy_g h,v.energy_f h,←v.turn,energy,v.rest]
  norm_num

theorem p_eq {x : ℝ} (hx : x ∈ Icc 0 w.c) : g.flight.p.speed (g.H x) = speed v.f (E,x) := by
  simp only [flight,leg,g.inv.left _ hx]

theorem n_eq {x : ℝ} (hx : x ∈ Icc 0 w.c) : g.flight.n.speed (g.H x) = speed v.g (E,x) := by
  simp only [flight,leg,g.inv.left _ hx]

def timed {r : ℝ} (hr : r = τ E) : Excursion.TimedFlight r where
  W := g.W
  v := g.flight
  x := g.H ∘ X
  inside t ht := by
    have hx := w.inside (hr ▸ ht)
    have hv := Ioo_subset_Icc_self hx
    exact ⟨g.zero.symm.trans_lt (g.inc (left_mem_Icc.mpr w.bound.1.le) hv hx.1),
      g.inc hv (right_mem_Icc.mpr w.bound.1.le) hx.2⟩
  endpoint := by rw [Function.comp_apply,hr,w.endpoint,g.zero]
  cont := by rw [hr]; exact g.cont.comp w.cont w.closed
  time t ht := by
    rw [Function.comp_apply,g.elapsed (w.closed (hr ▸ ht)),w.inv t (hr ▸ ht),hr]
  gain t ht := by
    have hx := w.closed (hr ▸ ht)
    rw [Function.comp_apply,g.n_eq hx,g.p_eq hx]
    exact w.speeds _ (hr ▸ ht)
  cut := g.cut
  span := by rw [g.duration,hr]; linarith only [w.time]

theorem ratio_eq {r t : ℝ} (hr : r = τ E) (ht : t ∈ Ioc 0 r) :
    (g.timed hr).z t = ratio v.f v.g (E,X t) := by
  have hx := w.closed (hr ▸ ht)
  simp only [Excursion.TimedFlight.z,Excursion.TimedFlight.sum,Excursion.TimedFlight.p,
    Excursion.TimedFlight.n,timed,Function.comp_apply,g.p_eq hx,g.n_eq hx,ratio,z]

theorem launch {r : ℝ} (hr : r = τ E) :
    (g.timed hr).p r = Real.sqrt (2*E) ∧ (g.timed hr).n r = Real.sqrt (2*M E) := by
  have hx : 0 ∈ Icc 0 w.c := left_mem_Icc.mpr w.bound.1.le
  have h₁ : v.f (E,0) = E := v.initial.eq_of_nhds
  have h₂ : v.g (E,0) = M E := v.final.eq_of_nhds
  simp only [Excursion.TimedFlight.p,Excursion.TimedFlight.n,timed,Function.comp_apply,
    hr,w.endpoint,g.p_eq hx,g.n_eq hx,speed,h₁,h₂,and_self]

end Height
end Window
end
end FourCycles.Response
