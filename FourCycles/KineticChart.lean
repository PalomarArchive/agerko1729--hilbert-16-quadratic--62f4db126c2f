module

public import FourCycles.TurnExpansion
public import FourCycles.ChartEnergy
public import FourCycles.DoubleGraph

@[expose] public section

/-!
# Excursion response in the quadratic chart

The independent row variable is signed displacement from a section.
Keeping the physical row in place of the folded height makes both
coefficients of the kinetic equation analytic even at a damping zero.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section

/-- Mechanical coordinates on one side of an intermediate section.
The sign of k specifies the outgoing velocity. -/
structure Side (c : Perko.Chart) where
  m : ℝ
  k : ℝ
  nz : k ≠ 0
  e : ℝ
  unit : e^2 = 1

namespace Side

variable {c : Perko.Chart} (s : Side c)

def x (z : Plane) := s.e * (z.2 - s.m)
def y (x : ℝ) := s.m + s.e * x
def weight (r : ℝ) := s.k * Real.exp (-c.q * Real.log r)
def v (z : Plane) := s.weight z.2 * (z.1 + c.g / z.2)
def a (x : ℝ) := -s.e * s.weight (s.y x) * c.damping (s.y x) / s.y x
def b (x : ℝ) := s.e * s.weight (s.y x)^2 * c.R (s.y x) / s.y x

theorem weight_ne (r : ℝ) : s.weight r ≠ 0 := mul_ne_zero s.nz (Real.exp_ne_zero _)

theorem yx (z : Plane) : s.y (s.x z) = z.2 := by
  unfold x y
  linear_combination (z.2-s.m)*s.unit

theorem xy {z : Plane} {t : ℝ} (he : z.2 = s.y t) : s.x z = t := by
  unfold x
  rw [he, y]
  linear_combination t*s.unit

theorem smooth_x (p : Plane) : ContDiffAt ℝ ω s.x p := by unfold x; fun_prop

theorem smooth_v {z : Plane} (h : 0 < z.2) : ContDiffAt ℝ ω s.v z := by
  have h' := h.ne'
  unfold v weight
  fun_prop (disch := assumption)

theorem smooth_a {x : ℝ} (h : 0 < s.y x) : ContDiffAt ℝ ω s.a x := by
  have h' := h.ne'
  unfold a weight Perko.Chart.damping y at *
  fun_prop (disch := assumption)

theorem smooth_b {x : ℝ} (h : 0 < s.y x) : ContDiffAt ℝ ω s.b x := by
  have h' := h.ne'
  unfold b weight Perko.Chart.R Poly.eval y at *
  fun_prop (disch := assumption)

/-- The full signed kinetic system in physical time. -/
theorem ode {z : ℝ → Plane} {t : ℝ} (h : HasDerivAt z (c.field.eval (z t)) t)
    (hpos : 0 < (z t).2) :
    HasDerivAt (s.x ∘ z) (s.e * (z t).2 * s.v (z t) / s.weight (z t).2) t ∧
    HasDerivAt (s.v ∘ z) (c.damping (z t).2 * s.v (z t) + s.weight (z t).2 * c.R (z t).2) t := by
  let u := fun t => (z t).1 + c.g / (z t).2
  have hn := hpos.ne'
  have hw := s.weight_ne (z t).2
  have hy : HasDerivAt (fun t => (z t).2) ((z t).2 * u t) t := by
    have ht : HasDerivAt (fun t => (z t).2) (c.field.eval (z t)).2 t := h.snd
    apply ht.congr_deriv
    dsimp [u, Field.eval, Perko.Chart.field, Poly.eval]
    field_simp
    ring
  have hu : HasDerivAt u (c.q*(u t)^2 + c.damping (z t).2 * u t + c.R (z t).2) t := by
    have ht : HasDerivAt (fun t => (z t).1) (c.field.eval (z t)).1 t := h.fst
    apply (ht.add ((hasDerivAt_const t c.g).fun_div hy hn)).congr_deriv
    dsimp [u, Field.eval, Perko.Chart.field, Perko.Chart.damping, Perko.Chart.R, Poly.eval]
    field_simp
    ring
  constructor
  · apply ((hy.sub_const s.m).const_mul s.e).congr_deriv
    change _ = s.e * (z t).2 * (s.weight (z t).2 * u t) / s.weight (z t).2
    field_simp
  · apply (((((hy.log hn).const_mul (-c.q)).exp.const_mul s.k).mul hu)).congr_deriv
    rw [mul_div_cancel_left₀ _ hn]
    unfold v weight u
    ring

theorem kinetic {p : Plane → Plane} {q : Plane} (hc : ContDiffAt ℝ ω p q)
    (hpos : 0 < (p q).2)
    (hd : ∀ᶠ w in 𝓝 q, HasDerivAt (fun t => p (w.1,t)) (c.field.eval (p w)) w.2) :
    Kinetic (s.x ∘ p) (s.v ∘ p) s.a s.b q := by
  have hX := (s.smooth_x (p q)).comp q hc
  have hV := (s.smooth_v hpos).comp q hc
  refine ⟨hX, hV, ?_⟩
  filter_upwards [hd,hX.eventually (by simp),hV.eventually (by simp),
    hc.snd.continuousAt.eventually_const_lt hpos] with w hw h₁ h₂ hh
  obtain ⟨hx,hv⟩ := s.ode hw hh
  have hU : ContDiffAt ℝ ω (energy (s.v ∘ p)) w := (h₂.pow 2).div_const 2
  rw [(derivative_DX hU).unique ((hv.pow 2).div_const 2), (derivative_DX h₁).unique hx]
  simp only [Function.comp_apply, a, b, s.yx, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hn := hh.ne'
  have hn' := s.weight_ne (p w).2
  field_simp
  rw [s.unit]
  ring

/-- At rest the horizontal field controls both velocity and the
second derivative of the position. -/
theorem turn {p : Plane → Plane} {q : Plane} (hc : ContDiffAt ℝ ω p q)
    (hpos : 0 < (p q).2)
    (hd : ∀ᶠ w in 𝓝 q, HasDerivAt (fun t => p (w.1,t)) (c.field.eval (p w)) w.2)
    (hv : s.v (p q) = 0) (hR : s.e * c.R (p q).2 < 0) :
    DX (s.x ∘ p) q = 0 ∧ iteratedDeriv 2 (fun t => s.x (p (q.1,t))) q.2 < 0 ∧
    DX (s.v ∘ p) q ≠ 0 := by
  have h := s.kinetic hc hpos hd
  have ho := s.ode hd.self_of_nhds hpos
  rw [hv, mul_zero, zero_div, mul_zero, zero_add] at ho
  refine ⟨(derivative_DX h.position).unique ho.1, ?_, ?_⟩
  · let z := fun t => p (q.1,t)
    have hc' : ContinuousAt z q.2 := hd.self_of_nhds.continuousAt
    have he : deriv (fun t => s.x (z t)) =ᶠ[𝓝 q.2]
        fun t => s.e * (z t).2 * s.v (z t) / s.weight (z t).2 := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hd,
        hc'.snd.eventually_const_lt hpos] with t ht hp
      exact (s.ode ht hp).1.deriv
    have hy : HasDerivAt (fun t => (p (q.1,t)).2) (c.field.eval (p q)).2 q.2 := hd.self_of_nhds.snd
    have hw := (((hy.log hpos.ne').const_mul (-c.q)).exp.const_mul s.k)
    have hdd := (((hy.const_mul s.e).mul ho.2).fun_div hw (s.weight_ne _)).congr_of_eventuallyEq he
    have ha : iteratedDeriv 2 (fun t => s.x (p (q.1,t))) q.2 = s.e * c.R (p q).2 * (p q).2 := by
      rw [iteratedDeriv_succ' (n := 1), iteratedDeriv_one, hdd.deriv]
      simp only [Pi.mul_apply, Function.comp_apply, hv, mul_zero, zero_add, zero_mul, sub_zero]
      have hn := s.weight_ne (p q).2
      have hnk := s.nz
      unfold weight
      field_simp
    rw [ha]
    exact mul_neg_of_neg_of_pos hR hpos
  · rw [(derivative_DX h.velocity).unique ho.2]
    exact mul_ne_zero (s.weight_ne _) (right_ne_zero_of_mul hR.ne)

/-- Reference geometry of a single excursion measured in chart time. -/
structure Excursion (z : ℝ → Plane) (d : ℝ) (test : ℝ → Prop := fun a => 0 < a) where
  h : ℝ
  pos : 0 < h
  high : ∀ x ∈ Icc 0 h, 0 < s.y x
  damping : ∀ x ∈ Ioc 0 h, test (s.a x)
  restoring : s.e * c.R (s.y h) < 0
  out : ℝ → ℝ
  ret : ℝ → ℝ
  co : Continuous out
  cr : Continuous ret
  out_zero : out 0 = 0
  ret_zero : ret 0 = d
  ob : MapsTo out (Icc 0 h) (uIcc 0 d)
  rb : MapsTo ret (Icc 0 h) (uIcc 0 d)
  oy : ∀ x ∈ Icc 0 h, (z (out x)).2 = s.y x
  ry : ∀ x ∈ Icc 0 h, (z (ret x)).2 = s.y x
  ov : ∀ x ∈ Ico 0 h, 0 < s.v (z (out x))
  rv : ∀ x ∈ Ico 0 h, s.v (z (ret x)) < 0
  meet : out h = ret h
  rest : s.v (z (out h)) = 0

/-- A physical family near the reference arc. The terminal time is
signed in chart time. -/
structure Bundle (M : ℝ → ℝ) (E : ℝ) (z : ℝ → Plane) (d : ℝ) where
  p : Plane → Plane
  event : ℝ → ℝ
  center : event E = d
  cont : ContinuousAt event E
  ref : ∀ t ∈ uIcc 0 d, p (E,t) = z t
  smooth : ∀ t ∈ uIcc 0 d, ContDiffAt ℝ ω p (E,t)
  ode : ∀ t ∈ uIcc 0 d, ∀ᶠ w in 𝓝 (E,t),
    HasDerivAt (fun r => p (w.1,r)) (c.field.eval (p w)) w.2
  launch : ∀ᶠ u in 𝓝 E, s.x (p (u,0)) = 0 ∧ s.v (p (u,0))^2/2 = u
  landing : ∀ᶠ u in 𝓝 E, s.x (p (u,event u)) = 0 ∧ s.v (p (u,event u))^2/2 = M u

variable {s} {M τ : ℝ → ℝ} {E d : ℝ} {z : ℝ → Plane}
  (w : s.Excursion z d) (v : s.Bundle M E z d)

namespace Bundle

def Y := s.x ∘ v.p
def V := s.v ∘ v.p

theorem regular {t : ℝ} (ht : t ∈ uIcc 0 d)
    (hy : 0 < (z t).2) (hv : s.v (z t) ≠ 0) : DX v.Y (E,t) ≠ 0 := by
  have hn : s.e ≠ 0 := by intro he; have := s.unit; simp [he] at this
  rw [← v.ref _ ht] at hy hv
  have hk := s.kinetic (v.smooth _ ht) hy (v.ode _ ht)
  have ho := s.ode (v.ode _ ht).self_of_nhds hy
  rw [Y, (derivative_DX hk.position).unique ho.1]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hn hy.ne') hv) (s.weight_ne _)

def traversal {test : ℝ → Prop} (w : s.Excursion z d test) (hc : ContDiffAt ℝ 2 τ E)
    (hm : deriv M =ᶠ[𝓝 E] fun x => Real.exp (-τ x)) : Traversal M τ E test := by
  have hout (x : ℝ) (hx : x ∈ Icc 0 w.h) : 0 < (z (w.out x)).2 := by
    rw [w.oy x hx]; exact w.high x hx
  have hret (x : ℝ) (hx : x ∈ Icc 0 w.h) : 0 < (z (w.ret x)).2 := by
    rw [w.ry x hx]; exact w.high x hx
  have ko (x : ℝ) (hx : x ∈ Icc 0 w.h) : Kinetic v.Y v.V s.a s.b (E,w.out x) := by
    have ht := w.ob hx
    exact s.kinetic (v.smooth _ ht) (by rw [v.ref _ ht]; exact hout x hx) (v.ode _ ht)
  have kr (x : ℝ) (hx : x ∈ Icc 0 w.h) : Kinetic v.Y v.V s.a s.b (E,w.ret x) := by
    have ht := w.rb hx
    exact s.kinetic (v.smooth _ ht) (by rw [v.ref _ ht]; exact hret x hx) (v.ode _ ht)
  have yo (x : ℝ) (hx : x ∈ Icc 0 w.h) : v.Y (E,w.out x) = x := by
    rw [Y, Function.comp_apply, v.ref _ (w.ob hx)]; exact s.xy (w.oy x hx)
  have yr (x : ℝ) (hx : x ∈ Icc 0 w.h) : v.Y (E,w.ret x) = x := by
    rw [Y, Function.comp_apply, v.ref _ (w.rb hx)]; exact s.xy (w.ry x hx)
  have vo (x : ℝ) (hx : x ∈ Ico 0 w.h) : 0 < v.V (E,w.out x) ∧ DX v.Y (E,w.out x) ≠ 0 := by
    have ht := w.ob (Ico_subset_Icc_self hx)
    rw [V,Function.comp_apply,v.ref _ ht]
    exact ⟨w.ov x hx, v.regular ht (hout x (Ico_subset_Icc_self hx)) (w.ov x hx).ne'⟩
  have vr (x : ℝ) (hx : x ∈ Ico 0 w.h) : v.V (E,w.ret x) < 0 ∧ DX v.Y (E,w.ret x) ≠ 0 := by
    have ht := w.rb (Ico_subset_Icc_self hx)
    rw [V, Function.comp_apply, v.ref _ ht]
    exact ⟨w.rv x hx, v.regular ht (hret x (Ico_subset_Icc_self hx)) (w.rv x hx).ne⟩
  have h₀ := left_mem_Icc.mpr w.pos.le
  have h₀' := left_mem_Ico.mpr w.pos
  exact {
    Y := v.Y, V := v.V, a := s.a, b := s.b, h := w.h, pos := w.pos
    damping := w.damping, ca := fun _ hx => s.smooth_a (w.high _ hx)
    cb := fun _ hx => s.smooth_b (w.high _ hx)
    out := w.out, ret := w.ret, co := fun _ _ => w.co.continuousAt, cr := fun _ _ => w.cr.continuousAt
    ko := ko, kr := kr, yo := yo, yr := yr, vo := vo, vr := vr, turn := w.meet
    rest := by rw [V, Function.comp_apply, v.ref _ (w.ob (right_mem_Icc.mpr w.pos.le)), w.rest]
    initial := atRow_event (τ := fun _ => 0) (ko _ h₀).position (yo _ h₀) (vo _ h₀').2
      w.co.continuousAt continuousAt_const w.out_zero.symm v.launch
    final := atRow_event (kr _ h₀).position (yr _ h₀) (vr _ h₀').2 w.cr.continuousAt
      v.cont (v.center.trans w.ret_zero.symm) v.landing
    duration := hc, multiplier := hm }

def arc (hc : ContDiffAt ℝ 2 τ E) (hm : deriv M =ᶠ[𝓝 E] fun x => Real.exp (-τ x)) : Cubic.Arc M E := by
  have hh := right_mem_Icc.mpr w.pos.le
  have ht := w.ob hh
  have hy : (v.p (E,w.out w.h)).2 = s.y w.h := by rw [v.ref _ ht, w.oy _ hh]
  have hp : 0 < (v.p (E,w.out w.h)).2 := by rw [hy]; exact w.high _ hh
  have h := s.turn (v.smooth _ ht) hp (v.ode _ ht)
    (by rw [v.ref _ ht,w.rest]) (by rw [hy]; exact w.restoring)
  exact (v.traversal w hc hm).arc h.1 h.2.1 h.2.2

end Bundle

open Return
variable {F : Field} {l : EnergyLine F} (a : Conjugacy F c.field) {H B : ℝ}

/-- Normalization on the whole signed line, independent of which
side the excursion uses. -/
def normalized (s : Side c) (a : Conjugacy F c.field) (l : EnergyLine F) : Prop :=
  ∀ r, (a.map (l.point r)).2 = s.m ∧ s.v (a.map (l.point r)) = r

theorem normalization (ha : normalized s a l) {r x : ℝ} (hr : r^2=1) (hx : 0 ≤ x) :
    s.x (a.map (l.side r x)) = 0 ∧ s.v (a.map (l.side r x))^2/2 = x := by
  have h := ha (r * Real.sqrt (2*x))
  unfold EnergyLine.side
  constructor
  · unfold Side.x
    rw [h.1, sub_self, mul_zero]
  · rw [h.2, mul_pow,hr,one_mul,Real.sq_sqrt (by positivity)]
    ring

theorem scaled {t d k : ℝ} (ht : t ∈ uIcc 0 d) : k*t ∈ uIcc 0 (k*d) := by
  rcases le_total 0 k with h | h
  · have hm : Monotone (fun t : ℝ => k*t) := fun _ _ h' => mul_le_mul_of_nonneg_left h' h
    simpa only [mul_zero] using hm.mapsTo_uIcc ht
  · have hm : Antitone (fun t : ℝ => k*t) := fun _ _ h' => mul_le_mul_of_nonpos_left h' h
    simpa only [mul_zero] using hm.mapsTo_uIcc ht

/-- Conjugate the signed physical passage, keeping its energy labels
and measured terminal map. No assumption on the sign of time scaling
is needed. -/
def bundle (ha : normalized s a l) (hc : ContDiff ℝ ω a.map)
    (t : EnergyArc l E H B) (hE : 0 < E) (hH : 0 < H)
    (hz : c.field.Solution z) (h₀ : z 0 = a.map (l.side 1 E)) (hd : a.scale*d = B) :
    s.Bundle t.M E z d := by
  let i := fun w : Plane => (w.1,a.scale*w.2)
  let p := fun w => a.map (t.flow (i w))
  have hi : ContDiff ℝ ω i := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hi' (r : ℝ) (hr : r ∈ uIcc 0 d) : a.scale*r ∈ Ioo t.lo t.hi := by
    apply ordConnected_Ioo.uIcc_subset t.zero t.stop
    rw [← hd]
    exact scaled hr
  have hp (r : ℝ) (hr : r ∈ uIcc 0 d) : ContDiffAt ℝ ω p (E,r) := by
    have h := (t.near.self_of_nhds.2 _ (hi' r hr)).1
    exact hc.contDiffAt.comp (E,r) (h.comp (E,r) hi.contDiffAt)
  have ho (r : ℝ) (hr : r ∈ uIcc 0 d) : ∀ᶠ w in 𝓝 (E,r),
      HasDerivAt (fun v => p (w.1,v)) (c.field.eval (p w)) w.2 := by
    filter_upwards [hi.continuous.continuousAt.eventually
      (prod_mem_nhds t.near (isOpen_Ioo.mem_nhds (hi' r hr)))] with w hw
    have h : HasDerivAt (fun r => t.flow (w.1,r)) (F.eval (t.flow (i w))) (a.scale*w.2) :=
      (hw.1.2 _ hw.2).2
    have hsc : HasDerivAt (fun v => a.scale*v) a.scale w.2 := by
      simpa using (hasDerivAt_id' w.2).const_mul a.scale
    have hmap := (a.df (t.flow (i w))).hasFDerivAt.comp_hasDerivAt w.2 (h.scomp w.2 hsc)
    rw [map_smul, ← a.velocity] at hmap
    exact hmap
  have href : ∀ r ∈ uIcc 0 d, p (E,r) = z r := by
    have he : p (E,0) = z 0 := by simp only [p,i,mul_zero,t.near.self_of_nhds.1,h₀]
    have hsol : ∀ r ∈ uIcc 0 d, HasDerivAt (fun t => p (E,t)) (c.field.eval (p (E,r))) r :=
      fun r hr => (ho r hr).self_of_nhds
    rcases le_total 0 d with h | h
    · rw [uIcc_of_le h] at hsol ⊢
      exact Field.segment_unique hsol (fun r _ => hz r) he
    · rw [uIcc_of_ge h] at hsol ⊢
      exact Field.segment_unique_left hsol (fun r _ => hz r) he
  refine ⟨p, fun x => t.τ x / a.scale, ?_, t.smooth_time.continuousAt.div_const _, href,hp,ho,?_,?_⟩
  · change t.τ E / a.scale = d
    rw [t.duration, ← hd, mul_div_cancel_left₀ _ a.nz]
  · filter_upwards [t.near,eventually_gt_nhds hE] with x h hx
    simp only [p,i,mul_zero,h.1]
    exact normalization a ha (by norm_num) hx.le
  · have hm : 0 < t.M E := by rwa [t.landing]
    filter_upwards [t.hit,t.smooth_map.continuousAt.eventually_const_lt hm] with x h hx
    simp only [p,i,mul_div_cancel₀ _ a.nz,h]
    exact normalization a ha (by norm_num) hx.le

/-- Build the comparison arc from the physical energy section and
reference orbit alone. -/
def passageArc (ha : normalized s a l) (hc : ContDiff ℝ ω a.map)
    (t : EnergyArc l E H B) (hE : 0 < E) (hH : 0 < H)
    (hz : c.field.Solution z) (h₀ : z 0 = a.map (l.side 1 E)) (hd : a.scale*d = B) :
    Cubic.Arc t.M E :=
  (bundle a ha hc t hE hH hz h₀ hd).arc w
    ((EnergyArc.smooth_loss t hE hH).of_le le_top) (EnergyArc.multiplier t hE hH)

end Side
end
end FourCycles.Response
