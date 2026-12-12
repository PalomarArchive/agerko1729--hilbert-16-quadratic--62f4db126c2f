module

public import FourCycles.ReturnMultiplier

@[expose] public section

/-!
# Signed local passages of quadratic fields

An analytic trajectory family continued on a neighborhood of a finite
arc gives a passage between any two regular transverse sections. The
passage tracks the chosen arc, even when it goes backwards in time.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles

noncomputable section

def Poly.negative (p : Poly) : Poly := ⟨-p.xx, -p.xy, -p.yy, -p.x, -p.y, -p.c⟩
def Field.reverse (F : Field) : Field := ⟨F.X.negative, F.Y.negative⟩

@[simp] theorem Field.eval_reverse (F : Field) (z : Plane) :
    F.reverse.eval z = -F.eval z := by
  ext <;> dsimp [Field.eval, Field.reverse, Poly.negative, Poly.eval] <;> ring

namespace Return

/-- Common open time interval of a family of physical trajectories
with starting points on a specified section. -/
structure Window (F : Field) (α : ℝ → Plane) (r T : ℝ) (n : WithTop ℕ∞) where
  flow : Plane → Plane
  lo : ℝ
  hi : ℝ
  zero : 0 ∈ Ioo lo hi
  stop : T ∈ Ioo lo hi
  near : ∀ᶠ x in 𝓝 r, flow (x, 0) = α x ∧ ∀ t ∈ Ioo lo hi,
    ContDiffAt ℝ n flow (x, t) ∧ HasDerivAt (fun s => flow (x, s)) (F.eval (flow (x, t))) t

variable {F : Field} {α β : ℝ → Plane} {r s T : ℝ} {n : WithTop ℕ∞}

private theorem forward_window (hT : 0 ≤ T) {z : ℝ → Plane} (h₀ : z 0 = α r)
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (ha : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ n α x) : Nonempty (Window F α r T n) := by
  obtain ⟨f, U, hU, δ, hδ, _, hf⟩ := F.analytic_flow hT hz
  rw [h₀] at hU
  let ψ := fun p : Plane => f (α p.1, p.2)
  refine ⟨⟨ψ, -δ, T + δ, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  filter_upwards [ha, ha.self_of_nhds.continuousAt.preimage_mem_nhds hU] with x hα hx
  refine ⟨(hf _ hx).1, ?_⟩
  intro t ht
  obtain ⟨h, hd⟩ := (hf _ hx).2 t ht
  exact ⟨h.contDiffAt.comp (x, t) ((hα.comp (x, t) contDiffAt_fst).prodMk contDiffAt_snd), hd⟩

theorem exists_window {z : ℝ → Plane} (h₀ : z 0 = α r)
    (hz : ∀ t ∈ uIcc 0 T, HasDerivAt z (F.eval (z t)) t)
    (ha : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ n α x) : Nonempty (Window F α r T n) := by
  rcases le_total 0 T with h | h
  · rw [uIcc_of_le h] at hz
    exact forward_window h h₀ hz ha
  rw [uIcc_of_ge h] at hz
  have hback : ∀ t ∈ Icc 0 (-T),
      HasDerivAt (fun s => z (-s)) (F.reverse.eval (z (-t))) t := by
    intro t ht
    have hd := (hz (-t) ⟨by linarith [ht.2], neg_nonpos.mpr ht.1⟩).scomp t (hasDerivAt_neg t)
    simpa only [neg_one_smul, Field.eval_reverse, Function.comp_def] using hd
  obtain ⟨w⟩ := forward_window (F := F.reverse) (z := fun t => z (-t))
    (neg_nonneg.mpr h) (by simpa using h₀) hback ha
  refine ⟨⟨fun p => w.flow (p.1, -p.2), -w.hi, -w.lo,
    ⟨by linarith [w.zero.2], by linarith [w.zero.1]⟩,
    ⟨by linarith [w.stop.2], by linarith [w.stop.1]⟩, ?_⟩⟩
  filter_upwards [w.near] with x hx
  refine ⟨by simpa using hx.1, ?_⟩
  intro t ht
  obtain ⟨hc, hd⟩ := hx.2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hc.comp (x, t) (contDiffAt_fst.prodMk contDiffAt_snd.neg), ?_⟩
  simpa only [neg_one_smul, Field.eval_reverse, neg_neg, Function.comp_def] using
    hd.scomp t (hasDerivAt_neg t)

/-- Uniqueness at the far end in either time orientation. -/
private theorem agree {z w : ℝ → Plane} {a b : ℝ}
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z (F.eval (z t)) t)
    (hw : ∀ t ∈ uIcc a b, HasDerivAt w (F.eval (w t)) t) (h : z a = w a) :
    z b = w b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hz hw
    exact Field.segment_unique hz hw h (right_mem_Icc.mpr hab)
  · rw [uIcc_of_ge hba] at hz hw
    exact Field.segment_unique_left hz hw h (left_mem_Icc.mpr hba)

theorem Window.agrees (w : Window F α r T n) {z : ℝ → Plane}
    (h₀ : z 0 = α r) (hz : F.Solution z) {t : ℝ} (ht : t ∈ Ioo w.lo w.hi) :
    w.flow (r, t) = z t := by
  have h := w.near.self_of_nhds
  have hs := ordConnected_Ioo.uIcc_subset w.zero ht
  exact agree (z := fun s => w.flow (r, s)) (fun s h' => (h.2 s (hs h')).2)
    (fun s _ => hz s) (h.1.trans h₀.symm)

/-- The time, terminal coordinate and trajectories of the signed passage
from `α r` to `β s`. -/
structure Transit (F : Field) (α β : ℝ → Plane) (r s T : ℝ) (n : WithTop ℕ∞)
    extends Window F α r T n where
  τ : ℝ → ℝ
  M : ℝ → ℝ
  duration : τ r = T
  landing : M r = s
  smooth_time : ContDiffAt ℝ n τ r
  smooth_map : ContDiffAt ℝ n M r
  hit : ∀ᶠ x in 𝓝 r, flow (x, τ x) = β (M x)

theorem exists_transit {z : ℝ → Plane} (hz : F.Solution z)
    (h₀ : z 0 = α r) (hT : z T = β s) (hn : n ≠ 0)
    (ha : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ n α x) (hb : ContDiffAt ℝ n β s)
    (htr : wedge (deriv β s) (F.eval (β s)) ≠ 0) : Nonempty (Transit F α β r s T n) := by
  obtain ⟨w⟩ := exists_window (T := T) h₀ (fun t _ => hz t) ha
  have he := (w.agrees h₀ hz w.stop).trans hT
  obtain ⟨hsm, hd⟩ := w.near.self_of_nhds.2 T w.stop
  obtain ⟨E, heq, hc, hhit, _⟩ := section_root hn hsm hb he hd (he.symm ▸ htr)
  exact ⟨⟨w, fun x => (E x).1, fun x => (E x).2, congrArg Prod.fst heq,
    congrArg Prod.snd heq, hc.fst, hc.snd, hhit⟩⟩

/-- Oriented transverse flux of a coordinate along a section. -/
def flux (F : Field) (α : ℝ → Plane) (r : ℝ) : ℝ := wedge (deriv α r) (F.eval (α r))

namespace Transit
variable (v : Transit F α β r s T n)

/-- The trace integral in physical time along nearby trajectories. -/
def divergence (x : ℝ) := ∫ t in 0..v.τ x, F.trace (v.flow (x, t))

theorem near_time : ∀ᶠ x in 𝓝 r, v.τ x ∈ Ioo v.lo v.hi :=
  v.smooth_time.continuousAt.eventually_mem (by rw [v.duration]; exact isOpen_Ioo.mem_nhds v.stop)

theorem near_flux (hn : 1 ≤ n) (ha : ContDiffAt ℝ 1 α r) (hb : ContDiffAt ℝ 1 β s) :
    ∀ᶠ x in 𝓝 r, deriv v.M x * flux F β (v.M x) = Real.exp (v.divergence x) * flux F α x := by
  rw [← v.landing] at hb
  filter_upwards [v.near.eventually_nhds, v.hit.eventually_nhds, v.near_time,
    ha.eventually (by simp), v.smooth_map.continuousAt.eventually (hb.eventually (by simp)),
    (v.smooth_map.of_le hn).eventually (by simp), (v.smooth_time.of_le hn).eventually (by simp)]
    with x h hhit htime hα hβ hM hτ
  have hsub := ordConnected_Ioo.uIcc_subset v.zero htime
  refine passage_flux (ψ := v.flow) (τ := v.τ)
    (fun t ht => ((h.self_of_nhds.2 t (hsub ht)).1).of_le hn) ?_
    (hα.differentiableAt one_ne_zero) (hβ.differentiableAt one_ne_zero)
    (hM.differentiableAt one_ne_zero) (hτ.differentiableAt one_ne_zero)
    (h.mono fun _ hz => hz.1) hhit
  intro t ht
  filter_upwards [prod_mem_nhds h (isOpen_Ioo.mem_nhds (hsub ht))] with q hq
  exact (hq.1.2 q.2 hq.2).2

theorem regular (hn : 1 ≤ n) (ha : ContDiffAt ℝ 1 α r) (hb : ContDiffAt ℝ 1 β s)
    (htr : flux F α r ≠ 0) : deriv v.M r ≠ 0 := by
  have h := (v.near_flux hn ha hb).self_of_nhds
  exact left_ne_zero_of_mul (h.symm ▸ mul_ne_zero (Real.exp_ne_zero _) htr)

/-- When the two energy coordinates normalize transverse flux to the same
nonzero constant, the derivative contains just the divergence factor. -/
theorem energy (hn : 1 ≤ n) (ha : ContDiffAt ℝ 1 α r) (hb : ContDiffAt ℝ 1 β s)
    {k : ℝ} (hk : k ≠ 0) (hα : ∀ᶠ x in 𝓝 r, flux F α x = k)
    (hβ : ∀ᶠ x in 𝓝 s, flux F β x = k) :
    deriv v.M =ᶠ[𝓝 r] fun x => Real.exp (v.divergence x) := by
  rw [← v.landing] at hβ
  filter_upwards [v.near_flux hn ha hb, hα, v.smooth_map.continuousAt.eventually hβ]
    with x h h₀ h₁
  rw [h₀, h₁] at h
  exact mul_right_cancel₀ hk h

end Transit

/-- A germ of arrivals in a longer trajectory family. -/
structure Track (w : Window F α r T n) (β : ℝ → Plane) (s a : ℝ)
    (time coord : ℝ → ℝ) : Prop where
  within : a ∈ Ioo w.lo w.hi
  clock : time r = a
  at_base : coord r = s
  time_cont : ContinuousAt time r
  coord_cont : ContinuousAt coord r
  arrived : ∀ᶠ x in 𝓝 r, w.flow (x, time x) = β (coord x)

namespace Track

variable {w : Window F α r T n} {a b : ℝ} {time coord : ℝ → ℝ}

theorem initial (w : Window F α r T n) : Track w α r 0 (fun _ => 0) id :=
  ⟨w.zero, rfl, rfl, continuousAt_const, continuousAt_id, w.near.mono fun _ h => h.1⟩

theorem step {γ : ℝ → Plane} {v L : ℝ} {k : WithTop ℕ∞}
    (h : Track w β s a time coord) (g : Transit F β γ s v L k)
    (hb : a + L ∈ Ioo w.lo w.hi) :
    Track w γ v (a + L) (fun x => time x + g.τ (coord x)) (g.M ∘ coord) := by
  have ht : ContinuousAt (fun x => time x + g.τ (coord x)) r :=
    h.time_cont.add (g.smooth_time.continuousAt.comp_of_eq h.coord_cont h.at_base)
  have hc := g.smooth_map.continuousAt.comp_of_eq h.coord_cont h.at_base
  have hlim : Tendsto coord (𝓝 r) (𝓝 s) := h.at_base ▸ h.coord_cont.tendsto
  have he : time r + g.τ (coord r) = a + L := by rw [h.clock, h.at_base, g.duration]
  have he' : (g.M ∘ coord) r = v := by rw [Function.comp_apply, h.at_base, g.landing]
  refine ⟨hb, he, he', ht, hc, ?_⟩
  filter_upwards [h.arrived, w.near, hlim.eventually g.near, hlim.eventually g.hit,
    hlim.eventually g.near_time, h.time_cont.eventually_mem (isOpen_Ioo.mem_nhds (h.clock.symm ▸ h.within)),
    ht.eventually_mem (isOpen_Ioo.mem_nhds (he.symm ▸ hb))] with x hstart hw hg hhit htime hA hB
  let c := coord x
  let t := time x
  let u := g.τ c
  have hwin : ∀ s ∈ uIcc 0 u, t + s ∈ Ioo w.lo w.hi := by
    intro s hs
    apply ordConnected_Ioo.uIcc_subset hA hB
    rw [mem_uIcc] at hs ⊢
    change t ≤ t + s ∧ t + s ≤ t + u ∨ t + u ≤ t + s ∧ t + s ≤ t
    rcases hs with h | h
    · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz : ∀ s ∈ uIcc 0 u, HasDerivAt (fun s => w.flow (x, t + s)) (F.eval (w.flow (x, t + s))) s := by
    intro s hs
    simpa only [one_smul, Function.comp_def] using
      ((hw.2 _ (hwin s hs)).2.scomp s ((hasDerivAt_id' s).const_add t))
  have hw' : ∀ s ∈ uIcc 0 u, HasDerivAt (fun s => g.flow (c, s)) (F.eval (g.flow (c, s))) s :=
    fun s hs => (hg.2 s (ordConnected_Ioo.uIcc_subset g.zero htime hs)).2
  have h0 : w.flow (x, t + 0) = g.flow (c, 0) := by rw [add_zero]; exact hstart.trans hg.1.symm
  exact (agree hz hw' h0).trans hhit

theorem unique {time' coord' : ℝ → ℝ} (h : Track w β s a time coord)
    (h' : Track w β s a time' coord') (hn : 1 ≤ n)
    (hb : ContDiffAt ℝ 1 β s) (hs : flux F β s ≠ 0) : coord =ᶠ[𝓝 r] coord' := by
  have hh := h.arrived.self_of_nhds
  rw [h.clock, h.at_base] at hh
  have hd := w.near.self_of_nhds.2 a h.within
  have htr : wedge (deriv β s) (F.eval (w.flow (r, a))) ≠ 0 := by rw [hh]; exact hs
  obtain ⟨E, _, _, _, he⟩ := section_root one_ne_zero (hd.1.of_le hn) hb hh hd.2 htr
  have same (t c : ℝ → ℝ) (hk : Track w β s a t c) : c =ᶠ[𝓝 r] fun x => (E x).2 := by
    have hnear : Tendsto (fun x => (x, t x, c x)) (𝓝 r) (𝓝 (r, a, s)) := by
      simpa only [hk.clock, hk.at_base, id_eq] using
        (continuousAt_id.prodMk (hk.time_cont.prodMk hk.coord_cont)).tendsto
    filter_upwards [hk.arrived, hnear.eventually he] with x hx huniq
    exact congrArg Prod.snd (huniq.mp hx).symm
  exact (same _ _ h).trans (same _ _ h').symm

end Track

/-- A minimal period remains minimal after shifting the initial point. -/
theorem no_repeat (L : Loop F) (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0)
    (s t : ℝ) (ht : t ∈ Ioo 0 L.T) : L.z (t+s) ≠ L.z s := by
  intro h
  have he := (L.ode.shift t).unique L.ode (a := s) (by rw [add_comm]; exact h)
  exact hno _ ht (by simpa using congrFun he 0)

/-- The forward and backward passages from one marked crossing to the
other are related by the given physical return. The section change has a
nonzero derivative. In particular the passage identity holds on a
neighborhood even at a higher-order neutral contact. -/
theorem transit_identity_at {P : ℝ → ℝ} (L : Loop F)
    (hP : ReturnAt F (range L.z) P r) {σ : ℝ → Plane} {l u : ℝ}
    (hr : r ∈ Ioo l u) (hm : σ r ∈ range L.z) (hc : ContDiffOn ℝ 3 σ (Ioo l u))
    (htr : flux F σ r ≠ 0)
    (hhit : ∀ᶠ x in 𝓝 r, P x ∈ Ioo l u ∧ F.FirstHit (σ '' Ioo l u) (σ x) (σ (P x)))
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0)
    {a B E H : ℝ} (hB : B ∈ Ioo 0 L.T) (hα : L.z a = α E)
    (ha : ContDiffAt ℝ 3 α E) (hb : ContDiffAt ℝ 1 β H)
    (ha' : flux F α E ≠ 0) (hb' : flux F β H ≠ 0)
    (i : Transit F α β E H B n) (o : Transit F α β E H (B-L.T) n) :
    ∃ χ : ℝ → ℝ, χ r = E ∧ ContDiffAt ℝ 3 χ r ∧ deriv χ r ≠ 0 ∧
      (0 < flux F σ r → 0 < flux F α E → 0 < deriv χ r) ∧
      i.M ∘ χ =ᶠ[𝓝 r] (o.M ∘ χ) ∘ P := by
  rw [← L.per.image_Ioc L.pos (a-L.T), sub_add_cancel] at hm
  obtain ⟨s, hs, hsr⟩ := hm
  let A := a - s
  have hA : A ∈ Icc 0 L.T := ⟨sub_nonneg.mpr hs.2, by unfold A; linarith [hs.1]⟩
  let z := fun t => L.z (t+s)
  have hz : F.Solution z := L.ode.shift s
  have hz₀ : z 0 = σ r := by simp [z, hsr]
  have hzT : z L.T = σ r := by unfold z; rw [add_comm, L.per, hsr]
  have hzA : z A = α E := by unfold z A; rw [sub_add_cancel, hα]
  have hc' := hc.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hnear : ∀ᶠ x in 𝓝 r, ContDiffAt ℝ 3 σ x := hc'.eventually (by simp)
  obtain ⟨w⟩ := exists_window (T := 2*L.T) hz₀ (fun t _ => hz t) hnear
  obtain ⟨x⟩ := exists_transit hz hz₀ hzA (by norm_num) hnear ha ha'
  have hwin (t : ℝ) (ht : t ∈ Icc 0 (2*L.T)) : t ∈ Ioo w.lo w.hi :=
    ⟨w.zero.1.trans_le ht.1, ht.2.trans_lt w.stop.2⟩
  have hmid : L.T ∈ Ioo w.lo w.hi := hwin _ ⟨L.pos.le, by linarith [L.pos]⟩
  have hs' (t : ℝ) (ht : t ∈ Icc 0 L.T) : t ∈ Ioo w.lo w.hi :=
    ⟨w.zero.1.trans_le ht.1, ht.2.trans_lt hmid.2⟩
  let δ := min (-w.lo) (w.hi - L.T)
  have hδ : 0 < δ := lt_min (neg_pos.mpr w.zero.1) (sub_pos.mpr hmid.2)
  have hwin' : Ioo (-δ) (L.T + δ) ⊆ Ioo w.lo w.hi := by
    have h₁ : δ ≤ -w.lo := min_le_left _ _
    have h₂ : δ ≤ w.hi - L.T := min_le_right _ _
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hw : ∀ t ∈ Ioo 0 L.T, w.flow (r, t) ≠ σ r := by
    intro t ht
    rw [w.agrees hz₀ hz (hs' _ (Ioo_subset_Icc_self ht)), ← hsr]
    exact no_repeat L hno s t ht
  obtain ⟨τ, ht, htc, harr, _⟩ := time_germ (by norm_num) hr L.pos hδ hc' hP.smooth.continuousAt
    hP.fixed htr (hhit.mono fun _ h => h.2) (w.near.mono fun _ h => h.1)
    ((w.agrees hz₀ hz hmid).trans hzT) hw (fun t h => (w.near.self_of_nhds.2 t (hs' t h)).1)
    (w.near.mono fun _ h t hh => (h.2 t (hwin' hh)).2)
  have trackP : Track w σ r L.T τ P :=
    ⟨hmid, ht, hP.fixed, htc.continuousAt, hP.smooth.continuousAt, harr⟩
  have hA' : 0 + A ∈ Ioo w.lo w.hi := by rw [zero_add]; exact hs' _ hA
  have hAB : 0 + A + B ∈ Ioo w.lo w.hi :=
    hwin _ ⟨by linarith [hA.1, hB.1], by linarith [hA.2, hB.2]⟩
  have hTA : L.T + A ∈ Ioo w.lo w.hi :=
    hwin _ ⟨by linarith [hA.1, L.pos], by linarith [hA.2]⟩
  have he : L.T + A + (B-L.T) = 0 + A + B := by ring
  have hI := ((Track.initial w).step x hA').step i hAB
  have hO := (trackP.step x hTA).step o (he.symm ▸ hAB)
  rw [he] at hO
  refine ⟨x.M, x.landing, x.smooth_map,
    x.regular (by norm_num) (hc'.of_le (by norm_num)) (ha.of_le (by norm_num)) htr, ?_, hI.unique hO (by norm_num) hb hb'⟩
  intro hs ha'
  have hh := (x.near_flux (by norm_num) (hc'.of_le (by norm_num)) (ha.of_le (by norm_num))).self_of_nhds
  rw [x.landing] at hh
  exact pos_of_mul_pos_left (hh.symm ▸ mul_pos (Real.exp_pos _) hs) ha'.le

/-- Change between unspecified, possibly oppositely oriented sections. -/
theorem transit_identity {P : ℝ → ℝ} (L : Loop F)
    (hP : ReturnAt F (range L.z) P r)
    (hno : ∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0)
    {a B E H : ℝ} (hB : B ∈ Ioo 0 L.T) (hα : L.z a = α E)
    (ha : ContDiffAt ℝ 3 α E) (hb : ContDiffAt ℝ 1 β H)
    (ha' : flux F α E ≠ 0) (hb' : flux F β H ≠ 0)
    (i : Transit F α β E H B n) (o : Transit F α β E H (B-L.T) n) :
    ∃ χ : ℝ → ℝ, χ r = E ∧ ContDiffAt ℝ 3 χ r ∧ deriv χ r ≠ 0 ∧
      i.M ∘ χ =ᶠ[𝓝 r] (o.M ∘ χ) ∘ P := by
  obtain ⟨σ, l, u, hr, hm, hc, _, htr, hhit⟩ := hP.chart
  obtain ⟨χ, h, h₁, h₂, _, h₃⟩ := transit_identity_at L hP hr hm hc htr hhit hno hB hα ha hb ha' hb' i o
  exact ⟨χ,h,h₁,h₂,h₃⟩

end Return
end
end FourCycles
