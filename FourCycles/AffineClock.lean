module

public import FourCycles.AffineStrict
public import FourCycles.SlideAdvance
public import FourCycles.SlideTangent

@[expose] public section

/-! # Comparing energy trajectories with an affine clock -/

namespace FourCycles.Slide
open Set Filter Response.Order Cubic.Ordinary
open scoped Topology
noncomputable section

structure AffineClock (w : Clock) (μ : ℝ) : Prop where
  unit : ∀ t > 0, Unit w t
  analytic : ∀ t > 0, AnalyticAt ℝ w.z t
  measure : ∀ t > 0, ∃ (g : Graph) (a : ℝ) (v : Sample g a t), Line v.wave μ ∧
    w.z t=v.wave.z t ∧ w.u t=v.wave.T t ∧ w.h t=v.arc.G t

variable {w : Clock} {μ γ K d t a : ℝ} {g : Graph} {q : Profile t}

theorem Panel.affine {v : ℝ → Path} {h s : ℝ} {I : Set ℝ} (p : Panel v I h) (hs : s ∈ I)
    (ho : ∀ x ∈ Ioo 0 h, ∀ t, t=(v s).t x → ∃ (e : Graph) (y : ℝ) (j : Sample e y t),
      Line j.wave μ ∧ (v s).z x=j.wave.z t ∧ (v s).u x=j.wave.T t ∧ (v s).g x=j.arc.G t) :
    AffineClock (target (v s) h) μ := by
  refine ⟨fun _ ht => p.unit hs ht,fun _ ht => (p.profile hs ht).slice hs,?_⟩
  intro t ht
  exact ho _ ((p.ok s hs).in_range ht) t ((p.ok s hs).right ht).symm

def regularEnd (q : Profile t) (μ : ℝ) : Prop :=
  (∀ᶠ x in 𝓝[<] t, q.W (q.U x) ≤ 0) ∨
    (ContinuousAt q.W 0 ∧ ContinuousAt q.S 0 ∧ μ < q.S 0)

theorem line_fast {p : Profile t} (e : Line p μ) (hg : μ ≤ γ)
    (u : Interior q.toWave γ K d) (hr : 0 < t) (hz : q.z t=p.z t) (hT : p.T t ≤ q.T t)
    (hs : regularEnd q μ) : fast q (Cubic.Closure.Motion.velocity (t,p.z t,p.T t)) := by
  rcases hs with h|⟨ha,hb,hc⟩
  · exact e.fast_of_force hr hz h
  exact e.smooth_fast hg u hr hz hT ha hb hc

namespace AffineClock
variable (h : AffineClock w μ)
include h

theorem matched (v : Sample g a t) (hg : μ ≤ γ) (hi : Interior v.wave.toWave γ K d)
    (he : excess v.wave μ) (hs : regularEnd v.wave μ)
    (hz : g.path.z a=w.z t) (hu : g.path.u a=w.u t) : g.path.g a<w.h t := by
  have hr := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,eg⟩ := h.measure t hr
  obtain ⟨iz,iu,ig⟩ := v.readings
  have h₁ := iz.symm.trans (hz.trans ez)
  have h₂ := iu.symm.trans (hu.trans eu)
  rw [ig,eg]
  exact affine_matched j.actual v.actual hl hi hg he h₁ h₂ (line_fast hl hg hi hr h₁ h₂.ge hs)

theorem faster (v : Sample g a t) (hg : μ ≤ γ) (hi : Interior v.wave.toWave γ K d)
    (hs : regularEnd v.wave μ) (hz : g.path.z a=w.z t) (hu : w.u t ≤ g.path.u a) :
    fast v.wave (A t (w.z t)/w.u t) := by
  have hr := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,eg⟩ := h.measure t hr
  obtain ⟨iz,iu,ig⟩ := v.readings
  have h₁ := iz.symm.trans (hz.trans ez)
  have h₂ := eu.symm.le.trans (hu.trans_eq iu)
  rw [ez,eu,←hl.speed ⟨hr,le_rfl⟩,mul_div_cancel_right₀ _ (hl.positive ⟨hr,le_rfl⟩).ne']
  exact line_fast hl hg hi hr h₁ h₂ hs

theorem slower (ht : 0 < t) : A t (w.z t)/w.u t < (1-w.z t^2)/2 := by
  obtain ⟨e,y,j,hl,ez,eu,eg⟩ := h.measure t ht
  rw [ez,eu,←hl.speed ⟨ht,le_rfl⟩,mul_div_cancel_right₀ _ (hl.positive ⟨ht,le_rfl⟩).ne']
  exact hl.slower ht

theorem high (v : Sample g a t) (hi : ∀ u ∈ Ioo 0 t, μ ≤ v.wave.input u)
    (he : ∃ u ∈ Ioo 0 t, μ < v.wave.input u) : 0 < gap g.path w a := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,_⟩ := h.measure t ht
  rw [gap,v.time,v.readings.1,ez,sub_pos]
  obtain ⟨u,hu,hv⟩ := he
  exact j.wave.toCurve.strong_forward v.wave.toCurve le_rfl ⟨ht,le_rfl⟩ (by simp)
    (fun s hs => (hl.fixed s hs).le.trans (hi s hs)) ⟨u,hu,((hl.fixed u hu).trans_lt hv).ne⟩

theorem slope (v : Sample g a t) (hz : gap g.path w a=0) :
    ∃ b, 0 < b ∧ deriv (gap g.path w) a=b*(w.u t-v.wave.T t) := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  have hv := v.motion.self_of_nhds
  have hk := h.unit t ht
  have hd := neutral hv (v.time.symm ▸ hk) hz
  rw [v.time,v.readings.2.1] at hd
  exact ⟨_,div_pos (mul_pos hv.pos hk.advance) hk.pos,hd⟩

theorem crosses (v : Sample g a t) (hz : gap g.path w a=0)
    (hi : ∀ x y, 0 < x → x < y → y < t → v.wave.input x < μ → v.wave.input y ≤ μ)
    (hd : ∃ x ∈ Ioo 0 t, v.wave.input x ≠ μ) : 0 < deriv (gap g.path w) a := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,_⟩ := h.measure t ht
  obtain ⟨b,hb,hb'⟩ := h.slope v hz
  rw [hb',eu]
  apply mul_pos hb
  apply sub_pos.mpr
  have he : v.wave.z t=j.wave.z t := by
    rwa [gap,v.time,v.readings.1,ez,sub_eq_zero] at hz
  have hs : j.wave.toCurve.Upward v.wave.toCurve := by
    intro x y hx hxy hy
    rw [hl.fixed x ⟨hx,hxy.trans hy⟩,hl.fixed y ⟨hx.trans hxy,hy⟩]
    exact hi x y hx hxy hy
  have hv := j.wave.toCurve.before_switch v.wave.toCurve hs ⟨ht,le_rfl⟩ he.ge
  obtain ⟨u,hu,hv'⟩ := hd
  obtain ⟨x,hx,hne⟩ := j.wave.toCurve.distinct v.wave.toCurve le_rfl le_rfl
    ⟨u,hu,(hl.fixed u hu).trans_ne hv'.symm⟩
  exact ((constant_barrier j.wave.toVarying hl.fixed).compare _ v.wave.toVarying ⟨ht,le_rfl⟩
    (fun s hs => hv _ (Ioo_subset_Ioc_self hs))).2 ⟨x,hx,(hv _ (Ioo_subset_Ioc_self hx)).lt_of_ne hne⟩

theorem falls (v : Sample g a t) (hz : gap g.path w a=0)
    (hi : ∀ x y, 0 < x → x < y → y < t → μ < v.wave.input x → μ ≤ v.wave.input y) :
    deriv (gap g.path w) a ≤ 0 := by
  have ht := v.arc.duration_pos.trans_eq v.actual.clock
  obtain ⟨e,y,j,hl,ez,eu,_⟩ := h.measure t ht
  obtain ⟨b,hb,hb'⟩ := h.slope v hz
  rw [hb',eu]
  apply mul_nonpos_of_nonneg_of_nonpos hb.le
  apply sub_nonpos.mpr
  have he : v.wave.z t=j.wave.z t := by
    rwa [gap,v.time,v.readings.1,ez,sub_eq_zero] at hz
  have hs : v.wave.toCurve.Upward j.wave.toCurve := by
    intro x y hx hxy hy
    rw [hl.fixed x ⟨hx,hxy.trans hy⟩,hl.fixed y ⟨hx.trans hxy,hy⟩]
    exact hi x y hx hxy hy
  have hv := v.wave.toCurve.before_switch j.wave.toCurve hs ⟨ht,le_rfl⟩ he.le
  exact v.wave.toVarying.above_reference j.wave.toVarying ⟨ht,le_rfl⟩ fun x hx =>
    hl.earlier_velocity hx (v.wave.zmem x (Ioo_subset_Ioc_self hx)).1 (hv x (Ioo_subset_Ioc_self hx))

end AffineClock
end
end FourCycles.Slide
