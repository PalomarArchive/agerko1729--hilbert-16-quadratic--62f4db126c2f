module

public import FourCycles.CubicMirrorCritical

@[expose] public section

/-!
# Reflected cubic comparison for analytic excursions

At equal duration, asymmetry and first response, the left
second response is strictly smaller. At a common section
this gives the positive third derivative in Theorem 4.11.
The comparison only needs one-sided height data at the turn.
-/

noncomputable section
namespace FourCycles.Response.Traversal

open Set Filter Quarter.Taylor
open scoped Topology ContDiff

variable {M τ : ℝ → ℝ} {E x : ℝ} {v : Traversal M τ E}
variable (c : v.Continuation) (f : v.Folding)

private theorem row_deriv {F G : ℝ → ℝ} {a b x y : ℝ} (hx : x ∈ Ioc 0 y)
    (h : EqOn F G (Ioc 0 y)) (ha : HasDerivAt F a x) (hb : HasDerivAt G b x) : a = b := by
  have hi : Icc (x/2) x ⊆ Ioc 0 y := fun _ he => ⟨(half_pos hx.1).trans_le he.1,he.2.trans hx.2⟩
  have hg := hb.hasDerivWithinAt.congr (s := Icc (x/2) x) (fun _ he => h (hi he)) (h hx)
  have hh := half_lt_self hx.1
  exact (uniqueDiffOn_Icc hh x ⟨hh.le,le_rfl⟩).eq_deriv _ ha.hasDerivWithinAt hg

include c in
theorem Folding.turn_rows (hs : ∀ y ∈ Ioc 0 (f.H v.h), ContDiffAt ℝ 2 f.S y) :
    Physical.row v 1 v.h = f.S (f.H v.h) ∧
    Physical.row v 2 v.h = Physical.H v*deriv f.S (f.H v.h) ∧
    Physical.row v 3 v.h = (Physical.H v)^2*iteratedDeriv 2 f.S (f.H v.h) := by
  have ht : v.h ∈ Ioc 0 v.h := ⟨v.pos,le_rfl⟩
  have hi (x : ℝ) (hx : x ∈ Ioc 0 v.h) : f.H x ∈ Ioc 0 (f.H v.h) :=
    ⟨f.origin ▸ f.inc ⟨le_rfl,v.pos.le⟩ (Ioc_subset_Icc_self hx) hx.1,
      f.inc.monotoneOn (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self ht) hx.2⟩
  have he : EqOn (Physical.row v 1) (f.S ∘ f.H) (Ioc 0 v.h) := by
    intro x hx
    have hv : Physical.row v 1 =ᶠ[𝓝[<] x] f.S ∘ f.H := by
      filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
      exact (Physical.one v c _).trans (f.input_eq ⟨hy.1,hy.2.trans_le hx.2⟩)
    exact tendsto_nhds_unique ((Physical.row_smooth v 1 hx).continuousAt.continuousWithinAt.congr' hv)
      (((hs _ (hi _ hx)).continuousAt.comp (f.height _ (Ioc_subset_Icc_self hx)).continuousAt).continuousWithinAt)
  have hd (k : ℕ) (x : ℝ) (hx : x ∈ Ioc 0 v.h) :=
    (Physical.row_smooth v k hx).analyticAt.differentiableAt.hasDerivAt
  have hu : EqOn (Physical.row v 2) (fun x => Physical.H v*deriv f.S (f.H x)) (Ioc 0 v.h) := by
    intro x hx
    have hf := ((hs _ (hi _ hx)).differentiableAt (by norm_num)).hasDerivAt.comp x
      (f.height _ (Ioc_subset_Icc_self hx))
    change Physical.H v*deriv (Physical.row v 1) x/v.a x = _
    rw [row_deriv hx he (hd 1 x hx) hf,←mul_assoc,mul_div_cancel_right₀ _ (v.damping _ hx).ne']
  refine ⟨he ht,hu ht,?_⟩
  have hx : ContDiffAt ℝ 1 (deriv f.S) (f.H v.h) := (hs _ (hi _ ht)).derivWithin (by norm_num)
  have hf := (((hx.differentiableAt one_ne_zero).hasDerivAt.comp v.h
    (f.height _ (Ioc_subset_Icc_self ht))).const_mul (Physical.H v))
  change Physical.H v*deriv (Physical.row v 2) v.h/v.a v.h = _
  rw [row_deriv ht hu (hd 2 _ ht) hf,iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  field_simp [(v.damping _ ht).ne']

include c in
theorem Continuation.flight_rows :
    Cubic.Short.Flight v.z v.T v.G (Physical.row v 1 v.h) (Physical.row v 2 v.h) (Physical.row v 3 v.h) := by
  obtain ⟨r⟩ := v.analyticResponses c
  let m := Physical.motion r (Physical.height v c)
  have h := Cubic.Short.flight m (r.actual.mono fun _ h => h.2.2.1)
    (r.actual.mono fun _ h => h.2.2.2.1) (r.actual.mono fun _ h => h.2.2.2.2)
  change Cubic.Short.Flight v.z v.T v.G (Physical.row v 1 (r.X 0))
    (Physical.row v 2 (r.X 0)) (Physical.row v 3 (r.X 0)) at h
  rwa [r.start.1] at h

end FourCycles.Response.Traversal

namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order
open scoped Topology

variable {M N : ℝ → ℝ} {E F r γ K d : ℝ} {a : Arc M E} {b : Arc N F} {p q : Profile r}

structure Actual (a : Arc M E) (p : Profile r) : Prop extends Ordinary.Aligned a p where
  rows : (∀ y ∈ Ioc 0 (p.U 0), ContDiffAt ℝ 2 p.S y) → ∃ A : ℝ, 0 < A ∧
    Short.Flight a.z a.T a.G (p.S (p.U 0)) (A*deriv p.S (p.U 0)) (A^2*iteratedDeriv 2 p.S (p.U 0))

theorem actual {τ : ℝ → ℝ} {v : Response.Traversal M τ E} (c : v.Continuation)
    (f : v.Folding) (hr : r = τ E) : Actual c.excursion (c.observed f hr) := by
  refine ⟨c.aligned f hr,?_⟩
  have hh : (c.observed f hr).U 0 = f.H v.h := by
    change f.H (v.X 0) = f.H v.h
    rw [v.Xstop]
  rw [hh]
  intro hs
  obtain ⟨h₁,h₂,h₃⟩ := f.turn_rows c hs
  have hi := c.flight_rows
  rw [h₁,h₂,h₃] at hi
  exact ⟨_,Quarter.Taylor.Physical.height v c,hi⟩

theorem of_data {c : Perko.Chart} {s : Response.Side c} {τ : ℝ → ℝ} {l : ℝ}
    (v : s.Data M τ E l) (f : v.v.Folding) (hr : r = τ E) :
    Actual v.arc (Profile.data v f hr) :=
  actual (v.v.continuation v.stop v.peak v.simple).some f hr


private theorem curvature_test {S : ℝ → ℝ} {x A σ : ℝ} (hs : ContDiffAt ℝ 2 S x)
    (hu : 2/9 < S x) (ha : 0 < A) (hc : σ*iteratedDeriv 2 (power ∘ S) x < 0) :
    0 < σ*Short.curvature (S x) (A*deriv S x) (A^2*iteratedDeriv 2 S x) := by
  have hp : 0 < (2/9:ℝ)*(S x-2/9)^(-(8/3:ℝ)) := by
    have := sub_pos.mpr hu
    positivity
  rw [power_second hs hu,mul_left_comm] at hc
  have hn : σ*(5*(deriv S x)^2-3*(S x-2/9)*iteratedDeriv 2 S x) < 0 :=
    lt_of_not_ge (fun h => hc.not_ge (mul_nonneg hp.le h))
  unfold Short.curvature
  linarith only [mul_neg_of_pos_of_neg (sq_pos_of_pos ha) hn]

theorem Left.launch (e : Left p.toWave γ) (ha : Actual a p) :
    Launch a 1 ∧ Cap.active a ∈ 𝓝[>] (0:ℝ) := by
  obtain ⟨A,hA,hv⟩ := ha.rows e.smooth
  have hr := a.duration_pos.trans_eq ha.clock
  have ht : p.U 0 ∈ Ioc 0 (p.U 0) :=
    ⟨p.zero ▸ p.toWave.falling ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr,le_rfl⟩
  have hi := (e.lower.trans_lt (e.high _ ht))
  have hc := curvature_test (σ := 1) (e.smooth _ ht) hi hA (by rw [one_mul]; exact e.concave _ ht)
  apply hv.launch hi (mul_neg_of_pos_of_neg hA (e.falls _ ht)) hc
  rw [ha.clock,ha.ratio,ha.response]
  exact fun _ ht => e.first (Ioo_subset_Ioc_self ht)

theorem Right.reference_launch (u : Right q.toWave γ K d) (hb : Actual b q)
    (hd : d < q.U 0) (hT : ∀ t ∈ Ioo 0 r, AboveAffine t (q.z t) (q.T t)) : Launch b (-1) := by
  obtain ⟨A,hA,hv⟩ := hb.rows u.smooth
  have ht : q.U 0 ∈ Ioc d (q.U 0) := ⟨hd,le_rfl⟩
  have hs := u.smooth _ ⟨(u.low.trans_le u.start).trans ht.1,ht.2⟩
  have hl : ∀ t ∈ Ioo 0 (b.τ F), AboveAffine t (b.z t) (b.T t) := by
    rw [hb.clock,hb.ratio,hb.response]
    exact hT
  have he := mul_neg_of_pos_of_neg hA (u.falls _ ht)
  rcases lt_trichotomy (q.S (q.U 0)) (2/9) with hi|hi|hi
  · exact hv.turn.affine_launch hl (hv.low hi)
  · rw [hi] at hv
    exact hv.border_launch he hl
  have hc := curvature_test (σ := -1) hs hi hA (by rw [neg_one_mul]; exact neg_neg_of_pos (u.convex _ ht hi))
  exact (hv.launch hi he hc hl).1

theorem Right.launch (u : Right q.toWave γ K d) (e : Left p.toWave γ) (hb : Actual b q)
    (hz : p.z r = q.z r) (hT : p.T r ≤ q.T r) : Launch b (-1) :=
  u.reference_launch hb (u.turn e (b.duration_pos.trans_eq hb.clock) hz.le hT)
    (fun _ ht => u.above e hz hT (Ioo_subset_Ioc_self ht))


/-- The strict second-response order is independent of the
speed scales of the two excursions. -/
theorem matched (ha : Actual a p) (hb : Actual b q)
    (e : Left p.toWave γ) (u : Right q.toWave γ K d)
    (hz : p.z r = q.z r) (hT : p.T r = q.T r) : a.G r < b.G r :=
  matched_of_launch ha.toAligned hb.toAligned e u hz hT
    (e.launch ha).1 (e.launch ha).2 (u.launch e hb hz hT.le)

/-- Theorem 4.11. The left minus right third derivative is strictly positive. -/
theorem contact {b : Arc N E} (ha : Actual a p) (hb : Actual b q)
    (e : Left p.toWave γ) (u : Right q.toWave γ K d)
    (hp : ContDiffAt ℝ 3 M E) (hq : ContDiffAt ℝ 3 N E)
    (h₀ : (M-N) E = 0) (h₁ : deriv (M-N) E = 0) (h₂ : iteratedDeriv 2 (M-N) E = 0) :
    0 < iteratedDeriv 3 (M-N) E := by
  obtain ⟨_,hz,ht,hd⟩ := section_match a b hp hq h₀ h₁ h₂
  rw [ha.clock,hb.clock,ha.ratio,hb.ratio] at hz
  rw [ha.clock,hb.clock,ha.response,hb.response] at ht
  rw [hd,ha.clock,hb.clock]
  exact mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (Response.Q_pos b.n_pos b.p_gt)))
    (sub_pos.mpr (matched ha hb e u hz ht))


theorem profiles {b : Arc N E} (ha : Actual a p) (hb : Actual b q)
    (e : Left p.toWave γ) (u : Right q.toWave γ K d)
    (hp : ContDiffAt ℝ 3 M E) (hq : ContDiffAt ℝ 3 N E)
    (h₀ : (M-N) E = 0) (h₁ : deriv (M-N) E = 0) (h₂ : iteratedDeriv 2 (M-N) E = 0) :
    ProfileComparison M N E := by
  obtain ⟨_,hz,ht,_⟩ := section_match a b hp hq h₀ h₁ h₂
  rw [ha.clock,hb.clock,ha.ratio,hb.ratio] at hz
  rw [ha.clock,hb.clock,ha.response,hb.response] at ht
  have l := e.side ha.toAligned (e.launch ha).1 (e.launch ha).2
  have w := u.side e hb.toAligned hz ht.le (u.launch e hb hz ht.le)
  exact ⟨a,b,Cap.R,Or.inr ⟨l.cover,w.cover,l.strict⟩⟩

theorem direct {b : Arc N E} (ha : Actual a p) (hb : Actual b q)
    (e : Left p.toWave γ) (u : Right q.toWave γ K d)
    (hp : ContDiffAt ℝ 3 M E) (hq : ContDiffAt ℝ 3 N E)
    (h₀ : (M-N) E = 0) (h₁ : deriv (M-N) E = 0) (h₂ : iteratedDeriv 2 (M-N) E = 0) :
    DirectComparison M N E := (profiles ha hb e u hp hq h₀ h₁ h₂).direct

end FourCycles.Cubic.Reflected

namespace FourCycles.Cubic.Ordinary
open Response.Order

theorem direct {M N : ℝ → ℝ} {E r γ K d : ℝ} {a : Arc M E} {b : Arc N E} {p q : Profile r}
    (ha : Actual a p) (hb : Actual b q) (e : Exterior p.toWave γ) (u : Interior q.toWave γ K d)
    (hp : ContDiffAt ℝ 3 M E) (hq : ContDiffAt ℝ 3 N E)
    (h₀ : (N-M) E = 0) (h₁ : deriv (N-M) E = 0) (h₂ : iteratedDeriv 2 (N-M) E = 0) :
    DirectComparison N M E := by
  obtain ⟨_,hz,ht,_⟩ := section_match b a hq hp h₀ h₁ h₂
  rw [ha.clock,hb.clock,ha.ratio,hb.ratio] at hz
  rw [ha.clock,hb.clock,ha.response,hb.response] at ht
  obtain ⟨_,h₁⟩ := ha.turn
  obtain ⟨_,h₂⟩ := hb.turn
  obtain ⟨h,hn⟩ := ha.toAligned.exterior_side e (h₁.initial (ha.toAligned.outer e).1)
  have hi := hb.toAligned.interior_side u e hz.le ht (h₂.initial (hb.toAligned.inner u e hz.le ht))
  exact ⟨b,a,Cap.K,hi,h,Or.inr hn⟩

end FourCycles.Cubic.Ordinary
