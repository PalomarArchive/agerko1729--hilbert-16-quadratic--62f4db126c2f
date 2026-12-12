module

public import FourCycles.CubicMirrorLocation

@[expose] public section

/-!
# Matched sections on the reflected surface

Instantaneous force tests and location on the three branches
follow from the height profiles. Only tests at short positive
times enter separately.
-/

noncomputable section
namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {M N : ℝ → ℝ} {E F r σ γ K d : ℝ} {p q : Profile r} {a : Arc M E} {b : Arc N F}

structure Launch (a : Arc M E) (σ : ℝ) : Prop where
  initial : ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), -A*t^7 ≤ a.gap Cap.R σ t
  start : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Cap.active a → 0 < Cap.signed a σ t

theorem make_lower (h : Ordinary.Aligned a p) (hf : ∀ t ∈ Ioc 0 r, Cap.higher t (p.z t) (p.T t))
    (hs : ∀ t ∈ Ioo 0 r, ∀ m : Datum t (a.z t) (a.T t), 0 < m.c.coeff.a₁ → m.poly.defect < 0 →
      p.z t = m.wave.z t → p.toWave.J t = m.wave.J t → Nonempty (Test σ (p.S (p.U t)) (m.wave.S 0)))
    (hn : zStar r < p.z r) (hu : Launch a σ) : Cap.Lower a p.toWave.J σ := by
  have hl : ∀ t ∈ Ioc 0 (a.τ E), Cap.higher t (a.z t) (a.T t) := by
    rw [h.clock,h.ratio,h.response]
    exact hf
  refine ⟨h.toMeasured,hl,?_,?_,?_,hu.initial,hu.start⟩
  · rw [h.clock,h.ratio]
    exact fun _ ht => p.toWave.zk ht
  · intro t ht
    have hv := Ioo_subset_Ioc_self ht.1
    have hx : t ∈ Ioo 0 r := ⟨ht.1.1,ht.1.2.trans_eq h.clock⟩
    have hi : a.z t ∈ Ioo (zStar t) (Strip.zZero t) := ⟨ht.2.1,ht.2.2.1⟩
    have hd : ModelDomain t (a.z t) (a.T t) := ⟨hx.1,Or.inr ⟨hi,(hl t hv).2.2 hi,ht.2.2.2⟩⟩
    obtain ⟨m,hm⟩ := Datum.regular hd
    apply instantaneous h hx hd m hm
    exact hs t hx m hm ((m.sign hx.1).2.mpr hi.1) ((congrFun h.ratio t).symm.trans m.readings.1.symm)
  rw [h.clock,h.ratio]
  have hr := a.duration_pos.trans_eq h.clock
  have hs' : 𝓝[<] r ≤ 𝓝[Ioc 0 r] r := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Ioc_self))
  have ht : ∀ᶠ t in 𝓝[<] r, zStar t < p.z t :=
    (((Ordinary.Neutral.varying r).zcont r ⟨hr,le_rfl⟩).mono_left hs').eventually_lt (Wave.end_lim hr p.zc) hn
  obtain ⟨x,hx,hx'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hr) ht).exists
  exact ⟨x,hx,hx'.ne'⟩

theorem Left.side (e : Left p.toWave γ) (h : Ordinary.Aligned a p) (hu : Launch a 1)
    (hv : Cap.active a ∈ 𝓝[>] (0:ℝ)) : Cap.Left a p.toWave.J := by
  have hr := a.duration_pos.trans_eq h.clock
  refine ⟨make_lower h (fun _ ht => (e.first ht).location ht.1) (fun _ ht m => e.test ht (m := m))
    (e.above ⟨hr,le_rfl⟩) hu,?_,hv,?_⟩
  · rw [h.clock,h.ratio]
    exact fun _ ht => e.above (Ioo_subset_Ioc_self ht)
  rw [h.clock]
  have hm : MonotoneOn p.W (Ioc 0 (p.U 0)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun _ hx => (p.slope _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (p.slope _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(p.slope _ (interior_subset hx)).deriv]
    exact (by norm_num : (0:ℝ) ≤ 2/9) |>.trans (e.lower.trans (e.high _ (interior_subset hx)).le)
  intro x y hx hxy hy hw
  have hi : x ∈ Ioo 0 r := ⟨hx,hxy.trans_lt hy⟩
  have hj : y ∈ Ioo 0 r := ⟨hx.trans_le hxy,hy⟩
  apply div_pos _ (p.toWave.speed_pos (Ioo_subset_Ioc_self hi))
  exact ((div_pos_iff_of_pos_right (p.toWave.speed_pos (Ioo_subset_Ioc_self hj))).mp hw).trans_le
    (hm (Ioo_subset_Ioc_self (p.toWave.Umem hj)) (Ioo_subset_Ioc_self (p.toWave.Umem hi))
      (p.toWave.falling.antitoneOn (Ioo_subset_Icc_self hi) (Ioo_subset_Icc_self hj) hxy))

theorem Right.reference_side (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d) (h : Ordinary.Aligned b q)
    (hz : p.z r = q.z r) (hT : ∀ t ∈ Ioc 0 r, Cap.higher t (q.z t) (q.T t)) (hu : Launch b (-1)) : Cap.Right b q.toWave.J := by
  have hr := b.duration_pos.trans_eq h.clock
  refine ⟨make_lower h hT (fun _ ht m => u.reference_test e ht (m := m))
    ((e.above ⟨hr,le_rfl⟩).trans_eq hz) hu,?_,?_⟩
  · rw [h.clock]
    exact fun _ ht => div_pos (u.force _ (q.toWave.Umem ht)) (q.toWave.speed_pos (Ioo_subset_Ioc_self ht))
  unfold Cap.rises
  rw [h.clock,h.ratio]
  exact fun _ ht => u.reference_rate e ht

theorem Right.side (u : Right q.toWave γ K d) (e : Left p.toWave γ) (h : Ordinary.Aligned b q)
    (hz : p.z r = q.z r) (hT : p.T r ≤ q.T r) (hu : Launch b (-1)) : Cap.Right b q.toWave.J :=
  u.reference_side (u.reference e hz.le) h hz (fun _ ht => (u.above e hz hT ht).location ht.1) hu


theorem matched_of_launch (ha : Ordinary.Aligned a p) (hb : Ordinary.Aligned b q)
    (e : Left p.toWave γ) (u : Right q.toWave γ K d) (hz : p.z r = q.z r) (hT : p.T r = q.T r)
    (hl : Launch a 1) (hm : Cap.active a ∈ 𝓝[>] (0:ℝ)) (hr : Launch b (-1)) : a.G r < b.G r := by
  have l := e.side ha hl hm
  have w := u.side e hb hz hT.le hr
  obtain ⟨t,ht,⟨k⟩⟩ := l.strict
  have hs : StrictMatch a Cap.R 1 := ⟨t,ht,k.match_strict one_ne_zero⟩
  have h₁ := ((l.cover.path one_ne_zero).side.compare one_ne_zero).2 hs.nonidentity
  have h₂ := ((w.cover.path (by norm_num)).side.compare (by norm_num)).1
  rw [Arc.gap,Arc.fitted,ha.clock,ha.ratio,ha.response,hz,hT] at h₁
  rw [Arc.gap,Arc.fitted,hb.clock,hb.ratio,hb.response] at h₂
  linarith only [h₁,h₂]

end FourCycles.Cubic.Reflected
