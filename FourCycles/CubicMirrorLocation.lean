module

public import FourCycles.CubicMirrorShape

@[expose] public section

/-!
# Reflected excursions and the affine boundary

Against a constant input the right side either stays below the
reference up to the testing time or else stays above the left
excursion thereafter. The two orders give the desired strict
first-response bound by forward and backward comparison.
-/

noncomputable section
namespace FourCycles.Cubic.Reflected

open Set Filter Response.Order ModelFlight
open scoped Topology

variable {r γ K d t z T x y μ : ℝ} {p q : Profile r} {m : Datum t z T}

theorem reference_switch (he : MonotoneOn p.input (Ioo 0 r)) (ht : t ∈ Ioc 0 r)
    (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) : (p.take ht).toCurve.Upward v := by
  intro x y hx hxy hyt hn
  rw [hc _ ⟨hx,hxy.trans hyt⟩] at hn
  rw [hc _ ⟨hx.trans hxy,hyt⟩]
  exact hn.le.trans (he ⟨hx,(hxy.trans hyt).trans_le ht.2⟩ ⟨hx.trans hxy,hyt.trans_le ht.2⟩ hxy.le)

theorem Left.switch (e : Left p.toWave γ) (ht : t ∈ Ioc 0 r)
    (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) : (p.take ht).toCurve.Upward v :=
  reference_switch e.mono.monotoneOn ht v hc


theorem Left.affine (e : Left p.toWave γ) (ht : t ∈ Ioc 0 r)
    (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) (hs : p.z t ≤ v.z t) :
    v.T t < p.T t := by
  let w := (p.take ht).toVarying
  have h := w.toCurve.before_switch v.toCurve (e.switch ht v.toCurve hc) ⟨ht.1,le_rfl⟩ hs
  have hh : w.Barrier := fun x hx => e.barrier x ⟨hx.1,hx.2.trans_le ht.2⟩
  apply ((hh.compare w v ⟨ht.1,le_rfl⟩ (fun s hs => h _ (Ioo_subset_Ioc_self hs))).2)
  have hd : ∃ s ∈ Ioo 0 t, w.z s ≠ v.z s := by
    apply w.toCurve.distinct v.toCurve le_rfl le_rfl
    by_contra! hn
    obtain ⟨x,hx,hxt⟩ := exists_between ht.1
    obtain ⟨y,hxy,hyt⟩ := exists_between hxt
    have h := e.mono ⟨hx,hxt.trans_le ht.2⟩ ⟨hx.trans hxy,hyt.trans_le ht.2⟩ hxy
    have hi : p.input x = μ := (hn x ⟨hx,hxt⟩).trans (hc x ⟨hx,hxt⟩)
    have hj : p.input y = μ := (hn y ⟨hx.trans hxy,hyt⟩).trans (hc y ⟨hx.trans hxy,hyt⟩)
    linarith only [hi,hj,h]
  obtain ⟨x,hx,he⟩ := hd
  exact ⟨x,hx,(h _ (Ioo_subset_Ioc_self hx)).lt_of_ne he⟩

theorem backward_of_barrier (h : p.toVarying.Barrier) (he : p.T r ≤ q.T r) (ht : t ∈ Ioo 0 r)
    (hu : ∀ s ∈ Ico t r, p.z s ≤ q.z s) : p.T t ≤ q.T t := by
  by_contra! hn
  have hc : ContinuousOn (q.T-p.T) (Icc t r) :=
    (q.Tcont.sub p.Tcont).mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2⟩)
  apply Ordinary.backward ht.2 hc ((sub_neg.mpr hn).trans_le (sub_nonneg.mpr he))
  intro x hx hg
  have hx' : x ∈ Ioo 0 r := ⟨ht.1.trans_le hx.1,hx.2⟩
  have hh : q.T x < p.T x := sub_neg.mp (hg.trans_lt (sub_neg.mpr hn))
  have hv := q.zmem x (Ioo_subset_Ioc_self hx')
  rw [(q.toVarying.gap_deriv p.toVarying hx').deriv]
  apply sub_neg.mpr
  apply lt_of_lt_of_le _ ((h x hx').antitoneOn
    ⟨le_rfl,(p.zmem x (Ioo_subset_Ioc_self hx')).2⟩ ⟨hu _ hx,hv.2⟩ (hu _ hx))
  exact sub_lt_sub_right ((div_lt_div_iff_of_pos_right (mul_pos two_pos hv.1)).mpr hh) _

theorem Left.backward (e : Left p.toWave γ) (he : p.T r ≤ q.T r) (ht : t ∈ Ioo 0 r)
    (hu : ∀ s ∈ Ico t r, p.z s ≤ q.z s) : p.T t ≤ q.T t :=
  backward_of_barrier e.barrier he ht hu


theorem Right.reversal (u : Right q.toWave γ K d) (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo 0 r)
    (hxy : x < y) (hi : μ < q.input x) (hj : q.input y < μ) :
    ∀ s ∈ Ico y r, q.U s ≤ d ∧ q.input s ≤ max γ μ := by
  have hd := (u.descends hx hy hxy (hj.trans hi).le).le
  rintro s ⟨hs,hs'⟩
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨hd,hj.le.trans (le_max_right _ _)⟩
  have hs'' : s ∈ Ioo 0 r := ⟨hy.1.trans hs,hs'⟩
  refine ⟨(q.toWave.falling (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hs'') hs).le.trans hd,?_⟩
  rcases u.later hy hs'' hs hd with hh|hh
  · exact hh.trans (le_max_left _ _)
  exact (hh.trans hj).le.trans (le_max_right _ _)

/-- A fixed reference cannot overtake a right profile again on
the way to the terminal upper order. -/
theorem Right.reference_no_drop (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d)
    (ht : t ∈ Ioc 0 r) (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (hx : x ∈ Ioo 0 t) (hz : v.z x < q.z x) :
    ∀ y ∈ Ioo x t, v.z y ≤ q.z y := by
  let w := (q.take ht).toCurve
  obtain ⟨c,hc',hc₁,hc₂⟩ := w.earlier v hx hz
  have hct := hc'.2.trans_lt hx.2
  intro y hy
  by_contra! hn
  obtain ⟨b,hb,hb₁,hb₂⟩ := Ordinary.regained w v hc'.1 (hc'.2.trans_lt hy.1) hy.2 hc₁.le hn
  have hbt := hb.2.trans_lt hy.2
  have hbr : b ∈ Ioo 0 r := ⟨hc'.1.trans hb.1,hbt.trans_le ht.2⟩
  obtain ⟨i,hi,hi'⟩ := Ordinary.strict_sample v w le_rfl ⟨hc'.1,hct⟩ (by simp) hc₁
  obtain ⟨j,hj,hj'⟩ := Ordinary.strict_sample w v hc'.1.le ⟨hb.1,hbt⟩ (fun _ => ⟨hc₁.le,hc₂.le⟩) hb₁
  rw [hc _ ⟨hi.1,hi.2.trans_lt hct⟩] at hi'
  rw [hc _ ⟨hc'.1.trans hj.1,hj.2.trans_lt hbt⟩] at hj'
  have huh := u.reversal ⟨hi.1,(hi.2.trans_lt hct).trans_le ht.2⟩
    ⟨hc'.1.trans hj.1,hj.2.trans_lt hbr.2⟩ (hi.2.trans_lt hj.1) hi' hj'
  rcases le_total γ μ with hm|hm
  · rw [max_eq_right hm] at huh
    apply hv.not_gt (w.terminal_lt v hbr.1 ⟨hbt.le,le_rfl⟩ hb₁ ?_)
    intro s hs
    apply w.forward v hbr.1.le hs (fun _ => ⟨hb₁.le,hb₂⟩)
    intro k hk
    rw [hc _ ⟨hbr.1.trans hk.1,hk.2.trans_lt hs.2⟩]
    exact (huh _ ⟨hj.2.trans hk.1.le,(hk.2.trans_lt hs.2).trans_le ht.2⟩).2
  rw [max_eq_left hm] at huh
  obtain ⟨hd,hh⟩ := huh b ⟨hj.2,hbr.2⟩
  apply e.last hbr hd (hh.trans (e.input hbr))
  have ha := v.forward (p.take ht).toCurve le_rfl ⟨hbr.1,hbt⟩ (by simp) (by
    intro s hs
    rw [hc _ ⟨hs.1,hs.2.trans_lt hbt⟩]
    exact hm.trans (e.input ⟨hs.1,hs.2.trans_lt hbr.2⟩))
  exact ⟨hb₁.le.trans ha.1,hb₂.trans ha.2⟩

theorem Right.no_drop (u : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioc 0 r) (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (hx : x ∈ Ioo 0 t) (hz : v.z x < q.z x) :
    ∀ y ∈ Ioo x t, v.z y ≤ q.z y :=
  u.reference_no_drop (u.reference e he) ht v hc hv hx hz



private theorem strict_below (v w : Curve t) (ht : 0 < t)
    (h : ∀ᶠ s in 𝓝[<] t, v.z s ≤ w.z s ∧ v.a s < w.a s) : v.z t < w.z t := by
  obtain ⟨l,hl,he⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  let b := max 0 l
  have hb := max_lt ht hl
  have hh : ∀ s ∈ Ioo b t, v.z s ≤ w.z s ∧ v.a s < w.a s := fun _ hs =>
    he ⟨(le_max_right _ _).trans_lt hs.1,hs.2⟩
  have hn : ∃ s ∈ Ioo b t, v.z s < w.z s := by
    by_contra! hn
    obtain ⟨s,hs,hs'⟩ := exists_between hb
    have hu : s ∈ Ioo 0 t := ⟨(le_max_left _ _).trans_lt hs,hs'⟩
    have hg : v.z =ᶠ[𝓝 s] w.z := Filter.Eventually.mono (isOpen_Ioo.mem_nhds (show s ∈ Ioo b t from ⟨hs,hs'⟩))
      (fun x hx => le_antisymm (hh _ hx).1 (hn _ hx))
    have hv : v.x =ᶠ[𝓝 s] w.x := hg.mono (fun _ he => congrArg X he)
    have hv' := hv.deriv_eq
    rw [(v.xd hu).deriv,(w.xd hu).deriv,hg.eq_of_nhds] at hv'
    exact (hh _ ⟨hs,hs'⟩).2.ne (add_left_cancel hv')
  obtain ⟨s,hs,hh'⟩ := hn
  exact v.terminal_lt w ((le_max_left _ _).trans_lt hs.1) ⟨hs.2.le,le_rfl⟩ hh' (fun x hx =>
    let h := hh x ⟨hs.1.trans hx.1,hx.2⟩
    ⟨h.1,h.2.le⟩)

theorem Right.reference_suffix (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d)
    (ht : t ∈ Ioo 0 r) (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t = q.z t) (hx : x ∈ Ioo 0 t) (hz : v.z x < q.z x) :
    ∀ y ∈ Ico t r, p.z y ≤ q.z y := by
  let hb := Ioo_subset_Ioc_self ht
  let w := (q.take hb).toCurve
  let a := (p.take hb).toCurve
  obtain ⟨c,hc',hc₁,hc₂⟩ := w.earlier v hx hz
  have hct := hc'.2.trans_lt hx.2
  obtain ⟨i,hi,hi'⟩ := Ordinary.strict_sample v w le_rfl ⟨hc'.1,hct⟩ (by simp) hc₁
  have hir : i ∈ Ioo 0 r := ⟨hi.1,(hi.2.trans_lt hct).trans ht.2⟩
  rw [hc _ ⟨hi.1,hi.2.trans_lt hct⟩] at hi'
  have hj : ∃ j ∈ Ioo c t, q.input j < μ := by
    by_contra! hn
    apply hv.not_lt (v.terminal_lt w hc'.1 ⟨hct.le,le_rfl⟩ hc₁ ?_)
    intro s hs
    apply v.forward w hc'.1.le hs (fun _ => ⟨hc₁.le,hc₂.le⟩)
    intro k hk
    rw [hc _ ⟨hc'.1.trans hk.1,hk.2.trans_lt hs.2⟩]
    exact hn _ ⟨hk.1,hk.2.trans_lt hs.2⟩
  obtain ⟨j,hj,hj'⟩ := hj
  have hjr : j ∈ Ioo 0 r := ⟨hc'.1.trans hj.1,hj.2.trans ht.2⟩
  have hr := u.reversal hir hjr (hi.2.trans_lt hj.1) hi' hj'
  rcases le_total (p.input t) μ with hμ|hμ
  · have ha := a.forward v le_rfl ⟨hc'.1,hct⟩ (by simp) (by
      intro k hk
      rw [hc _ ⟨hk.1,hk.2.trans_lt hct⟩]
      exact (e.mono ⟨hk.1,(hk.2.trans_lt hct).trans ht.2⟩ ht (hk.2.trans_lt hct).le).trans hμ)
    have ha' : p.toCurve.Below q.toCurve c := ⟨ha.1.trans hc₁.le,ha.2.trans hc₂.le⟩
    intro y hy
    by_contra! hn
    obtain ⟨b,hb',hb₁,hb₂⟩ := Ordinary.regained q.toCurve p.toCurve hc'.1 (hct.trans_le hy.1) hy.2 ha'.1 hn
    have hbr : b ∈ Ioo 0 r := ⟨hc'.1.trans hb'.1,hb'.2.trans_lt hy.2⟩
    obtain ⟨k,hk,hk'⟩ := Ordinary.strict_sample q.toCurve p.toCurve hc'.1.le ⟨hb'.1,hbr.2⟩
      (fun _ => ha') hb₁
    have hkr : k ∈ Ioo 0 r := ⟨hc'.1.trans hk.1,hk.2.trans_lt hbr.2⟩
    have hd : q.U k ≤ d := by
      rcases le_total k t with hkt|hkt
      · have hh := (e.mono hkr ht hkt).trans hμ
        exact (u.descends hir hkr (hi.2.trans_lt hk.1) ((hk'.trans_le hh).trans hi').le).le
      exact (hr _ ⟨hj.2.le.trans hkt,hkr.2⟩).1
    have hd' := (q.toWave.falling.antitoneOn (Ioo_subset_Icc_self hkr) (Ioo_subset_Icc_self hbr) hk.2).trans hd
    have hh : q.input b ≤ p.input b := by
      rcases hk.2.eq_or_lt with rfl|hkb
      · exact hk'.le
      rcases u.later hkr hbr hkb hd with hh|hh
      · exact hh.trans (e.input hbr)
      exact ((hh.trans hk').trans_le (e.mono hkr hbr hkb.le)).le
    exact e.last hbr hd' hh ⟨hb₁.le,hb₂⟩
  have hl (s : ℝ) (hs : s ∈ Ico t r) : ¬ q.toCurve.Below p.toCurve s := by
    obtain ⟨hd,hi⟩ := hr s ⟨hj.2.le.trans hs.1,hs.2⟩
    have hsr : s ∈ Ioo 0 r := ⟨ht.1.trans_le hs.1,hs.2⟩
    exact e.last hsr hd (hi.trans (max_le (e.input hsr) (hμ.trans (e.mono ht hsr hs.1))))
  have hterm : p.z t ≤ q.z t := by
    by_contra! hn
    have h₁ : p.toCurve.a t < q.toCurve.a t :=
      lt_of_not_ge (fun hh => hl t ⟨le_rfl,ht.2⟩ ⟨hn.le,hh⟩)
    have h₂ : ∀ᶠ s in 𝓝[<] t, a.a s < w.a s :=
      (((p.toCurve.ad ht).continuousAt.eventually_lt (q.toCurve.ad ht).continuousAt h₁).filter_mono
        nhdsWithin_le_nhds)
    have hi : 𝓝[<] t ≤ 𝓝[Ioc 0 t] t := le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ht.1) Ioo_subset_Ioc_self))
    have h₃ : ∀ᶠ s in 𝓝[<] t, v.z s < a.z s :=
      ((v.zcont t ⟨ht.1,le_rfl⟩).mono_left hi).eventually_lt
        ((a.zcont t ⟨ht.1,le_rfl⟩).mono_left hi) (hv.trans_lt hn)
    apply hv.not_lt (strict_below v w ht.1 ?_)
    filter_upwards [h₂,h₃,Ioo_mem_nhdsLT hx.2] with s h₂ h₃ hs
    have ha := (a.after_switch v (reference_switch e.mono hb v hc) ⟨hx.1.trans hs.1,hs.2⟩ h₃ s ⟨le_rfl,hs.2.le⟩).2 hs.2
    exact ⟨u.reference_no_drop e hb v hc hv.le hx hz _ hs,ha.trans_lt h₂⟩
  intro y hy
  rcases hy.1.eq_or_lt with rfl|hyt
  · exact hterm
  by_contra! hn
  obtain ⟨b,hb',hb₁,hb₂⟩ := Ordinary.regained q.toCurve p.toCurve ht.1 hyt hy.2 hterm hn
  exact hl b ⟨hb'.1.le,hb'.2.trans_lt hy.2⟩ ⟨hb₁.le,hb₂⟩

theorem Right.suffix (u : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioo 0 r) (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t = q.z t) (hx : x ∈ Ioo 0 t) (hz : v.z x < q.z x) :
    ∀ y ∈ Ico t r, p.z y ≤ q.z y :=
  u.reference_suffix (u.reference e he) ht v hc hv hx hz



private theorem nonneg_before (p : Varying r) (h : 0 ≤ p.T r) (ht : t ∈ Ioc 0 r) : 0 ≤ p.T t := by
  rcases ht.2.eq_or_lt with rfl|hr
  · exact h
  by_contra! hn
  apply Ordinary.backward hr (p.Tcont.mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2⟩)) (hn.trans_le h)
  intro x hx hg
  have hu : x ∈ Ioo 0 r := ⟨ht.1.trans_le hx.1,hx.2⟩
  obtain ⟨hz,hz'⟩ := p.zmem x (Ioo_subset_Ioc_self hu)
  have he : 0 < Response.B x (p.z x) := by
    have hh := sub_pos.mpr hz'
    unfold Response.B
    positivity
  rw [(p.Td x hu).deriv]
  exact sub_neg.mpr ((div_nonpos_of_nonpos_of_nonneg (hg.trans hn.le) (by positivity)).trans_lt he)

theorem Right.distinct (u : Right q.toWave γ K d) (hd : d < q.U 0) (ht : t ∈ Ioc 0 r)
    (v : Curve t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ) : ∃ x ∈ Ioo 0 t, q.z x ≠ v.z x := by
  apply (q.take ht).toCurve.distinct v le_rfl le_rfl
  by_contra! hn
  have hr := ht.1.trans_le ht.2
  have hi : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 r] 0 := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr) Ioo_subset_Icc_self))
  have hu := ((q.Uc 0 ⟨le_rfl,hr.le⟩).mono_left hi).eventually (eventually_gt_nhds hd)
  obtain ⟨y,hy,hy'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht.1) hu).exists
  obtain ⟨x,hx,hxy⟩ := exists_between hy.1
  have hx' : x ∈ Ioo 0 t := ⟨hx,hxy.trans hy.2⟩
  have h₁ : q.input x = μ := (hn _ hx').trans (hc _ hx')
  have h₂ : q.input y = μ := (hn _ hy).trans (hc _ hy)
  exact hy'.not_gt (u.descends ⟨hx,hx'.2.trans_le ht.2⟩ ⟨hy.1,hy.2.trans_le ht.2⟩ hxy (h₂.trans h₁.symm).le)

theorem Right.reference_early (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d)
    (ht : t ∈ Ioc 0 r) (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (ha : ∀ s ∈ Ioo 0 t, q.z s ≤ v.z s) (hx : x ∈ Ioo 0 t)
    (hT : 0 ≤ q.T x) : StrictAntiOn (velocity x (q.T x)) (Ico (q.z x) 1) := by
  have hx' : x ∈ Ioc 0 r := ⟨hx.1,hx.2.le.trans ht.2⟩
  have hz := q.zmem x hx'
  have hs : Ico (q.z x) 1 ⊆ Ioo 0 1 := fun _ hy => ⟨hz.1.trans_le hy.1,hy.2⟩
  rcases le_or_gt (Response.Order.Affine.Z 0 x) (q.z x) with hi|hi
  · apply decreasing x (q.T x) (convex_Ico _ _) hs
    intro y hy
    have hhi := (Response.Order.Affine.star_high hx.1).increases
      (Response.Order.Affine.star_mem hx.1).1 hy.2 (hi.trans hy.1)
    have hpos := hhi.Bz_pos (hs hy)
    have hp := (hs hy).1
    unfold Response.Order.K
    positivity
  apply (q.toVarying.of_above_star hx' (q.toVarying.above_star hx' ?_)).mono hs
  intro y hy
  have hy' : y ∈ Ioo 0 t := ⟨hy.1,hy.2.trans hx.2⟩
  rcases le_or_gt μ (1/4) with hm|hm
  · have hl : v.low := fun s hs => (hc s hs).le.trans hm
    exact (ha y hy').trans (hl.z_le v (Ioo_subset_Ioc_self hy'))
  let a := Response.Order.Affine.star t
  have hc' : ∀ x ∈ Ioo 0 t, a.input x = 1/4 := by
    intro _ _; change Response.Order.Affine.lam 0 = _; simp [Response.Order.Affine.lam]
  have h₁ := a.toCurve.strict_forward v.toCurve le_rfl ⟨ht.1,le_rfl⟩ (by simp)
    (fun s hs => (hc' _ hs).trans_lt (hm.trans_eq (hc _ hs).symm))
  by_contra! hn
  exact hi.not_ge (u.reference_no_drop e ht a.toCurve hc' (h₁.le.trans hv) hy' hn x ⟨hy.2,hx.2⟩)

theorem Right.early (u : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (ht : t ∈ Ioc 0 r) (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (ha : ∀ s ∈ Ioo 0 t, q.z s ≤ v.z s) (hx : x ∈ Ioo 0 t)
    (hT : 0 ≤ q.T x) : StrictAntiOn (velocity x (q.T x)) (Ico (q.z x) 1) :=
  u.reference_early (u.reference e he) ht v hc hv ha hx hT


theorem Right.reference_first (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d)
    (hd : d < q.U 0) (ht : t ∈ Ioc 0 r) (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (ha : ∀ s ∈ Ioo 0 t, q.z s ≤ v.z s) (hT : 0 ≤ v.T t) :
    v.T t < q.T t := by
  have h₁ (s : ℝ) (hs : s ∈ Ioc 0 t) (hu : 0 ≤ q.T s) : v.T s < q.T s := by
    have hs' : s ∈ Ioc 0 r := ⟨hs.1,hs.2.trans ht.2⟩
    let w := (q.take hs').toVarying
    let a := v.take hs.2
    have hb : w.Barrier := fun x hx =>
      u.reference_early e ht v hc hv ha ⟨hx.1,hx.2.trans_le hs.2⟩ (nonneg_before w hu (Ioo_subset_Ioc_self hx))
    have hh : ∀ x ∈ Ioo 0 s, w.z x ≤ a.z x := fun x hx => ha _ ⟨hx.1,hx.2.trans_le hs.2⟩
    obtain ⟨x,hx,hn⟩ := u.distinct hd hs' a.toCurve (fun x hx => hc _ ⟨hx.1,hx.2.trans_le hs.2⟩)
    exact (hb.compare w a ⟨hs.1,le_rfl⟩ hh).2 ⟨x,hx,(hh _ hx).lt_of_ne hn⟩
  apply h₁ t ⟨ht.1,le_rfl⟩
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min ht.1 (by norm_num : (0:ℝ)<1/2)))
    (q.Tlim.eventually (eventually_gt_nhds (by norm_num : (-1:ℝ)<0)))).exists
  have hu : 0 < q.T x := by
    have hh := (lt_div_iff₀ (pow_pos hx.1 3)).mp hx'
    have hi := mul_lt_mul_of_pos_right (hx.2.trans_le (min_le_right _ _)) (sq_pos_of_pos hx.1)
    nlinarith only [hh,hi,sq_nonneg x]
  have hxt := hx.2.trans_le (min_le_left _ _)
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hxt.le
    (q.Tcont.mono (fun _ hh => ⟨hx.1.trans_le hh.1,hh.2.trans ht.2⟩)) ⟨hn.le,hu.le⟩
  have hi : y ∈ Ioc 0 t := ⟨hx.1.trans_le hy.1,hy.2⟩
  exact (nonneg_before v hT hi).not_gt ((h₁ y hi hy'.ge).trans_eq hy')

theorem Right.first (u : Right q.toWave γ K d) (e : Left p.toWave γ) (he : p.z r ≤ q.z r)
    (hd : d < q.U 0) (ht : t ∈ Ioc 0 r) (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t ≤ q.z t) (ha : ∀ s ∈ Ioo 0 t, q.z s ≤ v.z s) (hT : 0 ≤ v.T t) :
    v.T t < q.T t :=
  u.reference_first (u.reference e he) hd ht v hc hv ha hT


theorem Right.affine (u : Right q.toWave γ K d) (e : Left p.toWave γ)
    (he : p.z r = q.z r) (hf : p.T r ≤ q.T r)
    (ht : t ∈ Ioc 0 r) (v : Varying t) (hc : ∀ s ∈ Ioo 0 t, v.input s = μ)
    (hv : v.z t = q.z t) (hT : 0 ≤ v.T t) : v.T t < q.T t := by
  rcases ht.2.eq_or_lt with rfl | hh
  · exact (e.affine ht v hc (he.trans hv.symm).le).trans_le hf
  have ht' : t ∈ Ioo 0 r := ⟨ht.1,hh⟩
  by_cases hn : ∀ s ∈ Ioo 0 t, q.z s ≤ v.z s
  · exact u.first e he.le (u.turn e (ht.1.trans hh) he.le hf) ht v hc hv.le hn hT
  push Not at hn
  obtain ⟨x,hx,hx'⟩ := hn
  have hs := u.suffix e he.le ht' v.toCurve hc hv hx hx'
  exact (e.affine ht v hc ((hs t ⟨le_rfl,hh⟩).trans_eq hv.symm)).trans_le (e.backward hf ht' hs)


open Real Response.Order.Affine in
private theorem endpoint (ht : 0 < t) :
    ∃ (v : Varying t) (μ : ℝ), (∀ s ∈ Ioo 0 t, v.input s = μ) ∧ v.z t = Strip.zZero t ∧ v.T t = 0 := by
  let k := π/t
  have hk : 0 < k := div_pos pi_pos ht
  have he : k*t = π := div_mul_cancel₀ _ ht.ne'
  have hd : Response.Order.Affine.d k t = 0 := by simp [Response.Order.Affine.d,hk.ne',he]
  refine ⟨model k hk.le he.le,lam k,fun _ _ => rfl,?_,?_⟩
  · change Z k t = _
    rw [Strip.zZero_exp,Z,R,L,c,hd,he,cos_pi,sub_zero,sub_neg_eq_add,sinh_eq,cosh_eq,exp_neg]
    unfold Closure.Motion.E
    have hp := Real.exp_pos (t/2)
    field_simp
    ring
  change D k t = 0
  simp [D,hd]

def AboveAffine (t z T : ℝ) : Prop :=
  ∀ (v : Varying t) (μ : ℝ), (∀ s ∈ Ioo 0 t, v.input s = μ) →
    v.z t = z → 0 ≤ v.T t → v.T t < T

theorem AboveAffine.strict (h : AboveAffine t z T) (ht : Affine.Hit t z (Strip.Ta t z)) :
    Strip.Ta t z < T := by
  obtain ⟨m,hm⟩ := Ordinary.Model.affine ht
  obtain ⟨μ,hμ⟩ := Ordinary.Model.constant_input hm
  have he := (Strip.Ta_pos ht).trans_eq m.readings.2.1.symm
  exact m.readings.2.1.symm.trans_lt (h m.varying μ hμ m.readings.1 he.le)

theorem AboveAffine.location (h : AboveAffine t z T) (ht : 0 < t) : Cap.higher t z T := by
  refine ⟨?_,?_,fun hz => (h.strict (Strip.reflected_hits ht hz).1).le⟩
  · intro hz
    have hp := (Strip.endpoints ht).1
    have hf : 0 ≤ TStar t := by unfold TStar; positivity
    exact h (Ordinary.Neutral.varying t) (2/9) (fun _ _ => rfl) hz.symm hf
  intro hz
  obtain ⟨v,μ,hc,hv,hh⟩ := endpoint ht
  exact hh.symm.trans_lt (h v μ hc (hv.trans hz.symm) hh.ge)

theorem Left.first (e : Left p.toWave γ) (ht : t ∈ Ioc 0 r) : AboveAffine t (p.z t) (p.T t) :=
  fun v _ hc hv _ => e.affine ht v hc hv.ge

theorem Right.above (u : Right q.toWave γ K d) (e : Left p.toWave γ)
    (he : p.z r = q.z r) (hf : p.T r ≤ q.T r) (ht : t ∈ Ioc 0 r) :
    AboveAffine t (q.z t) (q.T t) :=
  fun v _ hc => u.affine e he hf ht v hc


theorem rate_order {v w : Wave t} (ht : 0 < t) (he : v.z t = w.z t)
    (hv : ContinuousAt v.W 0) (hw : ContinuousAt w.W 0)
    (hi : ContinuousAt v.S 0) (hj : ContinuousAt w.S 0)
    (hz : ∀ᶠ x in 𝓝[<] t, w.z x ≤ v.z x)
    (hs : v.J t = w.J t → v.S 0 < w.S 0) : v.k t < w.k t := by
  have hf : ¬ ∀ᶠ x in 𝓝[<] t, w.k x < v.k x := by
    intro hh
    have hu := Wave.end_order (Wave.end_lim ht v.zc) (Wave.end_lim ht w.zc) he (by
      filter_upwards [Ioo_mem_nhdsLT ht,hh] with x hx hg
      rw [((v.zk hx).sub (w.zk hx)).deriv]
      exact sub_pos.mpr hg)
    obtain ⟨x,hx,hx'⟩ := (hz.and hu).exists
    exact hx'.not_ge hx
  rcases lt_trichotomy (v.k t) (w.k t) with hu|hu|hu
  · exact hu
  · have hg := v.zmem t ⟨ht,le_rfl⟩
    have hd : v.J t = w.J t := by
      apply mul_left_cancel₀ hg.1.ne'
      rw [Wave.k,Wave.k,← he] at hu
      linarith only [hu]
    have hh : v.kk t < w.kk t := by
      have hb : 0 < 1-v.z t^2 := by nlinarith only [hg.1,hg.2]
      rw [Wave.kk,Wave.kk,v.zero,w.zero,← he,← hu,← hd]
      linarith only [mul_pos (mul_pos hg.1 hb) (sub_pos.mpr (hs hd))]
    have h₁ := (v.kk_lim ht hv hi).eventually_lt (w.kk_lim ht hw hj) hh
    exact (hf (Wave.end_order (w.k_lim ht hw) (v.k_lim ht hv) hu.symm (by
      filter_upwards [Ioo_mem_nhdsLT ht,h₁] with x hx hg
      rw [((w.kd hx).sub (v.kd hx)).deriv]
      exact sub_pos.mpr hg))).elim
  exact (hf ((w.k_lim ht hw).eventually_lt (v.k_lim ht hv) hu)).elim

theorem Right.reference_rate (u : Right q.toWave γ K d) (e : ReferenceOrder p q γ d) (ht : t ∈ Ioo 0 r) (hz : q.z t < zStar t) :
    Closure.Motion.velocity (t,q.z t,Strip.Ta t (q.z t)) < deriv q.z t := by
  let hb := Ioo_subset_Ioc_self ht
  let w := q.toWave.take hb
  have hi : q.z t ∈ Ioo 0 (zStar t) := ⟨(q.zmem _ hb).1,hz⟩
  obtain ⟨m,hm⟩ := Ordinary.Model.affine (Strip.ordinary_hits ht.1 hi).1
  have a := (m.toMatch.affine_signs hm).1
  have b := (m.sign ht.1).1.mpr hz
  let μ := m.wave.S 0
  have hμ : μ < γ := (Ordinary.Model.slope b (m.regular_shape a)).1.trans_le e.lower
  have hc : ∀ s ∈ Ioo 0 t, m.wave.input s = μ := by
    intro s hs
    rw [m.wave.value _ hs]
    change deriv m.poly.W _ = deriv m.poly.W 0
    rw [(m.poly.W_deriv (m.poly.shape_pos (m.wave.Umem hs).1)).deriv,
      (m.poly.W_deriv (m.regular_shape a)).deriv]
    simp [Polynomial.shape,hm]
  have hu : ∀ s ∈ Ioo 0 t, w.z s ≤ m.wave.z s := by
    intro s hs
    by_contra! hn
    exact (hz.trans (e.above hb)).not_ge (u.reference_suffix e ht m.wave.toCurve hc m.readings.1 hs hn t ⟨le_rfl,ht.2⟩)
  have ha : m.wave.J t = w.J t → m.wave.S 0 < w.S 0 := by
    intro hj
    have hw : q.toWave.J t = m.wave.J t := by
      change m.wave.J t = q.W (q.U t-q.U t+q.U t)/q.toWave.speed t at hj
      simpa only [sub_add_cancel,Wave.J] using hj.symm
    change μ < q.S (0+q.U t)
    rw [zero_add,← q.value _ ht]
    by_contra! hn
    rcases le_or_gt (q.U t) d with hd|hd
    · exact e.companion ht a m.readings.1.symm hw hd (hn.trans hμ.le) (fun _ hx => (hc _ hx).le.trans hμ.le)
    apply m.readings.1.not_gt (w.toCurve.strict_forward m.wave.toCurve le_rfl ⟨ht.1,le_rfl⟩ (by simp) ?_)
    intro x hx
    rw [hc _ hx]
    exact (lt_of_not_ge (fun hh => hd.not_gt (u.descends ⟨hx.1,hx.2.trans ht.2⟩ ht hx.2 hh))).trans_le hn
  have hg := rate_order ht.1 (v := m.wave) (w := w) m.readings.1 (Ordinary.Model.Wc a)
    (q.toWave.take_W_cont ht) (Ordinary.Model.Sc a)
    (q.toWave.take_S_cont ht (u.smooth _ (Ioo_subset_Ioc_self (q.toWave.Umem ht))).continuousAt)
    (Filter.Eventually.mono (Ioo_mem_nhdsLT ht.1) hu) ha
  rwa [Ordinary.Model.k_end,Wave.k_take,← (q.toWave.zk ht).deriv] at hg

theorem Right.affine_rate (u : Right q.toWave γ K d) (e : Left p.toWave γ)
    (he : p.z r ≤ q.z r) (ht : t ∈ Ioo 0 r) (hz : q.z t < zStar t) :
    Closure.Motion.velocity (t,q.z t,Strip.Ta t (q.z t)) < deriv q.z t :=
  u.reference_rate (u.reference e he) ht hz


end FourCycles.Cubic.Reflected
