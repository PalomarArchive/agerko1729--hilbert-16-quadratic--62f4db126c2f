module

public import FourCycles.Duration
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Elapsed-time motion from a pair of kinetic-energy graphs

Invert each increasing clock, reverse the second and join at the
turn. The speed vanishes there, but the acceleration has the same
one-sided limit from the two legs. No smoothness of the force at
height zero is required.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FourCycles.Excursion

/-- Inverse of a continuous strictly increasing clock on a finite
closed interval. -/
private structure Inverse (a b : ℝ) (f : ℝ → ℝ) where
  x : ℝ → ℝ
  cont : ContinuousOn x (Icc (f a) (f b))
  range : MapsTo x (Icc (f a) (f b)) (Icc a b)
  interior : MapsTo x (Ioo (f a) (f b)) (Ioo a b)
  left : ∀ y ∈ Icc a b, x (f y) = y
  right : ∀ t ∈ Icc (f a) (f b), f (x t) = t

private theorem inverse_exists {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    Nonempty (Inverse a b f) := by
  classical
  have hs (t : ℝ) (ht : t ∈ Icc (f a) (f b)) : ∃ y ∈ Icc a b, f y = t :=
    intermediate_value_Icc hab h ht
  let x := fun t => if ht : t ∈ Icc (f a) (f b) then (hs t ht).choose else a
  have hx (t : ℝ) (ht : t ∈ Icc (f a) (f b)) : x t ∈ Icc a b ∧ f (x t) = t := by
    simp only [x, dif_pos ht]
    exact (hs t ht).choose_spec
  have hmap : MapsTo f (Icc a b) (Icc (f a) (f b)) := fun y hy =>
    ⟨hm.monotoneOn (left_mem_Icc.mpr hab) hy hy.1, hm.monotoneOn hy (right_mem_Icc.mpr hab) hy.2⟩
  have hleft (y : ℝ) (hy : y ∈ Icc a b) : x (f y) = y :=
    hm.injOn (hx _ (hmap hy)).1 hy (hx _ (hmap hy)).2
  refine ⟨⟨x, ?_, fun t ht => (hx t ht).1, ?_, hleft, fun t ht => (hx t ht).2⟩⟩
  · rw [continuousOn_iff_isClosed]
    intro s hs'
    refine ⟨f '' (Icc a b ∩ s),
      ((isCompact_Icc.inter_right hs').image_of_continuousOn (h.mono inter_subset_left)).isClosed,
      ?_⟩
    ext t
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨x t, ⟨(hx t h₂).1, h₁⟩, (hx t h₂).2⟩, h₂⟩
    · rintro ⟨⟨y, ⟨hy, hys⟩, rfl⟩, ht⟩
      exact ⟨by simpa only [mem_preimage, hleft y hy] using hys, ht⟩
  · intro t ht
    obtain ⟨hy, he⟩ := hx t (Ioo_subset_Icc_self ht)
    exact ⟨hy.1.lt_of_ne (fun e => ht.1.ne ((congrArg f e).trans he)),
      hy.2.lt_of_ne (fun e => ht.2.ne (he.symm.trans (congrArg f e)))⟩

theorem Leg.speed_deriv {a b ε : ℝ} {W : ℝ → ℝ} (v : Leg a b ε W) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt v.speed ((ε * v.speed x - W x) / v.speed x) x := by
  have hp := v.pos x hx
  have h := ((v.energy x hx).const_mul 2).sqrt (by positivity)
  have he : v.speed =ᶠ[𝓝 x] fun y => Real.sqrt (2 * (v.speed y ^ 2 / 2)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [show 2 * (v.speed y ^ 2 / 2) = v.speed y ^ 2 by ring, Real.sqrt_sq (v.pos y hy).le]
  convert! h.congr_of_eventuallyEq he using 1
  rw [show 2 * (v.speed x ^ 2 / 2) = v.speed x ^ 2 by ring, Real.sqrt_sq hp.le]
  field_simp

private theorem inverse_deriv {a b ε : ℝ} {W : ℝ → ℝ} (v : Leg a b ε W)
    (i : Inverse a b v.clock) {t : ℝ} (ht : t ∈ Ioo (v.clock a) (v.clock b)) :
    HasDerivAt i.x (v.speed (i.x t)) t ∧
      HasDerivAt (v.speed ∘ i.x) (ε * v.speed (i.x t) - W (i.x t)) t := by
  have hm := Icc_mem_nhds ht.1 ht.2
  have hx := i.interior ht
  have hp := v.pos _ hx
  have hi : HasDerivAt i.x (v.speed (i.x t)) t := by
    have h := HasDerivAt.of_local_left_inverse (i.cont.continuousAt hm)
      (v.time _ hx) (by positivity) (by filter_upwards [hm] with s hs; exact i.right s hs)
    simpa only [one_div, inv_inv] using h
  exact ⟨hi, by simpa only [div_mul_cancel₀ _ hp.ne'] using (v.speed_deriv hx).comp t hi⟩

private theorem join_cont {a c b : ℝ} {f g h : ℝ → ℝ} (ha : a ≤ c) (hb : c ≤ b)
    (hf : ContinuousOn f (Icc a c)) (hg : ContinuousOn g (Icc c b))
    (hl : ∀ t ≤ c, h t = f t) (hr : ∀ t, c ≤ t → h t = g t) :
    ContinuousOn h (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ha hb]
  exact (hf.congr fun t ht => hl t ht.2).union_of_isClosed
    (hg.congr fun t ht => hr t ht.1) isClosed_Icc isClosed_Icc

private theorem extend_join {a c b : ℝ} {f g : ℝ → ℝ} (ha : a < c) (hb : c < b)
    (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (hd : ∀ t ∈ Ioo a b, t ≠ c → HasDerivAt f (g t) t) :
    ∀ t ∈ Ioo a b, HasDerivAt f (g t) t := by
  intro t ht
  rcases eq_or_ne t c with he | he
  swap
  · exact hd t ht he
  subst t
  have hl (x : ℝ) (hx : x ∈ Ioo a c) := hd x ⟨hx.1, hx.2.trans hb⟩ hx.2.ne
  have hr (x : ℝ) (hx : x ∈ Ioo c b) := hd x ⟨ha.trans hx.1, hx.2⟩ hx.1.ne'
  have A : HasDerivWithinAt f (g c) (Iic c) c := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun x hx => (hl x hx).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT ha)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT ha] with x hx
    exact (hl x hx).deriv.symm
  have B : HasDerivWithinAt f (g c) (Ici c) c := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun x hx => (hr x hx).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT hb)
    apply (hg.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    exact (hr x hx).deriv.symm
  simpa using A.union B

/-- The graph data alone reconstruct both the position and velocity
on the full duration. -/
theorem Flight.has_motion {W : ℝ → ℝ} (v : Flight W) : Nonempty (Motion v) := by
  obtain ⟨i⟩ := inverse_exists v.h_pos.le v.p.ctime v.p.clock_incr
  obtain ⟨j⟩ := inverse_exists v.h_pos.le v.n.ctime v.n.clock_incr
  let c := v.p.clock v.h
  let b := v.duration
  let f := fun t : ℝ => b - t
  have h₀ : 0 ∈ Icc 0 v.h := ⟨le_rfl, v.h_pos.le⟩
  have hh : v.h ∈ Icc 0 v.h := ⟨v.h_pos.le, le_rfl⟩
  have hc : 0 < c := by simpa only [v.p_zero] using v.p.clock_incr h₀ hh v.h_pos
  have hn : 0 < v.n.clock v.h := by simpa only [v.n_zero] using v.n.clock_incr h₀ hh v.h_pos
  have hb : c < b := by unfold b c Flight.duration; linarith
  have he : f c = v.n.clock v.h := by unfold f c b Flight.duration; ring
  have hf (t : ℝ) : HasDerivAt f (-1) t := (hasDerivAt_id' t).const_sub b
  have hm : MapsTo f (Icc c b) (Icc (v.n.clock 0) (v.n.clock v.h)) := by
    intro t ht
    rw [v.n_zero, ← he]
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hm' : MapsTo f (Ioo c b) (Ioo (v.n.clock 0) (v.n.clock v.h)) := by
    intro t ht
    rw [v.n_zero, ← he]
    exact ⟨sub_pos.mpr ht.2, sub_lt_sub_left ht.1 b⟩
  let X := fun t => if t ≤ c then i.x t else j.x (f t)
  let V := fun t => if t ≤ c then v.p.speed (i.x t) else -v.n.speed (j.x (f t))
  have hix : i.x c = v.h := i.left v.h hh
  have hjx : j.x (f c) = v.h := by rw [he, j.left v.h hh]
  have hxl (t : ℝ) (ht : t ≤ c) : X t = i.x t := ite_eq_left ht
  have hvl (t : ℝ) (ht : t ≤ c) : V t = v.p.speed (i.x t) := ite_eq_left ht
  have hxr (t : ℝ) (ht : c ≤ t) : X t = j.x (f t) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hxl _ le_rfl, hix, hjx]
    · exact ite_eq_right ht.not_ge
  have hvr (t : ℝ) (ht : c ≤ t) : V t = -v.n.speed (j.x (f t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hvl _ le_rfl, hix, hjx, v.p_rest, v.n_rest, neg_zero]
    · exact ite_eq_right ht.not_ge
  have hfcont : ContinuousOn f (Icc c b) := fun t _ => (hf t).continuousAt.continuousWithinAt
  have hxcont : ContinuousOn X (Icc 0 b) := by
    apply join_cont hc.le hb.le _ (j.cont.comp hfcont hm) hxl hxr
    simpa only [v.p_zero] using i.cont
  have hvcont : ContinuousOn V (Icc 0 b) := by
    apply join_cont hc.le hb.le _ ((v.n.cont.comp j.cont j.range).comp hfcont hm).neg hvl hvr
    simpa only [v.p_zero] using! v.p.cont.comp i.cont i.range
  have xrange : MapsTo X (Ioo 0 b) (Ioc 0 v.h) := by
    intro t ht
    rcases lt_trichotomy t c with hl | heq | hr
    · rw [hxl t hl.le]
      exact Ioo_subset_Ioc_self (i.interior ⟨v.p_zero.symm ▸ ht.1, hl⟩)
    · rw [heq, hxl c le_rfl, hix]
      exact ⟨v.h_pos, le_rfl⟩
    · rw [hxr t hr.le]
      exact Ioo_subset_Ioc_self (j.interior (hm' ⟨hr, ht.2⟩))
  let G := fun t => -V t - W (X t)
  have hgc : ContinuousAt G c :=
    (hvcont.continuousAt (Icc_mem_nhds hc hb)).neg.sub
      ((v.continuous.comp (hxcont.mono Ioo_subset_Icc_self) xrange).continuousAt (Ioo_mem_nhds hc hb))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 b) (hne : t ≠ c) :
      HasDerivAt X (V t) t ∧ HasDerivAt V (G t) t := by
    rcases hne.lt_or_gt with hl | hr
    · have hu : t ∈ Ioo (v.p.clock 0) (v.p.clock v.h) := ⟨v.p_zero.symm ▸ ht.1, hl⟩
      obtain ⟨hx, hv⟩ := inverse_deriv v.p i hu
      have ex : X =ᶠ[𝓝 t] i.x := (eventually_lt_nhds hl).mono (fun y hy => hxl y hy.le)
      have ev : V =ᶠ[𝓝 t] v.p.speed ∘ i.x :=
        (eventually_lt_nhds hl).mono (fun y hy => hvl y hy.le)
      dsimp only [G]
      rw [hxl t hl.le, hvl t hl.le]
      exact ⟨hx.congr_of_eventuallyEq ex, by simpa only [neg_one_mul] using hv.congr_of_eventuallyEq ev⟩
    · obtain ⟨hx, hv⟩ := inverse_deriv v.n j (hm' ⟨hr, ht.2⟩)
      have ex : X =ᶠ[𝓝 t] j.x ∘ f := (eventually_gt_nhds hr).mono (fun y hy => hxr y hy.le)
      have ev : V =ᶠ[𝓝 t] -((v.n.speed ∘ j.x) ∘ f) :=
        (eventually_gt_nhds hr).mono (fun y hy => hvr y hy.le)
      dsimp only [G]
      rw [hxr t hr.le, hvr t hr.le]
      constructor
      · simpa only [mul_neg_one] using (hx.comp t (hf t)).congr_of_eventuallyEq ex
      · simpa only [mul_neg_one, neg_neg, one_mul] using (hv.comp t (hf t)).neg.congr_of_eventuallyEq ev
  have hxc := hxcont.continuousAt (Icc_mem_nhds hc hb)
  have hvc := hvcont.continuousAt (Icc_mem_nhds hc hb)
  refine ⟨⟨X, V, hxcont, ?_, ?_, extend_join hc hb hxc hvc (fun t ht he => (hd t ht he).1),
    extend_join hc hb hvc hgc (fun t ht he => (hd t ht he).2)⟩⟩
  · intro y hy
    rw [hxl _ (v.p.clock_incr.monotoneOn hy hh hy.2), i.left y hy]
  · intro y hy
    have ht : c ≤ v.duration - v.n.clock y := by
      have := v.n.clock_incr.monotoneOn hy hh hy.2
      unfold c Flight.duration
      linarith
    rw [hxr _ ht, show f (v.duration - v.n.clock y) = v.n.clock y by unfold f b; ring,
      j.left y hy]

end FourCycles.Excursion
