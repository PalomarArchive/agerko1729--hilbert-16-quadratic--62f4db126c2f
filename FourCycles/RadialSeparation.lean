module

public import FourCycles.NestAnnulus

@[expose] public section

/-!
# Strictly rotated periodic boundaries

A transverse vector field which always points out of a periodic disk
cannot meet its boundary along another closed curve. At horizontal
tangencies the separation uses the extremal ordinate. Interchanging
the two fields provides the other orientation.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.RadialSeparation
open Perko.Chart (frame height)
variable {F G : Field} {m : Plane}

structure Around (L : Loop F) (m : Plane) : Prop where
  encloses : Surrounds (range L.z) m
  zero : F.eval m = 0
  pos : 0 < F.Y.dx m
  hor : F.T frame.v = 0

namespace Around
variable {L : Loop F} (h : Around L m)
include h

theorem slope (t : ℝ) : 0 < frame.slope F (L.z t).2 := by
  simpa only [height] using pos_of_mul_pos_right (frame.slope_aligned h.hor L h.encloses h.zero t) h.pos.le

theorem angular {z : Plane} (hz : z ∈ range L.z) : 0 < wedge (z-m) (F.eval z) :=
  pos_of_mul_pos_right (frame.chords_angular h.hor L h.encloses h.zero
    (frame.orbit_subset_chords _ hz) (fun he => h.encloses.1 (he ▸ hz))) h.pos.le

theorem normal {t : ℝ} {q : Plane} (he : q.2 = (L.z t).2) :
    (F.eval q).2 = frame.slope F q.2 * (q.1 - (frame.foot F q.2).1) := by
  have hv := he.symm ▸ h.slope t
  simpa only [height,NestAnnulus.abscissa] using
    frame.normal_from_foot h.hor (p := q) (height q) hv.ne'

theorem side {q : Plane} {t : ℝ} (he : q.2 = (L.z t).2) (hne : q.1 ≠ (L.z t).1)
    (hp : 0 < (F.eval q).2*(F.eval (L.z t)).2) :
    q ∉ range L.z ∧ (q ∈ frame.chords L ↔ (q.1-(L.z t).1)*(F.eval (L.z t)).2 < 0) := by
  obtain ⟨s⟩ := frame.nonempty_span L h.hor
  have hv := h.slope t
  have eqn {u : ℝ} (hu : (L.z u).2 = (L.z t).2)
      (hk : 0 < (F.eval (L.z u)).2*(F.eval (L.z t)).2) : (L.z u).1 = (L.z t).1 :=
    congrArg Prod.fst (s.same_side (by simpa using hu) (by simpa using hk))
  constructor
  · rintro ⟨u,rfl⟩
    exact hne (eqn he hp)
  constructor
  · rintro ⟨u,v,hu,hv',hl,hr⟩
    simp only [height,NestAnnulus.abscissa] at hu hv' hl hr
    rcases mul_pos_iff.mp hp with ⟨hq,ht⟩ | ⟨hq,ht⟩
    · have ha : 0 < (F.eval (L.z v)).2 := by
        rw [h.normal (hv'.trans he),hv']
        rw [h.normal he] at hq
        exact hq.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) (he.symm ▸ hv.le))
      rw [eqn (hv'.trans he) (mul_pos ha ht)] at hr
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (hr.lt_of_ne hne)) ht
    have ha : (F.eval (L.z u)).2 < 0 := by
      rw [h.normal (hu.trans he),hu]
      rw [h.normal he] at hq
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) (he.symm ▸ hv.le)).trans_lt hq
    rw [eqn (hu.trans he) (mul_pos_of_neg_of_neg ha ht)] at hl
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hl.lt_of_ne hne.symm)) ht
  intro hx
  have hn := h.normal he
  refine frame.toward_foot h.hor L (t := t) (by simpa using he.symm) ?_
  simp only [height,NestAnnulus.abscissa]
  rw [hn] at hp
  rcases mul_pos_iff.mp hp with ⟨hq,ht⟩ | ⟨hq,ht⟩
  · exact mul_pos (sub_pos.mpr (sub_neg.mp (neg_of_mul_neg_left hx ht.le)))
      (pos_of_mul_pos_right hq (he.symm ▸ hv.le))
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (sub_pos.mp (pos_of_mul_neg_left hx ht.le)))
    (neg_of_mul_neg_right hq (he.symm ▸ hv.le))

theorem regular {z : ℝ → Plane} {s t : ℝ} {v : Plane} (hz : HasDerivAt z v t)
    (he : z t = L.z s) (hn : (F.eval (L.z s)).2 ≠ 0) (hw : 0 < wedge v (F.eval (z t))) :
    (∀ᶠ u in 𝓝[>] t, z u ∉ frame.chords L) ∧
    (∀ᶠ u in 𝓝[<] t, z u ∈ frame.chords L \ range L.z) := by
  let Y := fun u => (L.z u).2
  let V := fun u => (F.eval (L.z u)).2
  let X := fun u => (L.z u).1
  have hc : Continuous V := (F.smooth.continuous.comp L.continuous).snd
  have hd : HasStrictDerivAt Y (V s) s := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Eventually.of_forall fun u => (L.ode u).snd) hc.continuousAt
  let g := hd.localInverse Y (V s) s hn
  let f := fun u => g (z u).2
  have hs : f t = s := by
    unfold f
    rw [he]
    exact (hd.eventually_left_inverse hn).self_of_nhds
  have hg : HasDerivAt g (V s)⁻¹ (z t).2 := by rw [he];exact (hd.to_localInverse hn).hasDerivAt
  have hf : HasDerivAt f ((V s)⁻¹*v.2) t := hg.comp t hz.snd
  have hx : HasDerivAt X (F.eval (L.z s)).1 (f t) := by rw [hs];exact (L.ode s).fst
  let q := fun u => ((z u).1-X (f u))*V s
  have hq : q t = 0 := by simp [q,hs,he,X]
  have hq' : 0 < deriv q t := by
    have hp : HasDerivAt q (wedge v (F.eval (z t))) t := by
      have hd' : HasDerivAt (fun u => (z u).1) v.1 t := hz.fst
      refine ((hd'.sub (hx.comp t hf)).mul_const _).congr_deriv ?_
      rw [he]
      unfold V wedge
      field_simp
    rwa [hp.deriv]
  have hy := hd.eventually_right_inverse hn
  change ∀ᶠ y in 𝓝 (L.z s).2, Y (g y) = y at hy
  rw [←he] at hy
  have ha : ∀ᶠ u in 𝓝 t, 0 < (F.eval (z u)).2*V (f u) ∧ 0 < V s*V (f u) := by
    have hp := hc.continuousAt.comp hf.continuousAt
    have h₁ := ((F.smooth.continuous.continuousAt.comp hz.continuousAt).snd.mul hp)
    have h₂ := hp.const_mul (V s)
    have hv : 0 < V s*V s := mul_self_pos.mpr hn
    exact (h₁.eventually_mem (Ioi_mem_nhds (by simpa [V,he,hs] using hv))).and
      (h₂.eventually_mem (Ioi_mem_nhds (by simpa [hs] using hv)))
  have hm : ∀ᶠ u in 𝓝 t, u ≠ t → z u ∉ range L.z ∧ (z u ∈ frame.chords L ↔ u < t) := by
    filter_upwards [ha,hz.continuousAt.snd.eventually hy,
      eventually_nhdsWithin_sign_eq_of_deriv_pos hq' hq] with u hu hu' hv hn'
    have hiff : q u < 0 ↔ u < t := by rw [←sign_eq_neg_one_iff,hv,sign_eq_neg_one_iff,sub_neg]
    have hnq : q u ≠ 0 := by
      rcases lt_or_gt_of_ne hn' with hh | hh
      · exact (hiff.mpr hh).ne
      exact (sign_eq_one_iff.mp (hv.trans (sign_pos (sub_pos.mpr hh)))).ne'
    obtain ⟨h₁,h₂⟩ := h.side (t := f u) hu'.symm (sub_ne_zero.mp (left_ne_zero_of_mul hnq)) hu.1
    refine ⟨h₁,h₂.trans (?_ : _ ↔ u < t)⟩
    rw [←hiff]
    change ((z u).1-X (f u))*V (f u) < 0 ↔ ((z u).1-X (f u))*V s < 0
    rcases mul_pos_iff.mp hu.2 with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
    · simp [mul_neg_iff,h₃,h₄,h₃.not_gt,h₄.not_gt]
    simp [mul_neg_iff,h₃,h₄,h₃.not_gt,h₄.not_gt]
  constructor
  · filter_upwards [eventually_mem_nhdsWithin,hm.filter_mono nhdsWithin_le_nhds] with u hu hv
    exact fun h => hu.not_gt ((hv hu.ne').2.mp h)
  filter_upwards [eventually_mem_nhdsWithin,hm.filter_mono nhdsWithin_le_nhds] with u hu hv
  exact ⟨(hv hu.ne).2.mpr hu,(hv hu.ne).1⟩

theorem exits {z : ℝ → Plane} {s t : ℝ} {v : Plane} (hz : HasDerivAt z v t)
    (he : z t = L.z s) (hw : 0 < wedge v (F.eval (z t))) :
    ∀ᶠ u in 𝓝[>] t, z u ∉ frame.chords L := by
  by_cases hn : (F.eval (L.z s)).2 ≠ 0
  · exact (h.regular hz he hn hw).1
  push Not at hn
  have hv : 0 < v.2*((L.z s).2-m.2) := by
    have hu := h.angular (mem_range_self s)
    rw [he,wedge,hn] at hw
    rw [wedge,hn] at hu
    have hpos := mul_pos hw hu
    simp only [mul_zero,zero_sub,Prod.snd_sub] at hpos
    apply pos_of_mul_pos_left _ (sq_nonneg (F.eval (L.z s)).1)
    linarith only [hpos]
  let q := fun u => ((z u).2-(L.z s).2)*((L.z s).2-m.2)
  have hd' : HasDerivAt (fun u => (z u).2) v.2 t := hz.snd
  have hd : HasDerivAt q (v.2*((L.z s).2-m.2)) t := (hd'.sub_const _).mul_const _
  have hp := eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.symm ▸ hv)
    (show q t = 0 by simp [q,he])
  obtain ⟨a⟩ := frame.nonempty_span L h.hor
  have hm := a.mark_bounds h.encloses
  simp only [height] at hm
  filter_upwards [eventually_mem_nhdsWithin,hp.filter_mono nhdsWithin_le_nhds] with u hu hd'
  have hpos := sign_eq_one_iff.mp (hd'.trans (sign_pos (sub_pos.mpr hu)))
  rintro ⟨k,_,hk,_⟩
  simp only [height] at hk
  unfold q at hpos
  rw [←hk] at hpos
  rcases a.extreme (t := s) (by simpa using hn) with h₁ | h₁ <;> rw [h₁] at hpos
  · exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by simpa using a.lo k))
      (sub_nonpos.mpr hm.1.le))
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by simpa using a.hi k))
    (sub_nonneg.mpr hm.2.le))

theorem no_regular {z : ℝ → Plane} {T : ℝ} (hp : Function.Periodic z T) (ht : 0 < T)
    (hc : Continuous z)
    (hw : ∀ t, z t ∈ range L.z → ∃ v, HasDerivAt z v t ∧ 0 < wedge v (F.eval (z t)))
    {s t : ℝ} (he : z t = L.z s) : (F.eval (z t)).2 = 0 := by
  by_contra hn
  let K := frame.chords L \ range L.z
  obtain ⟨v,hv,hv'⟩ := hw _ ⟨s,he.symm⟩
  have hr := (h.regular hv he (he ▸ hn) hv').2
  obtain ⟨u,hu,hu'⟩ := ((show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo (t-T) t from
    Ioo_mem_nhdsLT (sub_lt_self t ht)).and hr).exists
  have h₀ : z (t-T) ∉ K := by
    intro h'
    exact h'.2 ⟨s,he.symm.trans (by simpa using hp (t-T))⟩
  let C := Icc (t-T) u ∩ z ⁻¹' Kᶜ
  have hC : IsCompact C := isCompact_Icc.inter_right ((frame.open_disk h.hor L).isClosed_compl.preimage hc)
  obtain ⟨y,hy,hm⟩ := hC.exists_isMaxOn ⟨t-T,⟨le_rfl,hu.1.le⟩,h₀⟩ continuous_id.continuousOn
  have hy' : y < u := hy.1.2.lt_of_ne fun e => hy.2 (e.symm ▸ hu')
  have hi : ∀ᶠ w in 𝓝[>] y, z w ∈ frame.chords L := by
    filter_upwards [Ioo_mem_nhdsGT hy'] with w hw
    by_contra hn
    exact hw.1.not_ge (hm (a := w) ⟨⟨hy.1.1.trans hw.1.le,hw.2.le⟩,fun h => hn h.1⟩)
  have himem := (frame.chords_compact L).isClosed.mem_of_tendsto
    (hc.continuousAt.continuousWithinAt (s := Ioi y)) hi
  have hhit : z y ∈ range L.z := by by_contra hn;exact hy.2 ⟨himem,hn⟩
  obtain ⟨d,hd,hd'⟩ := hw _ hhit
  obtain ⟨s',hs'⟩ := hhit
  obtain ⟨_,h₁,h₂⟩ := (hi.and (h.exits hd hs'.symm hd')).exists
  exact h₂ h₁

end Around

theorem disjoint {L : Loop F} {M : Loop G} (hl : Around L m) (hm : Around M m)
    (hw : ∀ z ∈ range L.z, z ∈ range M.z → 0 < wedge (G.eval z) (F.eval z)) :
    Disjoint (range L.z) (range M.z) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hv := hw z hz hz'
  obtain ⟨s,hs⟩ := hz
  obtain ⟨t,ht⟩ := hz'
  have h₁ := hl.no_regular M.per M.pos M.continuous
    (fun u hu => ⟨_,M.ode _,hw _ hu (mem_range_self _)⟩) (ht.trans hs.symm)
  let f := fun u => L.z (-u)
  have hp : Function.Periodic f L.T := by
    intro u
    unfold f
    rw [←L.per (-(u+L.T)),show -(u+L.T)+L.T = -u by ring]
  have hd (u : ℝ) (hu : f u ∈ range M.z) : ∃ v, HasDerivAt f v u ∧ 0 < wedge v (G.eval (f u)) := by
    refine ⟨-F.eval (f u),?_,?_⟩
    · simpa only [Function.comp_def,id_eq,neg_one_smul] using! (L.ode _).scomp u (hasDerivAt_id u).neg
    have h := hw _ (mem_range_self (-u)) hu
    dsimp [wedge,f] at h ⊢
    linarith only [h]
  have hf : f (-s) = z := by simpa [f] using hs
  have h₂ := hm.no_regular hp L.pos (L.continuous.comp continuous_neg) hd (hf.trans ht.symm)
  rw [ht] at h₁
  rw [hf] at h₂
  simp [wedge,h₁,h₂] at hv

end FourCycles.RadialSeparation
