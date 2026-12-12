module

public import FourCycles.SwingFill

@[expose] public section

/-! # Continuing a swing with prescribed landing energy (§6.3) -/
namespace FourCycles.Shooting.Strip
open Set Filter
open scoped Topology NNReal
noncomputable section

variable {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {R A : ℝ} (s : Strip a b R A)
include s

theorem launch_bound (hr : 0 ≤ R) : ∃ D : ℝ, ∀ t ∈ Icc 0 R, ∀ {E H : ℝ}
    (w : Swing a (b t) E H), w.h ≤ A → E ≤ D := by
  have ht : (0:ℝ) ∈ Icc 0 R := ⟨le_rfl,hr⟩
  have ha : ContinuousOn (-a) (Icc 0 A) := fun _ h =>
    (s.smooth 0 ht _ h).1.continuousAt.neg.continuousWithinAt
  have hb : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ Icc 0 A) :=
    fun _ h => (s.smooth _ h.1 _ h.2).2.continuousAt.continuousWithinAt
  obtain ⟨k,hk⟩ := (isCompact_Icc.image_of_continuousOn ha.nnnorm).bddAbove
  obtain ⟨l,hl⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hb.nnnorm).bddAbove
  let K := max A.toNNReal (max k l)
  have hK : A ≤ (K:ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (le_max_left _ _))
  refine ⟨(1+2*(K:ℝ)^2)^2,?_⟩
  intro t ht E H w hw
  have hu := w.u.bounds w.pos (hw.trans hK) (by
    intro x hx
    have hx' := Icc_subset_Icc_right hw hx
    exact ⟨(hk ⟨x,hx',rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hl ⟨(t,x),⟨ht,hx'⟩,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
  have hv := (hu.1 0).2
  rwa [w.u.flat_eq (left_mem_Icc.mpr w.pos.le),w.first] at hv

theorem land_closed (hr : 0 ≤ R) (ha : ∀ x∈Ioc 0 A, 0<a x)
    {H : ℝ → ℝ} (hc : ContinuousOn H (Icc 0 R)) (hp : ∀ l∈Icc 0 R, 0 < H l) :
    IsClosed {t | t ∈ Icc 0 R ∧ ∃ E, ∃ w : Swing a (b t) E (H t), w.h ≤ A} := by
  have hne : (Icc (0:ℝ) R).Nonempty := ⟨0,le_rfl,hr⟩
  obtain ⟨l,hl,hl'⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨r,_,hr'⟩ := isCompact_Icc.exists_isMaxOn hne hc
  obtain ⟨D,hD⟩ := s.launch_bound hr
  apply IsSeqClosed.isClosed
  intro u t hu ht
  have hU : ∀ n, u n ∈ Icc 0 R := fun _ => (hu _).1
  have ht' := isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hU)
  choose E w hw using (fun n => (hu n).2)
  have he (n : ℕ) : H (u n) < E n := by
    have hd := (w n).loss_anti (fun x hx => ha _ ⟨hx.1,hx.2.le.trans (hw n)⟩)
      (left_mem_Icc.mpr (w n).pos.le) (right_mem_Icc.mpr (w n).pos.le) (w n).pos
    rw [(w n).loss_start,(w n).loss_end] at hd
    exact sub_pos.mp hd
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n, E n ∈ Icc 0 D from fun n => ⟨(w n).positive.1.le,hD _ (hU n) _ (hw n)⟩)
  have ht'' := ht.comp hφ.tendsto_atTop
  have hpt := ht''.prodMk_nhds hz
  have hv (n : ℕ) : (u n,E n) ∈ admissible a b R A (H l) (H r) :=
    ⟨hU n,(hl' (hU n)).trans (he n).le,_,w n,⟨hl' (hU n),hr' (hU n)⟩,hw n⟩
  obtain ⟨_,_,J,v,_,hv⟩ := (s.closed (hp l hl)).mem_of_tendsto hpt
    (Eventually.of_forall fun n => hv (φ n))
  have hg := (v.smooth (p := (t,z)) ((s.smooth _ ht').of_le hv)).1.continuousAt.tendsto.comp hpt
  have hh := (hc t ht').tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht'',Eventually.of_forall fun n => hU (φ n)⟩)
  have heq : J = H t := v.output.symm.trans (tendsto_nhds_unique hg
    (hh.congr' (Eventually.of_forall fun n => (w (φ n)).output.symm)))
  subst J
  exact ⟨ht',z,v,hv⟩

theorem along (hr : 0 ≤ R) (ha : ∀ x∈Ioc 0 A, 0<a x)
    {H : ℝ → ℝ} (hc : ContinuousOn H (Icc 0 R)) (hp : ∀ l∈Icc 0 R, 0 < H l)
    (first : ∃ E, ∃ v : Swing a (b 0) E (H 0), v.h ≤ A)
    (inward : ∀ l∈Ico 0 R, ∀ E (v : Swing a (b l) E (H l)), v.h ≤ A →
      ∀ᶠ u in 𝓝[>] l, ∃ E', ∃ w : Swing a (b u) E' (H u), w.h ≤ A) :
    ∀ l∈Icc 0 R, ∃ E', ∃ v : Swing a (b l) E' (H l), v.h ≤ A := by
  intro l hl
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := l)).inter_right (s.land_closed hr ha hc hp)
  obtain ⟨x,⟨hx,_,E,v,hv⟩,hmax⟩ := hk.exists_isMaxOn
    ⟨0,⟨le_rfl,hl.1⟩,⟨le_rfl,hr⟩,first⟩ continuous_id.continuousOn
  rcases hx.2.eq_or_lt with rfl|hh
  · exact ⟨E,v,hv⟩
  obtain ⟨y,hy,hw⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hh)
    (inward _ ⟨hx.1,hh.trans_le hl.2⟩ E v hv)).exists
  have hy' : y∈Icc 0 l := ⟨hx.1.trans hy.1.le,hy.2.le⟩
  exact (hy.1.not_ge (hmax ⟨hy',Icc_subset_Icc_right hl.2 hy',hw⟩)).elim

end
end FourCycles.Shooting.Strip
