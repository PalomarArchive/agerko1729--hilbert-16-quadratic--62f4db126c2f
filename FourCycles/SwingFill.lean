module

public import FourCycles.SwingLimit
public import FourCycles.SwingTrial

@[expose] public section

/-!
# Filling a launch interval and continuing a strengthened force

At a limiting point both launch and landing are bounded away
from zero. Compactness and the restoring signs then give a
regular swing, so the analytic local continuation applies again.
-/

namespace FourCycles.Shooting
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {R A c d E H : ℝ}

structure Strip (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (R A : ℝ) : Prop where
  smooth : ∀ s ∈ Icc 0 R, Smooth a b s A
  signs : ∀ s ∈ Icc 0 R, Signs a (b s) A

def admissible (a : ℝ → ℝ) (b : ℝ → ℝ → ℝ) (R A c d : ℝ) : Set Plane :=
  {q | q.1 ∈ Icc 0 R ∧ c ≤ q.2 ∧ ∃ (H : ℝ) (v : Swing a (b q.1) q.2 H), H ∈ Icc c d ∧ v.h ≤ A}

namespace Strip
variable (s : Strip a b R A)
include s

theorem closed (hc : 0 < c) : IsClosed (admissible a b R A c d) := by
  apply IsSeqClosed.isClosed
  intro x p hx hp
  have hr := isClosed_Icc.mem_of_tendsto hp.fst_nhds (Eventually.of_forall fun n => (hx n).1)
  have he := ge_of_tendsto hp.snd_nhds (Eventually.of_forall fun n => (hx n).2.1)
  choose H w hw₁ hw₂ using fun n => (hx n).2.2
  let y := fun n => (H n,(w n).h)
  obtain ⟨q,hq,φ,hφ,ht⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (show ∀ n, y n ∈ Icc c d ×ˢ Icc 0 A from fun n => ⟨hw₁ n,(w n).pos.le,hw₂ n⟩)
  have ha : ContinuousOn a (Icc 0 A) := fun _ h => (s.smooth _ hr _ h).1.continuousAt.continuousWithinAt
  have hb : ContinuousOn (Function.uncurry b) (Icc 0 R ×ˢ Icc 0 A) :=
    fun _ h => (s.smooth _ h.1 _ h.2).2.continuousAt.continuousWithinAt
  have hv := hp.comp hφ.tendsto_atTop
  have hm (n : ℕ) : (w (φ n)).h ∈ Ioc 0 A := ⟨(w _).pos,hw₂ _⟩
  have hn (n : ℕ) : (x (φ n)).1 ∈ Icc 0 R := (hx _).1
  have hu : Tendsto (fun n => (w (φ n)).u.u 0) atTop (𝓝 p.2) := by
    exact hv.snd_nhds.congr' (Eventually.of_forall fun n => (w (φ n)).first.symm)
  have hj : Tendsto (fun n => (w (φ n)).v.u 0) atTop (𝓝 q.1) := by
    exact ht.fst_nhds.congr' (Eventually.of_forall fun n => (w (φ n)).last.symm)
  obtain ⟨u,_⟩ := shadow (fun n => (w (φ n)).u) hn hm hv.fst_nhds ht.snd_nhds hu ha.neg hb
  obtain ⟨v,_⟩ := shadow (fun n => (w (φ n)).v) hn hm hv.fst_nhds ht.snd_nhds hj ha hb
  have hs := (s.smooth _ hr).of_le hq.2.2
  obtain ⟨z,hz⟩ := (s.signs _ hr).realize hq.2 (hc.trans_le he) (hc.trans_le hq.1.1) u v
    (fun _ hx => (hs _ hx).1.continuousAt)
    (fun _ hx => (hs _ hx).2.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
  exact ⟨hr,he,q.1,z,hq.1,hz.trans_le hq.2.2⟩

theorem path (hc : 0 < c) {l r : ℝ} (hl : l ≤ r) {f : ℝ → Plane} (hf : Continuous f)
    (h₀ : f l ∈ admissible a b R A c d)
    (hg : ∀ y ∈ Ioc l r, Nonempty (Swing a (b (f y).1) (f y).2 (M a b (f y))) →
      f y ∈ admissible a b R A c d) : f r ∈ admissible a b R A c d := by
  have hk := (isCompact_Icc (a := l) (b := r)).inter_right ((s.closed (d := d) hc).preimage hf)
  obtain ⟨x,⟨hx,hs⟩,hmax⟩ := hk.exists_isMaxOn ⟨l,left_mem_Icc.mpr hl,h₀⟩ continuous_id.continuousOn
  rcases hx.2.lt_or_eq with hh | rfl
  swap
  · exact hs
  obtain ⟨ht,_,H,v,_,hv⟩ := hs
  have h₁ := hf.continuousAt.tendsto.eventually (v.smooth ((s.smooth _ ht).of_le hv)).2
  obtain ⟨y,hy,hw⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hh)
    (h₁.filter_mono nhdsWithin_le_nhds)).exists
  have h₂ : y ∈ Ioc l r := ⟨hx.1.trans_lt hy.1,hy.2.le⟩
  exact (hy.1.not_ge (hmax ⟨Ioc_subset_Icc_self h₂,hg _ h₂ hw⟩)).elim

variable {x y X Y t : ℝ}

theorem fill (ht : t ∈ Icc 0 R) (u : Swing a (b t) x X) (v : Swing a (b t) y Y)
    (hh : v.h ≤ A) (h : E ∈ Icc x y) : ∃ w : Swing a (b t) E (M a b (t,E)), w.h ≤ A := by
  let c := min x X
  have hc : 0 < c := lt_min u.positive.1 u.positive.2
  have hs : (t,x) ∈ admissible a b R A c Y :=
    ⟨ht,min_le_left _ _,X,u,⟨min_le_right _ _,v.order u (h.1.trans h.2)⟩,(v.size u (h.1.trans h.2)).trans hh⟩
  have hg := s.path hc h.1 (f := fun z => (t,z)) (continuous_const.prodMk continuous_id) hs (by
    rintro z hz ⟨w⟩
    exact ⟨ht,(min_le_left _ _).trans hz.1.le,_,w,⟨(min_le_right _ _).trans (w.order u hz.1.le),
      v.order w (hz.2.trans h.2)⟩,(v.size w (hz.2.trans h.2)).trans hh⟩)
  obtain ⟨_,_,H,w,_,hw⟩ := hg
  rw [show M a b (t,E) = H from w.output]
  exact ⟨w,hw⟩

theorem strengthen (ht : t ∈ Icc 0 R) (v : Swing a (b 0) E H) (hh : v.h ≤ A)
    (ha : ∀ x ∈ Ioo 0 A, 0 < a x) (hb : ∀ u ∈ Ioc 0 t, ∀ x ∈ Ioo 0 A, b u x < b 0 x) :
    ∃ w : Swing a (b t) E (M a b (t,E)), w.h ≤ A := by
  have hp {r K : ℝ} (w : Swing a (b r) E K) (hw : w.h ≤ A) : K ≤ E := by
    have hl := w.loss_anti (fun _ hx => ha _ (Ioo_subset_Ioo_right hw hx))
      (left_mem_Icc.mpr w.pos.le) (right_mem_Icc.mpr w.pos.le) w.pos
    rw [w.loss_start,w.loss_end] at hl
    exact (sub_pos.mp hl).le
  have hs : (0,E) ∈ admissible a b R A H E :=
    ⟨left_mem_Icc.mpr (ht.1.trans ht.2),hp v hh,_,v,⟨le_rfl,hp v hh⟩,hh⟩
  have hg := s.path v.positive.2 ht.1 (f := fun z => (z,E)) (continuous_id.prodMk continuous_const) hs (by
    rintro z hz ⟨w⟩
    obtain ⟨hw,hH⟩ := v.raises w (fun _ h => ha _ (Ioo_subset_Ioo_right hh h))
      (fun _ h => hb z hz _ (Ioo_subset_Ioo_right hh h))
    exact ⟨⟨hz.1.le,hz.2.trans ht.2⟩,hp v hh,_,w,⟨hH.le,hp w (hw.trans hh)⟩,hw.trans hh⟩)
  obtain ⟨_,_,H,w,_,hw⟩ := hg
  rw [show M a b (t,E) = H from w.output]
  exact ⟨w,hw⟩

end Strip
end
end FourCycles.Shooting
