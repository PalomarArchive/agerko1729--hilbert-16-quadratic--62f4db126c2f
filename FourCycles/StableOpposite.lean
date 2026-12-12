module

public import FourCycles.StableProgress
public import FourCycles.StableClosed
public import FourCycles.RootMarks

@[expose] public section

/-!
# Exclusion of four upper hyperbolic cycles in the attracting opposite-root case

Follow a middle match up to the maximal parameter allowed by
compactness. The strict barriers on the descending speed prevent it
from reaching either end of the band, and the first and second
variations force another match beyond the maximum. At zero trace
all matches have the opposite multiplier sign.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One
open Stable
variable {p : Params} {b : Positive.Profile} {g : Drive}

private theorem exclude (h : Positive.Represents p b) (hd : b.d < 0)
    (w : Path p g) (hn : ∀ t ∈ Ico (0:ℝ) 1, Neutral (g.shift p t)) : ¬ p.field.upperFour := by
  intro hf
  obtain ⟨s,v,hstart⟩ := middle w.H hf (rising p)
  have H := Conditions.of_match h hd s
  let U := s.i.p.speed 0
  let V := v.i.p.speed 0
  let R := w.occupied (rising p) U V
  have hmem {t : ℝ} (ht : t ∈ Icc 0 1) (hc : Between (g.shift p t) (w.range t) (rising p) U V) :
      t ∈ R := by
    obtain ⟨m,r,a,hd,hs⟩ := hc
    exact ⟨ht,m,r,a,hd,Ioo_subset_Icc_self hs⟩
  have init : Between (g.shift p 0) (w.range 0) (rising p) U V := by
    simpa only [Drive.zero] using hstart
  have h₀ : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  obtain ⟨j,hj,hi⟩ := w.advances h s H h₀ (hn 0 h₀) s.i.p_pos init
  have hi' := hmem (Ioo_subset_Icc_self hj) hi
  have hc : IsCompact R := w.compact h s H s.i.p_pos
  obtain ⟨t,ht,hmax⟩ := hc.exists_isMaxOn ⟨_,hi'⟩ continuous_id.continuousOn
  have hpos := hj.1.trans_le (hmax hi')
  obtain ⟨ht,m,r,a,hd,hs⟩ := ht
  have hb : Between (g.shift p t) (w.range t) (rising p) U V := by
    have hv (d : Saddle.Flights p) := g.distinct w.H hpos w.S d (a.flights (w.range t))
    exact ⟨m,r,a,hd,hs.1.lt_of_ne (hv s).symm,hs.2.lt_of_ne (hv v)⟩
  have ht' : t ∈ Ico 0 1 := ⟨ht.1,ht.2.lt_of_ne (by
    intro e;subst t;exact w.terminal_empty hb)⟩
  obtain ⟨k,hk,ho⟩ := w.advances h s H ht' (hn t ht') s.i.p_pos hb
  exact hk.1.not_ge (hmax (hmem ⟨ht.1.trans hk.1.le,hk.2.le⟩ ho))

theorem attracting_of_neutral (h : Positive.Represents p b) (hd : b.d < 0)
    (hn : ∀ g : Drive, Path p g → ∀ t ∈ Ico (0:ℝ) 1, Neutral (g.shift p t)) : ¬p.field.upperFour := by
  intro hf
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  obtain ⟨s,_,_⟩ := middle H hf true
  obtain ⟨ha,hP,hJ,_⟩ := sink_occupation h hd s
  have hcut : 1 < b.cutoff^2 := by
    have hk : 0 < b.k := sub_pos.mpr b.q_lt
    unfold Positive.Profile.cutoff
    have hv := div_pos hk b.q_pos
    nlinarith
  obtain ⟨g,w⟩ := path_exists h hd (hcut.trans (ha.trans (hP.trans hJ)))
  exact exclude h hd w (hn g w) hf

theorem attracting_tilt (h : Positive.Represents p b) (hd : b.d < 0)
    (hs : tilt p ∨ 1+4*p.k*p.C ≤ 0) : ¬p.field.upperFour :=
  attracting_of_neutral h hd (fun _ w _ ht => w.neutral hs ht)

theorem one_attracting (h : Positive.Represents p b) (hd : b.d ≤ 0)
    (hg : 1+4*p.k*p.C ≤ 0) : ¬p.field.upperFour := by
  rcases hd.lt_or_eq with hd|hd
  · exact attracting_tilt h hd (.inr hg)
  intro hf
  have H := p.saddleRange_of_positive (h.A ▸ b.A_pos) (h.q ▸ b.q_pos) (h.q ▸ b.q_lt)
  have hv := h.shift_eq
  rw [hd,mul_zero,zero_mul] at hv
  have he : p.α = 0 := (mul_eq_zero.mp hv).resolve_left (by linarith [H.1])
  rcases Params.upper_cases H hf with ⟨hu,_⟩|hu <;> linarith

end FourCycles.One
end
