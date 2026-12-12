module

public import FourCycles.PositiveChart
public import FourCycles.PositiveDirections
public import FourCycles.OneSides
public import FourCycles.StrongRetention

@[expose] public section

/-!
# Proposition 11.14 from the excursions of the two nests
The chart changes, the single-direction and three-direction alternatives,
and the singular perturbation are internal to the proof.
-/

namespace FourCycles

/-- A strong ordered pair in the common chart. -/
structure OrderedMarks (p : Params) (a b : Plane) : Prop where
  upper : a ∈ p.field.marks
  lower : b ∈ p.field.marks
  pos : 0 < a.2
  neg : b.2 < 0
  traceA : p.field.trace a ≠ 0
  traceB : p.field.trace b ≠ 0

/-- Order the two nests according to the sign of the transformed ordinate. -/
theorem ChartPair.ordered {F : Field} {a b : Plane} {p : Params} (e : ChartPair F a b p)
    (ha : a ∈ F.marks) (hb : b ∈ F.marks) :
    OrderedMarks p (e.change.map a) (e.change.map b) ∨
      OrderedMarks p (e.change.map b) (e.change.map a) := by
  have h₁ := e.change.mark ha
  have h₂ := e.change.mark hb
  rcases mul_neg_iff.mp e.opposite with ⟨hp,hn⟩ | ⟨hn,hp⟩
  · exact .inl ⟨h₁,h₂,hp,hn,e.strongA,e.strongB⟩
  · exact .inr ⟨h₂,h₁,hp,hn,e.strongB,e.strongA⟩

def IndefiniteExcursions : Prop :=
  ∀ (p : Params) (a b : Plane), p.indefinite ∨ p.oneDirection → OrderedMarks p a b →
    Saddle.RegularNest p a ∧ Saddle.RegularNest p.flipped (p.flipPoint b)

theorem OrderedMarks.indefinite_counts {p : Params} {a b : Plane}
    (h : OrderedMarks p a b) (r : IndefiniteExcursions) (hi : p.indefinite ∨ p.oneDirection) :
    (p.field.nest a).encard = 1 ∧ (p.field.nest b).encard = 1 := by
  obtain ⟨up,down⟩ := r p a b hi h
  rcases hi with hi | ho
  · let s : IndefiniteSides (p.field.nest a) (p.field.nest b) :=
      ⟨p,a,b,hi,rfl,rfl,up,down⟩
    exact s.singleton h.upper h.lower
  · let s : OneSides (p.field.nest a) (p.field.nest b) :=
      ⟨p,a,b,ho,rfl,rfl,up,down⟩
    exact s.singleton h.upper h.lower

theorem generic_indefinite_exclusion (r : IndefiniteExcursions)
    (F : Field) (ht : F.discT ≠ 0) (hi : F.indefinite) : ¬ F.strongPair 1 := by
  intro h
  obtain ⟨a,ha,b,hb,hn,hta,htb,hbig,_⟩ := h.marks (by decide)
  obtain ⟨p,hp,⟨e⟩⟩ : ∃ p : Params, (p.indefinite ∨ p.oneDirection) ∧
      Nonempty (ChartPair F a b p) := by
    rcases lt_or_gt_of_ne ht with h₁ | h₃
    · obtain ⟨p,hp,he⟩ := indefinite_one_chart ha hb hn hta htb hi h₁
      exact ⟨p, .inr hp, he⟩
    · obtain ⟨p,hp,he⟩ := indefinite_three_chart ha hb hn hta htb hi h₃
      exact ⟨p, .inl hp, he⟩
  have hsmall : (F.nest a).encard = 1 := by
    rw [e.change.nest_count a]
    rcases e.ordered ha hb with hlow | hhigh
    · exact (hlow.indefinite_counts r hp).1
    · exact (hhigh.indefinite_counts r hp).2
  rw [hsmall] at hbig
  norm_num at hbig

def PositiveExcursions : Prop :=
  ∀ (p : Params) (a b : Plane), 0 < p.q → p.q < 1 → 0 < p.A → p.θ ≤ 0 →
    OrderedMarks p a b → PositiveChart p (p.field.nest a) (p.field.nest b)

theorem OrderedMarks.positive_counts {p : Params} {a b : Plane}
    (h : OrderedMarks p a b) (r : PositiveExcursions)
    (hq : 0 < p.q) (hk : p.q < 1) (hA : 0 < p.A) (hθ : p.θ ≤ 0) :
    (p.field.nest a).encard = 1 ∨ (p.field.nest b).encard = 1 :=
  (r p a b hq hk hA hθ h).of_strong hq hk hA hθ h.upper h.lower h.pos h.neg h.traceA h.traceB

theorem generic_positive_exclusion (r : PositiveExcursions)
    (F : Field) (ht : F.discT ≠ 0) (hi : F.positiveDefinite) : ¬ F.strongPair 2 := by
  intro h
  obtain ⟨a,ha,b,hb,hn,hta,htb,ha',hb'⟩ := h.marks (by decide)
  obtain ⟨p,hq,hk,hA,hθ,⟨e⟩⟩ := positive_pair_chart ha hb hn hta htb hi ht
  have hsmall : (F.nest a).encard = 1 ∨ (F.nest b).encard = 1 := by
    rw [e.change.nest_count a, e.change.nest_count b]
    rcases e.ordered ha hb with hlow | hhigh
    · exact hlow.positive_counts r hq hk hA hθ
    · exact (hhigh.positive_counts r hq hk hA hθ).symm
  rcases hsmall with h₁ | h₂
  · rw [h₁] at ha'
    norm_num at ha'
  · rw [h₂] at hb'
    norm_num at hb'

theorem distribution_of_excursions (i : IndefiniteExcursions) (p : PositiveExcursions)
    (hr : PairRetention) (hs : PairPersistence) : ∀ F, Distribution F :=
  distribution_of_generic hr hs
    ⟨fun F h => generic_indefinite_exclusion i F h.ne,
      fun F h => generic_indefinite_exclusion i F h.ne', generic_positive_exclusion p⟩

end FourCycles
