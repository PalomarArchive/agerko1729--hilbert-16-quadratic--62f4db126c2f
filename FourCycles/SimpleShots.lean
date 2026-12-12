module

public import FourCycles.SaddleShot
public import FourCycles.ContinuedNest
public import FourCycles.SlideMatches
public import FourCycles.RootMarks

@[expose] public section

/-!
# Simple physical matches on the saddle section

The two extremal ordinates each determine the entire periodic
orbit. Thus selecting four distinct orbits gives four distinct
matches, which may be sorted by either of the two turns.
-/
namespace FourCycles.Saddle
open Set Slide
noncomputable section
variable {p : Params} {m : Plane} {Γ : Orbit}

structure SimpleShots (p : Params) (m : Plane) (Γ : Orbit) where
  upper : ℝ
  lower : ℝ
  high : Active (Measure.upper p) upper
  low : Active (Measure.lower p) lower
  launch : (graph (Measure.upper p)).E upper=(graph (Measure.lower p)).E lower
  terminal : (graph (Measure.upper p)).N upper=(graph (Measure.lower p)).N lower
  different : (graph (Measure.upper p)).duration upper ≠ (graph (Measure.lower p)).duration lower
  ceiling : turn (chart p) (p.A+upper) ∈ Γ
  floor : turn (chart p) (p.A-lower) ∈ Γ
  inside : p.A-lower < m.2 ∧ m.2 < p.A+upper
  up : ∀ y ∈ Ioc m.2 (p.A+upper), p.R y < 0
  down : ∀ y ∈ Ico (p.A-lower) m.2, 0 < p.R y

theorem simple_shots (hp : p.saddleRange) (hm : 0 < m.2) (h : Γ ∈ p.field.hyperbolicNest m) :
    Nonempty (SimpleShots p m Γ) := by
  have hΓ : Γ ⊆ upperHalfPlane := ((Params.hyperbolic_upper hp hm).subset h).2
  obtain ⟨P,r,hP,hd⟩ := h.2
  obtain ⟨L,he,d,ht⟩ := flights_of_return hp hΓ hP
  obtain ⟨hs,hu,hE,hN,hi⟩ := d.paired_shots hp
  have hτ : (graph (Measure.upper p)).duration d.high ≠ (graph (Measure.lower p)).duration d.low := by
    intro hh
    rw [d.paired_duration hp,←hi,hh,sub_self,Real.exp_zero] at ht
    exact hd ht
  have hlow : p.A-d.low=d.y d.a := by unfold TwoArcs.low TwoArcs.lo; ring
  have hhigh : p.A+d.high=d.y d.b := by unfold TwoArcs.high TwoArcs.hi; ring
  obtain ⟨S⟩ := hor.nonempty_span L (hor_T p)
  have hl : (L.z S.a).2 ≤ d.y d.a := by simpa only [Perko.Chart.height] using! S.lo d.a
  have hh : d.y d.b ≤ (L.z S.b).2 := by simpa only [Perko.Chart.height] using! S.hi d.b
  have hs' : Surrounds (range L.z) m := he.symm ▸ h.1.2.2
  obtain ⟨h₀,h₁⟩ := restoring_signs L hp.2.2.2 d.pos S m hs' h.1.2.1
  have hr : p.R m.2=0 := by
    have hz := h.1.2.1
    rw [Params.nullcline_of_mark hm hz,p.field_nullcline hm.ne'] at hz
    exact congrArg Prod.fst hz
  refine ⟨⟨d.high,d.low,hs,hu,hE,hN,hτ,?_,?_,?_,?_,?_⟩⟩
  · rw [hhigh,←d.turning_position d.turn_b,←he]
    exact mem_range_self _
  · rw [hlow,←d.turning_position d.turn_a,←he]
    exact mem_range_self _
  · rw [hlow,hhigh]
    have ha : 0 < p.R (d.y d.a) := d.bottom
    have hb : p.R (d.y d.b)<0 := d.top
    have hc : d.y d.a < d.y d.b := d.middle.1.trans d.middle.2
    constructor
    · rcases lt_trichotomy (d.y d.a) m.2 with hu|hu|hu
      · exact hu
      · rw [hu,hr] at ha; exact ha.false.elim
      exact (ha.not_gt (h₁ _ ⟨hu,hc.le.trans hh⟩)).elim
    rcases lt_trichotomy m.2 (d.y d.b) with hu|hu|hu
    · exact hu
    · rw [←hu,hr] at hb; exact hb.false.elim
    exact (hb.not_gt (h₀ _ ⟨hl.trans hc.le,hu⟩)).elim
  · rw [hhigh]; exact fun y hy => h₁ _ ⟨hy.1,hy.2.trans hh⟩
  rw [hlow]; exact fun y hy => h₀ _ ⟨hl.trans hy.1,hy.2⟩

theorem SimpleShots.low_lt (v : SimpleShots p m Γ) : v.lower < p.A := by
  have hi := v.low.high
  change 0 < p.A+(-1)*v.lower at hi
  linarith only [hi]

theorem SimpleShots.source_root (v : SimpleShots p m Γ) :
    v.upper ∈ roots (graph (Measure.upper p)) (graph (Measure.lower p)) p.A :=
  ⟨v.lower,⟨v.low.pos,v.low_lt⟩,v.launch.symm,v.terminal.symm,v.different.symm⟩

theorem SimpleShots.sink_root {H : ℝ} (v : SimpleShots p m Γ) (hv : v.upper < H) :
    v.lower ∈ roots (graph (Measure.lower p)) (graph (Measure.upper p)) H :=
  ⟨v.upper,⟨v.high.pos,hv⟩,v.launch,v.terminal,v.different⟩

def SimpleShots.inward (v : SimpleShots p m Γ) (source : Bool) : ℝ :=
  if source then v.upper else v.lower

theorem four_simple_shots (hp : p.saddleRange) (hm : 0 < m.2)
    (h : 4 ≤ (p.field.hyperbolicNest m).encard) (source : Bool) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
      ∀ x ∈ ({a,b,c,d} : Set ℝ), ∃ Γ ∈ p.field.hyperbolicNest m,
        ∃ v : SimpleShots p m Γ, v.inward source=x := by
  classical
  obtain ⟨Γ,hi,hΓ⟩ := Retention.enumerate (n := 4) h
  let v := fun j => (simple_shots hp hm (hΓ j)).some
  let x := fun j => (v j).inward source
  have hx : Function.Injective x := by
    intro i j he
    apply hi
    cases source
    · change (v i).lower=(v j).lower at he
      exact (hΓ i).1.1.1.eq_of_mem (hΓ j).1.1.1 (v i).floor (he.symm ▸ (v j).floor)
    change (v i).upper=(v j).upper at he
    exact (hΓ i).1.1.1.eq_of_mem (hΓ j).1.1.1 (v i).ceiling (he.symm ▸ (v j).ceiling)
  let s := Finset.univ.image x
  have hs : s.card=4 := by simp [s,Finset.card_image_of_injective _ hx]
  let y := s.orderEmbOfFin hs
  have hy (i : Fin 4) : ∃ Γ ∈ p.field.hyperbolicNest m, ∃ w : SimpleShots p m Γ, w.inward source=y i := by
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨Γ j,hΓ j,v j,he⟩
  refine ⟨y 0,y 1,y 2,y 3,y.strictMono (by decide),y.strictMono (by decide),y.strictMono (by decide),?_⟩
  intro t ht
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> apply hy

end
end FourCycles.Saddle
