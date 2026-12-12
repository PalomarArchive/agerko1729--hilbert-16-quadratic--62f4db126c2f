module

public import FourCycles.SlideMove

@[expose] public section

/-! # Truncating both legs at an intermediate section -/

namespace FourCycles.Slide
open Set Filter Response
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {a r u x k : ℝ}

theorem moved_y (s : Side c) (u x : ℝ) : (move s u).y x=s.y (x+u) := by
  simp [move,Side.y]; ring

theorem moved_a (s : Side c) (u x : ℝ) : (move s u).a x=s.a (x+u) := by
  unfold Side.a; rw [moved_y]; rfl

theorem moved_b (s : Side c) (u x : ℝ) : (move s u).b x=s.b (x+u) := by
  unfold Side.b; rw [moved_y]; rfl

theorem sideShot.cut (q : sideShot s k a) (hu : u ∈ Ico 0 a) :
    Nonempty (sideShot (move s u) k (a-u)) := by
  have hr := hu.1.trans_lt hu.2
  have hc : ContinuousOn (fun t => (q.z t).2) (Icc 0 q.d) :=
    fun t ht => (q.ode t ht).continuousAt.snd.continuousWithinAt
  have ht : s.y u ∈ uIcc (q.z 0).2 (q.z q.d).2 := by
    rw [q.start,q.endrow]
    change s.y u ∈ uIcc (s.y a) s.m
    unfold Side.y
    rcases pm s.unit with he|he <;> rw [he,mem_uIcc]
    · right; constructor <;> linarith [hu.1,hu.2]
    · left; constructor <;> linarith [hu.1,hu.2]
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f := fun t => (q.z t).2) (a := 0) (b := q.d) (by rwa [uIcc_of_le q.pos.le]) ht
  rw [uIcc_of_le q.pos.le] at ht
  have hd : s.y a ≠ s.y u := by
    unfold Side.y
    rcases pm s.unit with e|e <;> rw [e] <;> linarith [hu.2]
  have hp : 0 < t := ht.1.lt_of_ne (by rintro rfl; change (q.z 0).2=s.y u at he; rw [q.start] at he; exact hd he)
  unfold sideShot
  rw [move_row]
  refine ⟨⟨q.z,t,hp,fun x hx => q.ode _ ⟨hx.1,hx.2.trans ht.2⟩,q.start,he,?_⟩⟩
  have hf : ((move s u).m-s.y a)=(a-u)/a*(s.m-s.y a) := by
    change s.y u-s.y a=_
    unfold Side.y
    field_simp; ring
  intro x hx
  change 0 < ((move s u).m-s.y a)*_
  rw [hf,mul_assoc]
  exact mul_pos (div_pos (sub_pos.mpr hu.2) hr) (q.forward _ ⟨hx.1,hx.2.trans ht.2⟩)

theorem Active.cut (p : Active s a) (hu : u ∈ Ico 0 a) : Active (move s u) (a-u) := by
  let q := p.shots.some
  refine ⟨⟨sub_pos.mpr hu.2,p.toReturning.rows _ (Ico_subset_Icc_self hu),?_,?_⟩,p.unit,
    ⟨⟨(q.launch.cut hu).some,(q.ret.cut hu).some⟩⟩,?_⟩
  · rw [move_row]; exact p.high
  · rw [move_row]; exact p.restoring
  intro x hx
  rw [moved_a]
  exact p.damping _ ⟨add_pos_of_pos_of_nonneg hx.1 hu.1,(le_sub_iff_add_le).mp hx.2⟩

theorem Active.inside (p : Active s r) (hu : 0 ≤ u) (ha : a ∈ Ioc u r)
    (hb : ∀ y ∈ Icc u a, s.e*c.R (s.y y) < 0) : Active (move s u) (a-u) := by
  have hm : Returning (move s u) (a-u) := by
    refine ⟨sub_pos.mpr ha.1,p.toReturning.rows _ ⟨hu,ha.1.le.trans ha.2⟩,?_,?_⟩
    · rw [move_row]; exact p.toReturning.rows _ ⟨hu.trans ha.1.le,ha.2⟩
    rw [move_row]; exact hb a ⟨ha.1.le,le_rfl⟩
  refine ⟨hm,p.unit,hm.passage ?_,?_⟩
  · intro x hx
    rw [moved_y]
    exact hb _ ⟨le_add_of_nonneg_left hx.1,le_sub_iff_add_le.mp hx.2⟩
  intro x hx
  rw [moved_a]
  exact p.damping _ ⟨add_pos_of_pos_of_nonneg hx.1 hu,(le_sub_iff_add_le.mp hx.2).trans ha.2⟩

end
end FourCycles.Slide
