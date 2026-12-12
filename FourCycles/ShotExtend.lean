module

public import FourCycles.ShotReach
public import FourCycles.ShotSample

@[expose] public section

/-! # Extension of a matched passage beyond its turn -/
namespace FourCycles.Slide
open Set
noncomputable section

variable {F : Field} {σ a b m k : ℝ} {w : Plane}

theorem Shot.append (q : Shot F w a) (v : Shot F (q.z q.d) m)
    (ha : σ*w.2 < σ*a) (hb : σ*a < σ*m) : Nonempty (Shot F w m) := by
  let f := fun t => v.z (t-q.d)
  have hd : q.d ≤ q.d+v.d := le_add_of_nonneg_right v.pos.le
  have hg : F.ArcODE f q.d (q.d+v.d) := by
    intro t ht
    exact (v.ode _ ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩).comp_sub_const t q.d
  have h₀ : q.z q.d=f q.d := by simp [f,v.start]
  obtain ⟨z,hz,ho⟩ := F.join_arc q.pos.le hd q.ode hg h₀
  have h₁ : EqOn z q.z (Icc 0 q.d) :=
    Field.segment_unique (fun _ ht => ho _ (Icc_subset_Icc_right hd ht)) q.ode hz
  have h₂ : EqOn z f (Icc q.d (q.d+v.d)) := Field.segment_unique
    (fun _ ht => ho _ (Icc_subset_Icc_left q.pos.le ht)) hg ((h₁ ⟨q.pos.le,le_rfl⟩).trans h₀)
  refine ⟨⟨z,q.d+v.d,add_pos q.pos v.pos,ho,hz.trans q.start,?_,?_⟩⟩
  · rw [h₂ ⟨hd,le_rfl⟩]
    simp [f,v.endrow]
  intro t ht
  apply (aligned (ha.trans hb)).mpr
  rcases le_or_gt t q.d with hu|hu
  · rw [h₁ ⟨ht.1.le,hu⟩]
    exact (aligned ha).mp (q.forward t ⟨ht.1,hu⟩)
  rw [h₂ ⟨hu.le,ht.2⟩]
  have he := v.forward (t-q.d) ⟨sub_pos.mpr hu,by linarith [ht.2]⟩
  rw [q.endrow] at he
  exact (aligned hb).mp he

variable {c : Perko.Chart} {s : Response.Side c}

theorem extend_chart (q : Shot (oriented c.field k) (turn c a) m)
    (hm : 0 < m) (hk : k^2=1) (ha : σ*a < σ*m) (hb : σ*b < σ*a)
    (hv : ∀ y ∈ uIcc b a, 0 < y ∧ 0 < σ*c.R y) :
    Nonempty (Shot (oriented c.field k) (turn c b) m) := by
  obtain ⟨p⟩ := oriented_shot hk hb hv
  have hh := (aligned hb).mp (p.forward p.d ⟨p.pos,le_rfl⟩)
  obtain ⟨v⟩ := chart_reaches q (hv _ right_mem_uIcc).1 hm hk ha p.endrow hh
  exact p.append v hb ha

theorem sideShot.longer (q : sideShot s k a) (hk : k^2=1) (ha : 0 < a)
    (hb : a < b) (hr : Returning s b) (hs : ∀ x ∈ Icc a b, s.e*c.R (s.y x)<0) :
    Nonempty (sideShot s k b) := by
  have he : -s.e*s.y b < -s.e*s.y a := by
    unfold Response.Side.y
    rcases pm s.unit with hu|hu <;> rw [hu] <;> linarith only [hb]
  apply extend_chart q hr.positive hk (sideShot.direction ha) he
  intro y hy
  have hc : Continuous s.y := by unfold Response.Side.y; fun_prop
  obtain ⟨x,hx,rfl⟩ := intermediate_value_uIcc hc.continuousOn hy
  rw [uIcc_of_ge hb.le] at hx
  exact ⟨hr.rows _ ⟨ha.le.trans hx.1,hx.2⟩,by linarith only [hs _ hx]⟩

theorem Passage.longer (q : Passage s a) (ha : 0 < a) (hb : a ≤ b)
    (hr : Returning s b) (hs : ∀ x ∈ Icc a b, s.e*c.R (s.y x)<0) :
    Nonempty (Passage s b) := by
  rcases hb.eq_or_lt with rfl|hl
  · exact ⟨q⟩
  exact ⟨⟨(sideShot.longer q.launch (Passage.rev_unit s) ha hl hr hs).some,
    (sideShot.longer q.ret s.unit ha hl hr hs).some⟩⟩

theorem Active.fill (ha : Active s a) (hb : Active s b)
    (hs : ∀ x ∈ Icc a b, s.e*c.R (s.y x)<0) : ∀ x ∈ Icc a b, Active s x := by
  intro x hx
  have hi := ha.pos.trans_le hx.1
  have hr : Returning s x := ⟨hi,ha.positive,hb.toReturning.rows _ ⟨hi.le,hx.2⟩,hs _ hx⟩
  exact ⟨hr,ha.unit,ha.shots.some.longer ha.pos hx.1 hr
    (fun _ hu => hs _ (Icc_subset_Icc_right hx.2 hu)),fun _ ht => hb.damping _ ⟨ht.1,ht.2.trans hx.2⟩⟩

end
end FourCycles.Slide
