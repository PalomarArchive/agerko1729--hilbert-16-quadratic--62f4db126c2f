module

public import FourCycles.DurationGrowth

@[expose] public section

/-!
# Ascending returns and their two turns in the normal chart

A single upper tour starting at the section is split into three
monotone pieces. The two ascending pieces meet at the launch
point of the periodic continuation.
-/

namespace FourCycles.Variation

open Set Filter Restoration
open scoped Topology

noncomputable section

variable {p : Params} {b : ℝ} {h : Trajectory (shift p b)}

/-- A minimal tour starting on the ascending half of the section. -/
structure Ascending (h : Trajectory (shift p b)) : Prop where
  starts : h.y 0 = p.A
  pos : 0 < h.Q 0
  first : ∀ t ∈ Ioo 0 h.T, h.z t ≠ h.z 0

/-- Top and bottom turns in increasing physical time. -/
structure Lap (h : Trajectory (shift p b)) where
  start : Ascending h
  e : ℝ
  i : ℝ
  epos : 0 < e
  order : e < i
  ilt : i < h.T
  rise : ∀ t ∈ Ico 0 e, 0 < h.Q t
  fall : ∀ t ∈ Ioo e i, h.Q t < 0
  back : ∀ t ∈ Ioc i h.T, 0 < h.Q t
  turn_e : h.Q e = 0
  turn_i : h.Q i = 0
  top : h.P e < 0
  bottom : 0 < h.P i

private theorem nullcline {t : ℝ} (ht : t ∈ Icc 0 h.T) (hq : h.Q t = 0) :
    h.P t = (shift p b).R (h.y t) := by
  have hy : 0 < h.y t := h.upper _ ht
  have he : h.x t = (shift p b).xNull (h.y t) := by
    rw [Params.xNull_eq,eq_div_iff hy.ne']
    rw [Exterior.Q_eq] at hq
    change h.x t * h.y t = -p.A*p.t
    linarith
  have hz : h.z t = ((shift p b).xNull (h.y t),h.y t) := Prod.ext he rfl
  rw [Trajectory.P,hz,Params.field_nullcline _ hy.ne']

theorem Ascending.lap (u : Ascending h) (hb : (shift p b).admissible) : Nonempty (Lap h) := by
  obtain ⟨f,hf,hper,he,_⟩ := Field.extend_closed h.pos h.closed h.solution
  have h₀ : f 0 = h.z 0 := he ⟨le_rfl,h.pos.le⟩
  obtain ⟨m,hm,h'm⟩ := exists_between h.pos
  have hn : f m ≠ f 0 := by rw [he ⟨hm.le,h'm.le⟩,h₀]; exact u.first m ⟨hm,h'm⟩
  let L : Loop (shift p b).field := ⟨f,hf,⟨m,0,hn⟩,h.T,h.pos,hper⟩
  obtain ⟨d⟩ := Saddle.arcs_of_positive (Exterior.saddleRange hb) L
    ⟨0,by change 0 < (f 0).2; rw [h₀]; exact h.upper _ ⟨le_rfl,h.pos.le⟩⟩
  have hd : d.c-d.a = h.T := d.period_eq (by
    intro t ht
    change f t ≠ f 0
    rw [he (Ioo_subset_Icc_self ht),h₀]
    exact u.first _ ht)
  have ha : L.z 0 ∈ L.z '' Icc d.a d.c := by
    have hi := L.per.image_Icc L.pos d.a
    rw [show d.a+L.T = d.c by change d.a+h.T = d.c; linarith] at hi
    rw [hi]
    exact mem_range_self _
  obtain ⟨s,hs,hs'⟩ := ha
  have hq : 0 < ((shift p b).field.eval (L.z s)).2 := by
    rw [hs',show L.z 0 = h.z 0 from h₀]
    exact u.pos
  have hS : s ∈ Ioo d.a d.b := by
    have h₁ : d.a < s := hs.1.lt_of_ne (by intro e; rw [←e,d.turn_a] at hq; linarith)
    have h₂ : s < d.c := hs.2.lt_of_ne (by intro e; rw [e,d.closed,d.turn_a] at hq; linarith)
    rcases lt_trichotomy s d.b with e|e|e
    · exact ⟨h₁,e⟩
    · rw [e,d.turn_b] at hq
      linarith
    · exact ((d.falling _ ⟨e,h₂⟩).not_ge hq.le).elim
  have hshift := (L.ode.shift s).unique L.ode (a := 0) (by simpa using hs')
  have eq (t : ℝ) (ht : t ∈ Icc 0 h.T) : h.z t = L.z (t+s) :=
    (he ht).symm.trans (congrFun hshift t).symm
  let e := d.b-s
  let i := d.c-s
  have epos : 0 < e := sub_pos.mpr hS.2
  have ilt : i < h.T := by dsimp [i]; linarith [hS.1]
  have eord : e < i := sub_lt_sub_right d.bc s
  have em : e ∈ Icc 0 h.T := ⟨epos.le,(eord.trans ilt).le⟩
  have im : i ∈ Icc 0 h.T := ⟨(epos.trans eord).le,ilt.le⟩
  have ett : h.z e = L.z d.b := by rw [eq _ em,sub_add_cancel]
  have itt : h.z i = L.z d.a := by rw [eq _ im,sub_add_cancel,d.closed]
  have hte : h.Q e = 0 := by rw [Trajectory.Q,ett,d.turn_b]
  have hti : h.Q i = 0 := by rw [Trajectory.Q,itt,d.turn_a]
  refine ⟨⟨u,e,i,epos,eord,ilt,?_,?_,?_,hte,hti,?_,?_⟩⟩
  · intro t ht
    rw [Trajectory.Q,eq t ⟨ht.1,ht.2.le.trans em.2⟩]
    exact d.rising _ ⟨by linarith [hS.1,ht.1],lt_sub_iff_add_lt.mp ht.2⟩
  · intro t ht
    rw [Trajectory.Q,eq t ⟨em.1.trans ht.1.le,ht.2.le.trans im.2⟩]
    exact d.falling _ ⟨sub_lt_iff_lt_add.mp ht.1,lt_sub_iff_add_lt.mp ht.2⟩
  · intro t ht
    rw [Trajectory.Q,eq t ⟨im.1.trans ht.1.le,ht.2⟩]
    have e' : L.z (t+s) = L.z (t+s-h.T) := by simpa [L] using L.per (t+s-h.T)
    rw [e']
    have hl := sub_lt_iff_lt_add.mp ht.1
    exact d.rising _ ⟨by linarith,by linarith [ht.2,hS.2]⟩
  · rw [nullcline em hte,Trajectory.y,ett]
    exact d.top
  · rw [nullcline im hti,Trajectory.y,itt]
    exact d.bottom

namespace Lap
variable (u : Lap h)

theorem ext : u.e ∈ Ioo 0 h.T := ⟨u.epos,u.order.trans u.ilt⟩
theorem int : u.i ∈ Ioo 0 h.T := ⟨u.epos.trans u.order,u.ilt⟩

theorem yc : ContinuousOn h.y (Icc 0 h.T) :=
  fun _ ht => (h.y_rate _ ht).continuousAt.continuousWithinAt

theorem first_seg : Icc 0 u.e ⊆ Icc 0 h.T := Icc_subset_Icc_right u.ext.2.le
theorem mid_seg : Icc u.e u.i ⊆ Icc 0 h.T := Icc_subset_Icc u.epos.le u.ilt.le
theorem last_seg : Icc u.i h.T ⊆ Icc 0 h.T := Icc_subset_Icc_left u.int.1.le

theorem first : StrictMonoOn h.y (Icc 0 u.e) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (yc.mono u.first_seg)
  rw [interior_Icc]
  exact fun t ht => (h.y_rate _ (u.first_seg (Ioo_subset_Icc_self ht))).deriv.symm ▸ u.rise _ ⟨ht.1.le,ht.2⟩

theorem middle : StrictAntiOn h.y (Icc u.e u.i) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (yc.mono u.mid_seg)
  rw [interior_Icc]
  exact fun t ht => (h.y_rate _ (u.mid_seg (Ioo_subset_Icc_self ht))).deriv.symm ▸ u.fall _ ht

theorem last : StrictMonoOn h.y (Icc u.i h.T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (yc.mono u.last_seg)
  rw [interior_Icc]
  exact fun t ht => (h.y_rate _ (u.last_seg (Ioo_subset_Icc_self ht))).deriv.symm ▸ u.back _ ⟨ht.1,ht.2.le⟩

include u in
theorem ends : h.y h.T = p.A := by rw [Trajectory.y,h.closed]; exact u.start.starts

def lo := h.y u.i
def hi := h.y u.e

theorem inside : p.A ∈ Ioo u.lo u.hi := by
  have h₁ := u.first (left_mem_Icc.mpr u.epos.le) (right_mem_Icc.mpr u.epos.le) u.epos
  have h₂ := u.last (left_mem_Icc.mpr u.ilt.le) (right_mem_Icc.mpr u.ilt.le) u.ilt
  rw [u.start.starts] at h₁
  rw [u.ends] at h₂
  exact ⟨h₂,h₁⟩

theorem range_first {s : ℝ} (hs : s ∈ Icc 0 u.e) : h.y s ∈ Icc p.A u.hi := by
  rw [←u.start.starts]
  exact ⟨u.first.monotoneOn ⟨le_rfl,u.epos.le⟩ hs hs.1,u.first.monotoneOn hs ⟨u.epos.le,le_rfl⟩ hs.2⟩

theorem range_middle {s : ℝ} (hs : s ∈ Icc u.e u.i) : h.y s ∈ Icc u.lo u.hi :=
  ⟨u.middle.antitoneOn hs ⟨u.order.le,le_rfl⟩ hs.2,u.middle.antitoneOn ⟨le_rfl,u.order.le⟩ hs hs.1⟩

theorem range_last {s : ℝ} (hs : s ∈ Icc u.i h.T) : h.y s ∈ Icc u.lo p.A := by
  rw [←u.ends]
  exact ⟨u.last.monotoneOn ⟨le_rfl,u.ilt.le⟩ hs hs.1,u.last.monotoneOn hs ⟨u.ilt.le,le_rfl⟩ hs.2⟩

theorem range {s : ℝ} (hs : s ∈ Icc 0 h.T) : h.y s ∈ Icc u.lo u.hi := by
  rcases le_total s u.e with h₁|h₁
  · exact Icc_subset_Icc_left u.inside.1.le (u.range_first ⟨hs.1,h₁⟩)
  rcases le_total s u.i with h₂|h₂
  · exact u.range_middle ⟨h₁,h₂⟩
  · exact Icc_subset_Icc_right u.inside.2.le (u.range_last ⟨h₂,hs.2⟩)

def upInv : DoubleParams.Pullback h.y 0 u.e p.A u.hi := Classical.choice
  (DoubleParams.Pullback.of_mono u.epos.le (yc.mono u.first_seg) u.first u.start.starts rfl)

def midInv : DoubleParams.Pullback h.y u.e u.i u.lo u.hi := Classical.choice
  (DoubleParams.Pullback.of_anti u.order.le (yc.mono u.mid_seg) u.middle rfl rfl)

def lowInv : DoubleParams.Pullback h.y u.i h.T u.lo p.A := Classical.choice
  (DoubleParams.Pullback.of_mono u.ilt.le (yc.mono u.last_seg) u.last rfl u.ends)

def crossing := u.midInv.x p.A

theorem crosses : u.crossing ∈ Ioo u.e u.i := u.midInv.interior u.inside

theorem passages : Passages h u.crossing := by
  have hc := u.crosses
  have hh : h.y u.crossing = p.A := u.midInv.right _ (Ioo_subset_Icc_self u.inside)
  refine ⟨⟨u.epos.trans hc.1,hc.2.trans u.ilt⟩,u.start.starts,hh,?_,?_⟩
  · intro t ht
    rcases le_total t u.e with hl|hr
    · rw [←u.start.starts]
      exact u.first (left_mem_Icc.mpr u.epos.le) ⟨ht.1.le,hl⟩ ht.1
    · rw [←hh]
      exact u.middle ⟨hr,(ht.2.trans hc.2).le⟩ (Ioo_subset_Icc_self hc) ht.2
  · intro t ht
    rcases le_total t u.i with hl|hr
    · rw [←hh]
      exact u.middle (Ioo_subset_Icc_self hc) ⟨(hc.1.trans ht.1).le,hl⟩ ht.1
    · rw [←u.ends]
      exact u.last ⟨hr,ht.2.le⟩ (right_mem_Icc.mpr u.ilt.le) ht.2

def turns : Turns h u.crossing where
  e := u.e
  i := u.i
  ext := ⟨u.epos.le,u.crosses.1.le⟩
  int := ⟨u.crosses.2.le,u.ilt.le⟩
  first t ht := by
    rcases ht.2.eq_or_lt with he|he
    · rw [he,u.turn_e]
    · exact (u.rise t ⟨ht.1,he⟩).le
  middle t ht := by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,u.turn_e]
    rcases ht.2.eq_or_lt with hh|hh
    · rw [hh,u.turn_i]
    exact (u.fall t ⟨he,hh⟩).le
  last t ht := by
    rcases ht.1.eq_or_lt with he|he
    · rw [←he,u.turn_i]
    · exact (u.back t ⟨he,ht.2⟩).le

include u in
theorem unique_ascending {s : ℝ} (hs : s ∈ Icc 0 h.T) (hy : h.y s = p.A) (hq : 0 < h.Q s) :
    h.z s = h.z 0 := by
  rcases hs.1.eq_or_lt with e|h₀
  · rw [←e]
  rcases hs.2.eq_or_lt with e|hT
  · rw [e,h.closed]
  rcases lt_trichotomy s u.crossing with hl|he|hr
  · exact ((u.passages.above _ ⟨h₀,hl⟩).ne' hy).elim
  · rw [he] at hq
    exact hq.not_ge (u.fall _ u.crosses).le |>.elim
  · exact ((u.passages.below _ ⟨hr,hT⟩).ne hy).elim

include u in
private lemma meet {k : Trajectory (shift p b)} (v : Lap k)
    {s t : ℝ} (hs : s ∈ Icc 0 h.T) (ht : t ∈ Icc 0 k.T) (he : h.z s = k.z t)
    (hle : s ≤ t) : h.z 0 = k.z 0 := by
  have hm : t-s ∈ Icc 0 k.T := ⟨sub_nonneg.mpr hle,by linarith [ht.2,hs.1]⟩
  have hf (x : ℝ) (hx : x ∈ Icc 0 s) : x+(t-s) ∈ Icc 0 k.T := by
    constructor <;> linarith [hx.1,hx.2,ht.2]
  have he' : h.z s = k.z (s+(t-s)) := by simpa using he
  have hu := Field.segment_unique_left (f := h.z) (g := fun x => k.z (x+(t-s)))
    (a := 0) (b := s) (fun x hx => h.solution _ ⟨hx.1,hx.2.trans hs.2⟩)
    (fun x hx => (k.solution _ (hf _ hx)).comp_add_const x (t-s)) he' ⟨le_rfl,hs.1⟩
  simp only [zero_add] at hu
  exact hu.trans (v.unique_ascending hm (by rw [Trajectory.y,←hu]; exact u.start.starts)
    (by rw [Trajectory.Q,←hu]; exact u.start.pos))

include u in
theorem disjoint {k : Trajectory (shift p b)} (v : Lap k) (hne : h.z 0 ≠ k.z 0)
    {s t : ℝ} (hs : s ∈ Icc 0 h.T) (ht : t ∈ Icc 0 k.T) : h.z s ≠ k.z t := by
  intro he
  rcases le_total s t with hl|hr
  · exact hne (u.meet v hs ht he hl)
  · exact hne (v.meet u ht hs he.symm hr).symm

end Lap

end
end FourCycles.Variation
