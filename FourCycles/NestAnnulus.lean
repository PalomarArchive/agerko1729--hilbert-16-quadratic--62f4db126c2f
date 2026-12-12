module

public import FourCycles.ChordRotation
public import FourCycles.Annulus
public import FourCycles.Mechanical

@[expose] public section

/-!
# The compact annulus between two cycles of a saddle chart

With a horizontal radial direction, rising and falling branches meet
the positive horizontal ray exactly once between them. Delete the open
disk of the smaller launch from the closed disk of the larger one.
Uniqueness of finite solutions makes the resulting compact set invariant.
-/

namespace FourCycles

open Set Filter
open scoped Topology
noncomputable section

variable {F : Field} {B : Frame} {L : Loop F}

namespace Frame.Span

variable (s : B.Span L)

private theorem on_up {t : ℝ} (ht : 0 < B.y (F.eval (L.z t))) :
    ∃ u ∈ Icc s.a s.b, L.z u = L.z t := by
  obtain ⟨u,hu,he⟩ := s.represent t
  rw [← he] at ht
  refine ⟨u, ⟨hu.1.le, ?_⟩, he⟩
  by_contra! hn
  rcases hu.2.eq_or_lt with h | h
  · rw [h, s.closed, s.bottom] at ht
    exact lt_irrefl _ ht
  exact ht.not_gt (s.down u ⟨hn,h⟩)

private theorem on_down {t : ℝ} (ht : B.y (F.eval (L.z t)) < 0) :
    ∃ u ∈ Icc s.b s.c, L.z u = L.z t := by
  obtain ⟨u,hu,he⟩ := s.represent t
  rw [← he] at ht
  refine ⟨u, ⟨?_, hu.2⟩, he⟩
  by_contra! hn
  exact ht.not_gt (s.up u ⟨hu.1,hn⟩)

include s in
theorem same_side {u v : ℝ} (hy : B.y (L.z u) = B.y (L.z v))
    (hd : 0 < B.y (F.eval (L.z u)) * B.y (F.eval (L.z v))) : L.z u = L.z v := by
  rcases mul_pos_iff.mp hd with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · obtain ⟨x,hx,hx'⟩ := s.on_up hu
    obtain ⟨y,hy',hy''⟩ := s.on_up hv
    have he := s.mono.injOn hx hy' ((congrArg B.y hx').trans (hy.trans (congrArg B.y hy''.symm)))
    rw [← hx', ← hy'', he]
  · obtain ⟨x,hx,hx'⟩ := s.on_down hu
    obtain ⟨y,hy',hy''⟩ := s.on_down hv
    have he := s.anti.injOn hx hy' ((congrArg B.y hx').trans (hy.trans (congrArg B.y hy''.symm)))
    rw [← hx', ← hy'', he]

end Frame.Span

/-- Finite trajectories cannot cross a periodic orbit in either direction. -/
theorem Loop.arc_iff (L : Loop F) {z : ℝ → Plane} {a b t : ℝ} (h : F.ArcODE z a b)
    (ht : t ∈ Icc a b) : z t ∈ range L.z ↔ z a ∈ range L.z := by
  constructor
  · rintro ⟨u,hu⟩
    have he := Field.segment_unique_left (a := a) (b := t) (fun s _ => L.ode.shift (u-t) s)
      (fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩) (by simpa using hu)
    exact ⟨a + (u-t), he ⟨le_rfl,ht.1⟩⟩
  · rintro ⟨u,hu⟩
    have he := Field.segment_unique (a := a) (b := b) (fun s _ => L.ode.shift (u-a) s)
      h (by simpa using hu)
    exact ⟨t + (u-a), he ht⟩

theorem Frame.orbit_subset_chords (B : Frame) (L : Loop F) : range L.z ⊆ B.chords L := by
  rintro _ ⟨s,rfl⟩
  exact ⟨s,s,rfl,rfl,le_rfl,le_rfl⟩

theorem Frame.open_disk (B : Frame) (hB : F.T B.v = 0) (L : Loop F) :
    IsOpen (B.chords L \ range L.z) := by
  have he : B.chords L \ range L.z = interior (B.chords L) \ range L.z := by
    ext p
    exact ⟨fun h => ⟨B.chords_interior hB L h.1 h.2,h.2⟩, fun h => ⟨interior_subset h.1,h.2⟩⟩
  rw [he]
  exact isOpen_interior.sdiff L.compact.isClosed

theorem Frame.arc_chords_iff (B : Frame) (hB : F.T B.v = 0) (L : Loop F)
    {z : ℝ → Plane} {a b t : ℝ} (h : F.ArcODE z a b) (ht : t ∈ Icc a b) :
    z t ∈ B.chords L ↔ z a ∈ B.chords L := by
  by_cases ha : z a ∈ range L.z
  · exact iff_of_true (B.orbit_subset_chords L ((L.arc_iff h ht).mpr ha)) (B.orbit_subset_chords L ha)
  let S := z '' Icc a b
  have hc : IsPreconnected S :=
    isPreconnected_Icc.image z (fun t ht => (h t ht).continuousAt.continuousWithinAt)
  have hu : S ⊆ (B.chords L \ range L.z) ∪ (B.chords L)ᶜ := by
    rintro x ⟨v,hv,rfl⟩
    by_cases hx : z v ∈ B.chords L
    · exact Or.inl ⟨hx,mt (L.arc_iff h hv).mp ha⟩
    · exact Or.inr hx
  have ht' : z t ∈ S := ⟨t,ht,rfl⟩
  have ha' : z a ∈ S := ⟨a,⟨le_rfl,ht.1.trans ht.2⟩,rfl⟩
  rcases hc.subset_or_subset (B.open_disk hB L) (B.chords_compact L).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (show B.chords L \ range L.z ⊆ B.chords L from fun _ h => h.1)) hu with hi | ho
  · exact iff_of_true (hi ht').1 (hi ha').1
  · exact iff_of_false (ho ht') (ho ha')

namespace NestAnnulus

open Perko.Chart (frame height)

@[simp] theorem abscissa (z : Plane) : frame.x z = z.1 := by simp [frame, Frame.x, wedge]

@[simp] theorem launch_x (m : Plane) (r : ℝ) : (launch m r).1 = m.1 + r := rfl
@[simp] theorem launch_y (m : Plane) (r : ℝ) : (launch m r).2 = m.2 := by simp [launch]

variable (L : Loop F) {m : Plane}

theorem ray_hit (hm : Surrounds (range L.z) m) (e : ℝ) (he : e^2 = 1) :
    ∃ r : ℝ, 0 < r ∧ launch m (e*r) ∈ range L.z := by
  obtain ⟨r,hr,h⟩ := frame.flip.surrounds_ray hm e he
  have hx : frame.flip.point (frame.flip.x m) (frame.flip.y m + e*r) = launch m (e*r) := by
    ext <;> simp [Frame.flip, frame, Frame.x, Frame.y, Frame.point, wedge, launch]
  exact ⟨r,hr,hx ▸ h⟩

theorem unique_hit (hT : F.T (1,0) = 0) (he : F.eval m = 0)
    (hm : Surrounds (range L.z) m) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : launch m x ∈ range L.z) (hy' : launch m y ∈ range L.z) : x = y := by
  obtain ⟨s⟩ := frame.nonempty_span L hT
  have h (r : ℝ) : frame.y (F.eval (launch m r)) = F.rotation m frame.v * r := by
    have hd := frame.normal_eq F (p := launch m r) (q := m) (by simp)
    have hn : F.T frame.v = 0 := hT
    simpa [he, hn] using hd
  have hn := right_ne_zero_of_mul (good_rotation (enclosed_good hm he) frame.nonzero).ne'
  obtain ⟨u,hu⟩ := hx'
  obtain ⟨v,hv⟩ := hy'
  have hu' : frame.y (L.z u) = frame.y (L.z v) := by simp [hu, hv]
  have hp : 0 < frame.y (F.eval (L.z u)) * frame.y (F.eval (L.z v)) := by
    rw [hu, hv, h, h, mul_mul_mul_comm, ← pow_two]
    exact mul_pos (sq_pos_of_ne_zero hn) (mul_pos hx hy)
  exact launch_injective m (hu.symm.trans ((s.same_side hu' hp).trans hv))

structure Radius (m : Plane) where
  r : ℝ
  pos : 0 < r
  hit : launch m r ∈ range L.z
  singleton : range L.z ∩ markRay m = {launch m r}
  interval : ∀ x, 0 ≤ x → (launch m x ∈ frame.chords L ↔ x ≤ r)

theorem radius (hT : F.T (1,0) = 0) (he : F.eval m = 0)
    (hm : Surrounds (range L.z) m) : Nonempty (Radius L m) := by
  obtain ⟨r,hr,hp⟩ := ray_hit L hm 1 (by norm_num)
  rw [one_mul] at hp
  obtain ⟨l,hl,hn⟩ := ray_hit L hm (-1) (by norm_num)
  rw [neg_one_mul] at hn
  refine ⟨⟨r,hr,hp,?_,?_⟩⟩
  · ext z
    constructor
    · rintro ⟨hz,⟨x,hx,rfl⟩⟩
      exact congrArg (launch m) (unique_hit L hT he hm hx hr hz hp)
    · rintro rfl
      exact ⟨hp,⟨r,hr,rfl⟩⟩
  intro x hx
  constructor
  · rintro ⟨s,t,_,ht,_,ht'⟩
    by_contra! he'
    simp only [height, launch_y] at ht
    simp only [abscissa, launch_x] at ht'
    let u := (L.z t).1 - m.1
    have hu : r < u := by unfold u; linarith
    have h₀ : L.z t = launch m u := by apply Prod.ext <;> simp [u, ht]
    exact hu.ne' (unique_hit L hT he hm (hr.trans hu) hr ⟨t,h₀⟩ hp)
  · intro hle
    obtain ⟨s,hs⟩ := hn
    obtain ⟨t,ht⟩ := hp
    refine ⟨s,t,?_,?_,?_,?_⟩ <;> simp [hs,ht] <;> linarith

theorem make (hT : F.T (1,0) = 0) (he : F.eval m = 0) (hi : Surrounds (range L.z) m)
    (M : Loop F) (ho : Surrounds (range M.z) m)
    (a : Radius L m) (b : Radius M m) (hab : a.r < b.r) : Nonempty (Annulus F m) := by
  let K := frame.chords M \ (frame.chords L \ range L.z)
  have hc : IsCompact K := (frame.chords_compact M).diff (frame.open_disk hT L)
  have ht : F.Traps K := by
    intro z u v h hK t ht
    refine ⟨(frame.arc_chords_iff hT M h ht).mpr hK.1, ?_⟩
    intro hn
    exact hK.2 ⟨(frame.arc_chords_iff hT L h ht).mp hn.1, mt (L.arc_iff h ht).mpr hn.2⟩
  have hr (z : Plane) (hz : z ∈ K) : wedge (z - m) (F.eval z) ≠ 0 := by
    have hm : z ≠ m := by
      intro h
      have h' := (a.interval 0 le_rfl).mpr a.pos.le
      have he' : launch m 0 = m := by ext <;> simp
      rw [he'] at h'
      exact hz.2 (h ▸ (show m ∈ frame.chords L \ range L.z from ⟨h',hi.1⟩))
    exact right_ne_zero_of_mul (frame.chords_angular hT M ho he hz.1 hm).ne'
  refine ⟨⟨a.r,b.r,K,a.pos,hab,hc,ht,hr,?_,
    ⟨_,⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩,a.singleton⟩,
    ⟨_,⟨M.z,M.ode,M.moves,⟨M.T,M.pos,M.per⟩,rfl⟩,b.singleton⟩⟩⟩
  intro x hx
  have hu := a.pos.le.trans hx.1
  refine ⟨(b.interval x hu).mpr hx.2, ?_⟩
  rintro ⟨h,h'⟩
  have he := le_antisymm ((a.interval x hu).mp h) hx.1
  exact h' (he ▸ a.hit)

end NestAnnulus

/-- Between any two distinct cycles around the same mark in a horizontal
chart there is a compact trapping annulus with nonzero angular velocity. -/
theorem nest_annulus {F : Field} {m : Plane} {Γ Λ : Orbit} (hT : F.T (1,0) = 0)
    (hΓ : Γ ∈ F.nest m) (hΛ : Λ ∈ F.nest m) (hne : Γ ≠ Λ) : Nonempty (Annulus F m) := by
  have he := hΓ.2.1
  obtain ⟨z,hz,hz',⟨T,hT',hp⟩,rfl⟩ := hΓ.1.1
  obtain ⟨w,hw,hw',⟨S,hS,hp'⟩,rfl⟩ := hΛ.1.1
  let L : Loop F := ⟨z,hz,hz',T,hT',hp⟩
  let M : Loop F := ⟨w,hw,hw',S,hS,hp'⟩
  obtain ⟨a⟩ := NestAnnulus.radius L hT he hΓ.2.2
  obtain ⟨b⟩ := NestAnnulus.radius M hT he hΛ.2.2
  rcases lt_trichotomy a.r b.r with ha | ha | ha
  · exact NestAnnulus.make L hT he hΓ.2.2 M hΛ.2.2 a b ha
  · exact (hne (hΓ.1.1.eq_of_mem hΛ.1.1 a.hit (ha ▸ b.hit))).elim
  · exact NestAnnulus.make M hT he hΛ.2.2 L hΓ.2.2 b a ha

end
end FourCycles
