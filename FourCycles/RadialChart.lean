module

public import FourCycles.RadialSeparation
public import FourCycles.PrimaryContinuation

@[expose] public section

/-!
# Radial variation in a horizontal chart

Adding a constant times the displacement from the mark preserves
angular velocity at every point. An abscissa translation puts the
varied quadratic field back in horizontal normal form.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams
open Perko.Chart (frame height)

def expand (p : DoubleParams) (a : Plane) (t : ℝ) : Field where
  X := { p.field.X with x := p.field.X.x+t, c := p.field.X.c-t*a.1 }
  Y := { p.field.Y with y := p.field.Y.y+t, c := p.field.Y.c-t*a.2 }

variable (p : DoubleParams) (a : Plane) (t : ℝ)

@[simp] theorem expand_zero : p.expand a 0 = p.field := by simp [expand]

theorem expand_eval (z : Plane) :
    (p.expand a t).eval z = p.field.eval z + t • (z-a) := by
  ext <;> dsimp [expand,Field.eval,Poly.eval] <;> ring

theorem expand_stationary : (p.expand a t).eval a = 0 ↔ p.field.eval a = 0 := by
  simp [expand_eval]

theorem expand_hor : (p.expand a t).T (1,0) = 0 := p.chart.hor_T

theorem expand_dx : (p.expand a t).Y.dx a = a.2 := by
  simp [expand,field,Perko.Chart.field,Poly.dx]

theorem expand_angular (z : Plane) :
    wedge (z-a) ((p.expand a t).eval z) = wedge (z-a) (p.field.eval z) := by
  rw [expand_eval]
  dsimp [wedge]
  ring

def expanded : Perko.Chart :=
  { p.chart with d := p.chart.d+(1-2*p.q)*t, e := p.e+t,
                 j := p.j+(p.q-1)*t^2-t*(a.1+p.chart.d),g := p.chart.g-t*a.2 }

def recenter : Conjugacy (p.expand a t) (p.expanded a t).field where
  map := Homeomorph.addRight ((t,0) : Plane)
  scale := 1
  nz := one_ne_zero
  df := differentiable_id.add_const _
  db := differentiable_id.add_const _
  velocity z := by
    change _ = (1:ℝ) • fderiv ℝ (fun v : Plane => id v + (t,0)) z _
    rw [one_smul, ((hasFDerivAt_id z).add_const ((t,0) : Plane)).fderiv]
    have h : (Homeomorph.addRight ((t,0) : Plane)) z = z+(t,0) := rfl
    rw [h]
    simp only [ContinuousLinearMap.id_apply]
    ext <;> dsimp [expanded,expand,field,chart,Perko.Chart.field,Field.eval,Poly.eval] <;> ring

theorem recenter_launch (x : ℝ) :
    (p.recenter a t).map (launch a x) = launch ((p.recenter a t).map a) x := by
  change a+(x,0)+(t,0) = a+(t,0)+(x,0)
  abel

theorem recenter_ray :
    (p.recenter a t).map '' markRay a = markRay ((p.recenter a t).map a) := by
  ext z
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨_,hr,(p.recenter_launch a t r).symm⟩
  rintro ⟨r,hr,rfl⟩
  exact ⟨_,⟨_,hr,rfl⟩,p.recenter_launch a t r⟩

variable {p a t} {x : ℝ}

theorem expand_launch (he : (p.expand a t).eval a = 0) (r : ℝ) :
    ((p.expand a t).eval (launch a r)).2 = r*a.2 := by
  rw [expand_eval]
  have hh := Perko.Chart.launch_vertical ((p.expand_stationary a t).mp he) r
  simpa [field] using hh

theorem recenter_hit {y : ℝ} (h : (p.expand a t).FirstHit (markRay a) (launch a x) (launch a y)) :
    let b := (p.recenter a t).map a
    (p.expanded a t).field.FirstHit (markRay b) (launch b x) (launch b y) := by
  simpa only [recenter_ray,recenter_launch] using (p.recenter a t).firstHit zero_lt_one h

theorem recenter_deriv (he : (p.expand a t).eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (h : (p.expand a t).FirstHit (markRay a) (launch a x) (launch a x)) :
    let P := rayReturn (p.expanded a t).field ((p.recenter a t).map a)
    deriv (rayReturn (p.expand a t) a) x = deriv P x ∧
    iteratedDeriv 2 (rayReturn (p.expand a t) a) x = iteratedDeriv 2 P x := by
  have h₀ : ((p.expand a t).eval (launch a x)).2 ≠ 0 := by rw [expand_launch he]; positivity
  have hd := (rayReturn_regular he hx hx h₀ h₀ h).2
  have heq : rayReturn (p.expand a t) a =ᶠ[𝓝 x]
      rayReturn (p.expanded a t).field ((p.recenter a t).map a) := by
    filter_upwards [hd] with y hy
    exact (rayReturn_eq hy.1 (recenter_hit hy.2)).symm
  refine ⟨heq.deriv_eq,?_⟩
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_succ (n := 1),iteratedDeriv_one,iteratedDeriv_one]
  exact heq.deriv.deriv_eq

theorem expand_disjoint (ht : 0 < t) (he : p.field.eval a = 0) (ha : 0 < a.2)
    (L : Loop (p.expand a t)) (M : Loop p.field)
    (hL : Surrounds (range L.z) a) (hM : Surrounds (range M.z) a) :
    Disjoint (range L.z) (range M.z) := by
  have h₁ : RadialSeparation.Around L a :=
    ⟨hL,(p.expand_stationary _ _).mpr he,by rwa [expand_dx],p.expand_hor _ _⟩
  have h₂ : RadialSeparation.Around M a :=
    ⟨hM,he,by simpa [field,Perko.Chart.field,Poly.dx] using ha,p.chart.hor_T⟩
  apply Disjoint.symm
  refine RadialSeparation.disjoint h₂ h₁ ?_
  intro z hz _
  have hv := mul_pos ht (h₂.angular hz)
  rw [expand_eval]
  dsimp [wedge] at hv ⊢
  linarith only [hv]

theorem expand_disjoint_of_ne (ht : t ≠ 0) (he : p.field.eval a = 0) (ha : 0 < a.2)
    (L : Loop (p.expand a t)) (M : Loop p.field)
    (hL : Surrounds (range L.z) a) (hM : Surrounds (range M.z) a) :
    Disjoint (range L.z) (range M.z) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  swap
  · exact expand_disjoint ht he ha L M hL hM
  have h₁ : RadialSeparation.Around L a :=
    ⟨hL,(p.expand_stationary _ _).mpr he,by rwa [expand_dx],p.expand_hor _ _⟩
  have h₂ : RadialSeparation.Around M a :=
    ⟨hM,he,by simpa [field,Perko.Chart.field,Poly.dx] using ha,p.chart.hor_T⟩
  refine RadialSeparation.disjoint h₁ h₂ ?_
  intro z _ hz
  have hv := mul_neg_of_neg_of_pos ht (h₂.angular hz)
  rw [expand_eval]
  dsimp [wedge] at hv ⊢
  linarith only [hv]

theorem expand_hit (he : (p.expand a t).eval a = 0) (ha : 0 < a.2) (hx : 0 < x)
    (hh : (p.expand a t).FirstHit (markRay a) (launch a x) (launch a x)) :
    ∃ L : Loop (p.expand a t), launch a x ∈ range L.z ∧ Surrounds (range L.z) a ∧
      (∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) ∧
      deriv (rayReturn (p.expand a t) a) x = Real.exp (∫ u in 0..L.T, (p.expand a t).trace (L.z u)) := by
  have hna : ((p.expand a t).eval (launch a x)).2 ≠ 0 := by rw [expand_launch he]; positivity
  have hf := rayReturn_eq hx hh
  obtain ⟨hc,hr⟩ := rayReturn_regular he hx hx hna hna hh
  obtain ⟨Γ,hΓ,hΓ'⟩ := hh.periodic ⟨x,hx,rfl⟩
  have hm : launch a x ∈ Γ ∩ markRay a := by rw [hΓ']; exact mem_singleton _
  have hpos : x ∈ Ioo 0 (x+1) := ⟨hx,lt_add_one _⟩
  have H : ReturnAt (p.expand a t) Γ (rayReturn (p.expand a t) a) x := by
    refine ⟨hΓ,hf,hc.contDiffAt,launch a,0,x+1,hpos,hm.1,
      ((launch_analytic a).of_le le_top).contDiffOn,(launch_injective a).injOn,?_,?_⟩
    · rw [(launch_deriv _ _).deriv]
      simpa [wedge] using hna
    have hval : rayReturn (p.expand a t) a x ∈ Ioo 0 (x+1) := by rw [hf]; exact hpos
    filter_upwards [hr,hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hval)] with y hy hb
    obtain ⟨T,hT,z,h₀,h₁,hode,hno⟩ := hy.2
    exact ⟨hb,T,hT,z,h₀,h₁,hode,fun t ht h => hno t ht (image_mono Ioo_subset_Ioi_self h)⟩
  obtain ⟨T,hT,z,hz,hp,hgt,hno,hd⟩ := H.multiplier
  let L : Loop (p.expand a t) := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hp⟩
  have hm' : launch a x ∈ range L.z := hgt.symm ▸ hm.1
  refine ⟨L,hm',?_,hno,hd⟩
  obtain ⟨u,ht⟩ := hm'
  exact frame.projected_enclosed (p.expand_hor a t) L he ⟨u,by simp [ht]⟩

private theorem orbit_chords {G : Field} (L : Loop G) (M : Loop p.field)
    (hd : Disjoint (range L.z) (range M.z)) {z w : Plane}
    (hz : z ∈ range L.z) (hw : w ∈ range L.z) : z ∈ frame.chords M ↔ w ∈ frame.chords M := by
  have hc : IsPreconnected (range L.z) := isPreconnected_range L.continuous
  have hs : range L.z ⊆ (frame.chords M \ range M.z) ∪ (frame.chords M)ᶜ := by
    intro x hx
    by_cases hi : x ∈ frame.chords M
    · exact Or.inl ⟨hi,Set.disjoint_left.mp hd hx⟩
    · exact Or.inr hi
  rcases hc.subset_or_subset (frame.open_disk p.chart.hor_T M)
    (frame.chords_compact M).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (show frame.chords M \ range M.z ⊆ frame.chords M from fun _ h => h.1))
    hs with h | h
  · exact iff_of_true (h hz).1 (h hw).1
  · exact iff_of_false (h hz) (h hw)

namespace Band
variable (B : Band p a)
theorem expand_trapped_of_ne (ht : t ≠ 0) {r : ℝ} (hr : r ∈ Icc B.l.r B.h.r)
    (L : Loop (p.expand a t)) (hs : Surrounds (range L.z) a)
    (hz : launch a r ∈ range L.z) : r ∈ Ioo B.l.r B.h.r ∧ range L.z ⊆ B.K := by
  have hi := expand_disjoint_of_ne ht B.stationary B.positive L B.inner hs B.inside
  have ho := expand_disjoint_of_ne ht B.stationary B.positive L B.outer hs B.outside
  have hl : B.l.r < r :=
    hr.1.lt_of_ne fun h => Set.disjoint_left.mp hi hz (h ▸ B.l.hit)
  have hh : r < B.h.r :=
    hr.2.lt_of_ne fun h => Set.disjoint_left.mp ho hz (h.symm ▸ B.h.hit)
  have hp := (B.l.pos.trans hl).le
  refine ⟨⟨hl,hh⟩,fun z he => ⟨?_,?_⟩⟩
  · exact (orbit_chords L B.outer ho he hz).mpr ((B.h.interval r hp).mpr hh.le)
  exact fun h => hl.not_ge ((B.l.interval r hp).mp ((orbit_chords L B.inner hi he hz).mp h.1))

theorem expand_trapped (ht : 0 < t) {r : ℝ} (hr : r ∈ Icc B.l.r B.h.r)
    (L : Loop (p.expand a t)) (hs : Surrounds (range L.z) a)
    (hz : launch a r ∈ range L.z) : r ∈ Ioo B.l.r B.h.r ∧ range L.z ⊆ B.K :=
  B.expand_trapped_of_ne ht.ne' hr L hs hz

end Band
end FourCycles.DoubleParams
