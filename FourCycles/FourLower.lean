module

public import FourCycles.ShiPolygon
public import FourCycles.SectionCycle
public import FourCycles.Counting

@[expose] public section

/-!
# The second nest and four distinct cycles

The polygon and inner ellipse trap a compact annulus entirely above y=0.
Its section on the positive ray of the translated chart is one interval.
-/

namespace FourCycles.Shi
open Set Rotation
noncomputable section

inductive Side
  | left
  | right
  | steep
  | top
  | side (i : Fin 14)
  | inner
  deriving Fintype

def g (i : Side) (z : Plane) : ℝ :=
  match i with
  | .left => z.2 + wall
  | .right => roof - z.2
  | .steep => (1+z.1) - (slope*z.2+99/2500)
  | .top => (2/5*z.2+roof) - (1+z.1)
  | .side j => (1+z.1) - (m j*z.2+c j)
  | .inner => ellipse z.2 z.1 - r^2

def v (i : Side) (z : Plane) : ℝ :=
  let dx := X z.2 (1+z.1)
  let dy := Y z.2 (1+z.1)
  match i with
  | .left => dx
  | .right => -dx
  | .steep => dy - slope*dx
  | .top => 2/5*dx - dy
  | .side j => dy - m j*dx
  | .inner => (48*z.2+5*z.1)*dx+(5*z.2+2*z.1)*dy

def K : Set Plane := {z | ∀ i, 0 ≤ g i z}

theorem g_cont (i : Side) : Continuous (g i) := by
  cases i <;> unfold g ellipse <;> fun_prop

theorem g_deriv (i : Side) {z : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt z (shifted.eval (z t)) t) :
    HasDerivAt (fun s => g i (z s)) (v i (z t)) t := by
  rw [eval_shifted] at hd
  have dw : HasDerivAt (fun s => (z s).1) (Y (z t).2 (1+(z t).1)) t := hd.fst
  have dx : HasDerivAt (fun s => (z s).2) (X (z t).2 (1+(z t).1)) t := hd.snd
  have dy := dw.const_add 1
  cases i with
  | left => exact dx.add_const wall
  | right => exact dx.const_sub roof
  | steep => exact dy.fun_sub ((dx.const_mul slope).add_const (99/2500))
  | top => exact ((dx.const_mul (2/5)).add_const roof).fun_sub dy
  | side j => exact dy.fun_sub ((dx.const_mul (m j)).add_const (c j))
  | inner =>
    convert! (((((dx.pow 2).const_mul 24).fun_add ((dx.const_mul 5).fun_mul dw)).fun_add
      (dw.pow 2)).sub_const (r^2)) using 1
    simp only [v,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

theorem side_bound {z : Plane} (hz : z ∈ K) (i : ℕ) (hi : i < 14) :
    m i * z.2 + c i ≤ 1+z.1 := sub_nonneg.mp (hz (.side ⟨i,hi⟩))

theorem floor_bound {z : Plane} (hz : z ∈ K) : 3/100 ≤ 1+z.1 := by
  have h1 := side_bound hz 0 (by decide)
  have h2 := side_bound hz 1 (by decide)
  norm_num [m,c,sides] at h1 h2
  linarith

theorem steep_bound {z : Plane} (hz : z ∈ K) : slope*z.2 ≤ 1+z.1 := by
  have hs := hz .steep
  simp only [g] at hs
  linarith

theorem g_inward (i : Side) (z : Plane) (hz : z ∈ K) (he : g i z = 0) : 0 < v i z := by
  cases i with
  | left =>
    have eq : z.2 = -wall := by simp only [g] at he; linarith
    have hb := side_bound hz 13 (by decide)
    rw [eq] at hb
    simpa only [v,eq] using left_inward hb
  | right =>
    have eq : z.2 = roof := (sub_eq_zero.mp he).symm
    have hb : 1+z.1 ≤ 2/5*z.2+roof := sub_nonneg.mp (hz .top)
    rw [eq] at hb
    simpa only [v,eq,neg_pos] using right_inward (by linarith [floor_bound hz]) hb
  | steep => exact steep_inward (sub_eq_zero.mp he) (side_bound hz 0 (by decide))
  | top =>
    have h : -wall ≤ z.2 := by have := hz .left; simp only [g] at this; linarith
    exact sub_pos.mpr (sub_neg.mp (top_inward (sub_eq_zero.mp he).symm h))
  | side j =>
    exact side_inward j.val j.isLt (sub_eq_zero.mp he) (side_bound hz (j.val-1) (by omega))
  | inner => exact ellipse_outward (sub_eq_zero.mp he)

theorem inward : Inward shifted K :=
  guards_inward shifted g v g_cont g_deriv g_inward

theorem compact_K : IsCompact K := by
  have hc : IsClosed K := by
    unfold K
    rw [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (g_cont i)
  apply ((isCompact_Icc (a := (-1:ℝ)) (b := 2*roof)).prod
    (isCompact_Icc (a := -wall) (b := roof))).of_isClosed_subset hc
  intro z hz
  have hl := hz .left
  have hr := hz .right
  have ht := hz .top
  have hb := floor_bound hz
  simp only [g] at hl hr ht
  have hR : 0 < roof := by norm_num [roof]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem angular {z : Plane} (hy : 3/100 ≤ 1+z.1) (hw : slope*z.2 ≤ 1+z.1)
    (hx : z.2 ≤ roof) (hne : z ≠ 0) : wedge z (shifted.eval z) ≠ 0 := by
  have hh := rotation hy hw hx (by simpa using! hne)
  rw [eval_shifted]
  unfold wedge
  simpa using hh.ne'

theorem turns : Turns shifted K := by
  intro z hz
  have hne : z ≠ 0 := by
    intro he
    have hh := hz .inner
    norm_num [g,he,r,ellipse] at hh
  exact angular (floor_bound hz) (steep_bound hz) (sub_nonneg.mp (hz .right)) hne

theorem section_left (z : Plane) (hz : z ∈ K) (hr : z ∈ ray) : z.1 ∈ Icc r (roof-1) := by
  have h1 := hz .inner
  have h2 := hz .top
  simp [g,ellipse,hr.2] at h1 h2
  exact ⟨by nlinarith [hr.1],by linarith⟩

theorem section_right (x : ℝ) (hx : x ∈ Icc r (roof-1)) : (x,0) ∈ K := by
  have hr : 0 < r := by norm_num [r]
  have hp := hr.trans_le hx.1
  intro i
  cases i with
  | left => norm_num [g,wall]
  | right => norm_num [g,roof]
  | top => simp [g]; linarith [hx.2]
  | steep => simp [g]; linarith
  | side j => simp [g]; linarith [side_start j.val j.isLt]
  | inner => simp [g,ellipse]; nlinarith [hx.1]

/-- A surrounded equilibrium lies above the two lower bounds in the
polygon, since the ray in the negative y direction meets the cycle. -/
theorem surrounds_origin {Γ : Orbit} (hp : shifted.PeriodicOrbit Γ)
    (hsub : Γ ⊆ K) : Surrounds Γ 0 := by
  obtain ⟨z,hz,hs,_⟩ := periodic_orbit_mark hp
  let B : Frame := ⟨(0,-1),(1,0),by norm_num [wedge]⟩
  obtain ⟨t,ht,hh⟩ := B.surrounds_ray hs (-1) (by norm_num)
  have hv : (z.1-t,z.2) ∈ K := by
    simpa [B,Frame.x,Frame.y,Frame.point,wedge,sub_eq_add_neg] using hsub hh
  have he : z = 0 := by
    by_contra hn
    have hy := floor_bound hv
    have hw := steep_bound hv
    have hx : z.2 ≤ roof := sub_nonneg.mp (hv .right)
    have ha := angular (z := z) (by linarith) (by linarith) hx hn
    exact ha (by rw [hz.1]; simp [wedge])
  exact he ▸ hs

theorem secondary : 1 ≤ (field.nest (1,0)).encard := by
  obtain ⟨Γ,hΓ,hs⟩ := cycle_of_section compact_K turns inward shifted_zero
    (by norm_num [r]) (by norm_num [r,roof]) section_left section_right
  have hn : Γ ∈ shifted.nest 0 :=
    ⟨hΓ,shifted_zero,surrounds_origin hΓ.1 (hs.trans interior_subset)⟩
  have hh := translate.nest hn
  have he : translate.map 0 = (1,0) := by change ((1,0):Plane)+0 = (1,0); simp
  rw [he] at hh
  simpa using encard_le_encard (singleton_subset_iff.mpr hh)

/-- A concrete quadratic field with at least four distinct limit cycles. -/
theorem four_cycles : 4 ≤ field.cycles.encard := by
  have h : (0:Plane) ≠ (1,0) := by simp [Prod.ext_iff]
  have hd := (disk_marks field).disjoint h
  calc
    4 = (3:ℕ∞)+1 := by norm_num
    _ ≤ (field.nest 0).encard + (field.nest (1,0)).encard := add_le_add primary secondary
    _ = (field.nest 0 ∪ field.nest (1,0)).encard := (encard_union_eq hd).symm
    _ ≤ field.cycles.encard := encard_le_encard (union_subset (fun _ h => h.1) (fun _ h => h.1))

end
end FourCycles.Shi
