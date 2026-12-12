module

public import FourCycles.StableEntry
public import FourCycles.GlobalHeight

@[expose] public section

/-! # Uniform coordinate bounds between the descending launch barriers -/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Saddle
variable {p : Params} {g : Drive}

private theorem highest {L : Loop p.field} (d : TwoArcs p L) {z : Plane} (hz : z ∈ range L.z) :
    z.2 ≤ d.hi := by
  rw [←d.periodic.image_Icc (sub_pos.mpr (d.ab.trans d.bc)) d.a,show d.a+(d.c-d.a)=d.c by ring] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rcases le_total t d.b with hu|hu
  · exact d.rising_mono.monotoneOn ⟨ht.1,hu⟩ ⟨d.ab.le,le_rfl⟩ hu
  exact d.falling_anti.antitoneOn ⟨le_rfl,d.bc.le⟩ ⟨hu,ht.2⟩ hu

private theorem height_cap (w : Path p g) (s : Flights p) {t : ℝ} (ht : t ∈ Icc 0 1)
    {m : Plane} {r : ℝ} (a : Cross (g.shift p t) m r) :
    height p (a.arcs (w.range t)).hi ≤ a.speed (w.range t) := by
  let z := a.flights (w.range t)
  have he := z.e.height_le_launch (fun y hy => w.right_positive ht s (z.right y ⟨hy.1,hy.2.le⟩).1)
  rw [z.common.1] at he
  exact he

private theorem horizontal_cap (w : Path p g) (H : ℝ) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ z : Plane, z.2 ∈ Icc 0 H →
      ((g.shift p t).field.eval z).1 = 0 → |z.1| ≤ M := by
  let B (u : Plane) := 1 - p.A + u.2
  let C (u : Plane) := (g.shift p u.1).C*u.2^2+(g.shift p u.1).e*u.2+(g.shift p u.1).j
  let D (u : Plane) := (B u ^ 2 - 2*p.q*C u) / p.q^2
  have hd : Continuous D := by unfold D B C Drive.shift;fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0:ℝ) 1 ×ˢ Icc 0 H)).image hd).bddAbove
  refine ⟨|M|+1,by positivity,?_⟩
  intro t ht z hy he
  have hz : p.q*z.1^2 + B (t,z.2)*z.1 + C (t,z.2) = 0 := by
    rw [Params.field_eval] at he
    dsimp [B,C,Drive.shift] at he ⊢
    linarith only [he]
  have hx : z.1^2 ≤ D (t,z.2) := (le_div_iff₀ (sq_pos_of_pos w.q)).mpr (by
    have h : z.1^2*p.q^2 + (p.q*z.1+B (t,z.2))^2 = B (t,z.2)^2-2*p.q*C (t,z.2) := by
      linear_combination 2*p.q*hz
    linarith only [h,sq_nonneg (p.q*z.1+B (t,z.2))])
  have hh := (hx.trans (hM ⟨(t,z.2),⟨ht,hy⟩,rfl⟩)).trans (le_abs_self M)
  nlinarith only [hh,sq_abs z.1,sq_nonneg (|z.1|-1/2)]

private theorem extremum_cap {F : Field} (L : Loop F) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t, (F.eval (L.z t)).1 = 0 → |(L.z t).1| ≤ M) :
    ∀ t, |(L.z t).1| ≤ M := by
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := L.compact.exists_isMaxOn (range_nonempty L.z)
    ((continuous_fst.pow 2).continuousOn : ContinuousOn (fun z : Plane => z.1^2) _)
  have hv : IsLocalMax (fun t => (L.z t).1^2) u := Eventually.of_forall fun t => hu (mem_range_self t)
  have dh : HasDerivAt (fun t => (L.z t).1) (F.eval (L.z u)).1 u := (L.ode u).fst
  have he := hv.hasDerivAt_eq_zero (dh.pow 2)
  have h : |(L.z u).1| ≤ M := by
    by_cases h₀ : (L.z u).1 = 0
    · simpa [h₀]
    exact hx u (by simpa [h₀] using he)
  intro t
  have hd : (L.z t).1^2 ≤ (L.z u).1^2 := hu (mem_range_self t)
  exact ((sq_le_sq).mp hd).trans h

theorem Path.box (w : Path p g) (s : Flights p) (v : ℝ) :
    ∃ K : Set Plane, IsCompact K ∧ (∀ z ∈ K, 0 ≤ z.2) ∧ ∃ R,
      ∀ t ∈ Icc (0:ℝ) 1, ∀ m r (a : Cross (g.shift p t) m r),
        a.speed (w.range t) ≤ v → Set.range a.L.z ⊆ K ∧ m ∈ K ∧ r ∈ Icc 0 R := by
  obtain ⟨H,hH,hcap⟩ := unbounded_right w.H w.q w.k v
  obtain ⟨M,hM,hx⟩ := horizontal_cap w H
  refine ⟨Icc (-M) M ×ˢ Icc 0 H,isCompact_Icc.prod isCompact_Icc,fun _ h => h.2.1,2*M,?_⟩
  intro t ht m r a ha
  let d := a.arcs (w.range t)
  have hi : d.hi < H := ((height_mono p w.H).lt_iff_lt d.middle.2.le hH.le).mp
    (((height_cap w s ht a).trans ha).trans_lt hcap)
  have hy {z : Plane} (hz : z ∈ Set.range a.L.z) : z.2 ∈ Icc 0 H :=
    ⟨(a.upper hz).le,(highest d hz).trans hi.le⟩
  have hs := extremum_cap a.L hM (fun u => hx t ht (a.L.z u) (hy (mem_range_self u)))
  have hsub : Set.range a.L.z ⊆ Icc (-M) M ×ˢ Icc 0 H := by
    rintro _ ⟨u,rfl⟩
    exact ⟨abs_le.mp (hs u),hy (mem_range_self u)⟩
  have hl := hsub a.launch_mem
  have hm : m.2 ∈ Icc 0 H := by simpa using hl.2
  have hm' := abs_le.mp (hx t ht m hm (congrArg Prod.fst a.zero))
  refine ⟨hsub,⟨hm',hm⟩,a.ray.pos.le,?_⟩
  have hf : m.1+r ≤ M := hl.1.2
  linarith only [hm'.1,hf]

end FourCycles.One.Stable
end
