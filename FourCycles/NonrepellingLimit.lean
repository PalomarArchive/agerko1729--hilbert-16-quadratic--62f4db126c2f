module

public import FourCycles.RegularLimit
public import FourCycles.LimitEquilibrium
public import FourCycles.HyperbolicSection

@[expose] public section

/-! # The regular limit of nonrepelling orbits (Lemma 5.10) -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology

def Nonrepelling (F : Field) (Γ : Orbit) : Prop :=
  ∃ P r, ReturnAt F Γ P r ∧ deriv P r ≤ 1

theorem nonrepelling_loop {F : Field} {Γ : Orbit} (h : Nonrepelling F Γ) :
    ∃ L : Loop F, range L.z = Γ ∧
      (∀ t ∈ Ioo 0 L.T, L.z t ≠ L.z 0) ∧ divergenceIntegral L ≤ 0 := by
  obtain ⟨P,r,hr,hder⟩ := h
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,hd⟩ := hr.multiplier
  let L : Loop F := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  rw [hd,Real.exp_le_one_iff] at hder
  exact ⟨L,hΓ,hno,hder⟩

theorem nonrepelling_of_integral {F : Field} (L : Loop F) (h : divergenceIntegral L ≤ 0) :
    Nonrepelling F (range L.z) := by
  have hp : F.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  obtain ⟨s⟩ := Retention.section_exists hp
  have hh := s.return_at hp
  exact ⟨_,_,hh,multiplier_le_one h hh⟩

/-- Under the limiting coefficient bounds of Lemma 5.5, a common
ball around the limiting mark forces convergence to a regular
nonrepelling periodic orbit after subsequence extraction. -/
theorem nonrepelling_limit {p : Params} (hp : Bounds p)
    {b : Plane} (hbpos : 0 < b.2) (hbA : b.2 ≤ p.A) (heq : p.field.eval b = 0)
    {v : ℕ → AffineCoeffs} (hv : Tendsto v atTop (𝓝 p.affine))
    (Γ : ℕ → Orbit) (hu : ∀ n, Γ n ⊆ upperHalfPlane)
    (hn : ∀ n, Nonrepelling (slice p (v n)).field (Γ n))
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ n, Surrounds (Γ n) b) (hb : ∀ n z, z ∈ Γ n → r ≤ dist z b) :
    ∃ U : Loop p.field, ∃ φ : ℕ → ℕ, ∃ L : (n : ℕ) → Loop (slice p (v n)).field,
      StrictMono φ ∧ (∀ n, range (L n).z = Γ n) ∧
      Tendsto (fun n => (L (φ n)).T) atTop (𝓝 U.T) ∧
      TendstoUniformly (fun n => lap (L (φ n))) (lap U) atTop ∧
      (range U.z) ⊆ upperHalfPlane ∧ Surrounds (range U.z) b ∧
      Nonrepelling p.field (range U.z) := by
  choose L hΓ hno hi using fun n => nonrepelling_loop (hn n)
  have hmem (n : ℕ) (t : ℝ) : (L n).z t ∈ Γ n := hΓ n ▸ mem_range_self t
  have htr : OtherTraces p b := by
    obtain ⟨_,he,hh⟩ := equilibrium_form p hp hbpos.le heq
    rw [he]
    exact other_traces p hp ⟨hbpos,hbA⟩ hh
  obtain ⟨U,φ,hφ,hT,hconv,hsur,hpos,htrace⟩ := regular_limit hp.1 (by linarith [hp.2.1])
    hbpos htr hv L hno (fun n t => hu n (hmem n t)) hi hr (fun n => by rw [hΓ]; exact hs n)
    (fun n t => hb n _ (hmem n t))
  refine ⟨U,φ,L,hφ,hΓ,hT,hconv,?_,hsur,nonrepelling_of_integral U htrace⟩
  rintro _ ⟨t,rfl⟩
  exact hpos t

end FourCycles.Confinement
