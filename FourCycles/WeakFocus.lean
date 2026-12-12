module

public import FourCycles.FocusRows
public import FourCycles.SignedRay

@[expose] public section

/-! # Orders, signs, and distinct-orbit bounds at a zero-trace mark

Lemma 5.9. The local counting conclusion below applies in
the horizontal chart and counts distinct periodic images.
-/

namespace FourCycles.Focus
open Set Filter Confinement
open scoped Topology
noncomputable section

/-- The order of the unscaled Poincaré displacement is n+1. -/
def Test (p : Params) (n : ℕ) (s : ℝ) : Prop :=
  ∃ P : LyapOrder p.field (mark p) n, ∃ b > (0:ℝ), P.c = b*s

namespace Weak
variable {p : Params} (h : Weak p)
include h

theorem test {n : ℕ} {c : Coeff} {d s : ℝ} (J : Jet (modes p) n c d)
    (hd : ∃ b > (0:ℝ), d = b*s) (hn : s ≠ 0) : Test p (n-2) s := by
  obtain ⟨b,hb,he⟩ := hd
  have hne : d ≠ 0 := he.symm ▸ mul_ne_zero hb.ne' hn
  refine ⟨h.certificate J hne,w p / w p^(n-2) * b,
    mul_pos (div_pos h.wp (pow_pos h.wp _)) hb,?_⟩
  change w p / w p^(n-2) * d = _
  rw [he,mul_assoc]

theorem cubic (hr : p.θ/p.β ≠ p.f p.p) : Test p 2 (p.θ/p.β - p.f p.p) :=
  h.test (jet4 _) h.row1 (sub_ne_zero.mpr hr)

theorem quintic (hr : p.θ/p.β = p.f p.p) (hs : p.p ≠ p.pStar) :
    Test p 4 (p.pStar-p.p) := by
  have h4 := h.d4_iff.mpr hr
  exact h.test (jet6 _ h4) (h.row2 h4) (sub_ne_zero.mpr hs.symm)

theorem septic (hr : p.θ/p.β = p.f p.p) (hs : p.p = p.pStar) (hk : p.k ≠ 2/3) :
    Test p 6 (3*p.k-2) := by
  have h4 := h.d4_iff.mpr hr
  have h6 := (h.d6_iff h4).mpr hs
  exact h.test (jet8 _ h4 h6) (h.row3 h4 h6) (by intro hh; apply hk; linarith)

theorem rows (hk : p.k ≠ 2/3) : ∃ n < 8, ∃ s, Test p n s := by
  by_cases hr : p.θ/p.β = p.f p.p
  · by_cases hs : p.p = p.pStar
    · exact ⟨6,by decide,_,h.septic hr hs hk⟩
    · exact ⟨4,by decide,_,h.quintic hr hs⟩
  · exact ⟨2,by decide,_,h.cubic hr⟩

end Weak

namespace Test
variable {p : Params} {n : ℕ} {s : ℝ} (t : Test p n s) (h : Weak p)
include t h

/-- The signed extension is analytic and has the indicated exact order.
The factor in the physical forward displacement is continuous at zero
and has the indicated sign. -/
theorem order_sign :
    (∀ H : Signed p.field (mark p),
      analyticOrderAt (fun r => r * Signed.gap H (LyapOrder.atRad p.field (mark p) r)) 0 = n+1) ∧
    ∃ g : ℝ → ℝ, ∃ b > (0:ℝ), ContinuousAt g 0 ∧ g 0 = b*s ∧ g 0 ≠ 0 ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), rayReturn p.field (mark p) r - r = r^(n+1) * g r := by
  obtain ⟨P,b,hb,he⟩ := t
  obtain ⟨g,hg,hg',hdisp⟩ := P.displacement h.zt h.eval
  refine ⟨P.physical_order h.zt,g,turnTime p.field (mark p)*b/P.K (0,1),
    div_pos (mul_pos h.zt.Tpos hb) P.pos,hg,by rw [hg',he]; ring,?_,hdisp⟩
  rw [hg']
  exact div_ne_zero (mul_ne_zero h.zt.Tpos.ne' P.nz) P.pos.ne'

theorem count :
    ∃ ε > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients p.field,mark p),
      (Flow.field d.1).T (1,0) = 0 → (Flow.field d.1).eval d.2 = 0 →
      ∀ k : ℕ, ∀ Γ : Fin k → Orbit, Function.Injective Γ →
        (∀ i, (Flow.field d.1).PeriodicOrbit (Γ i)) →
        (∀ i, Surrounds (Γ i) d.2) →
        (∀ i, ∃ x ∈ Γ i, dist x (mark p) < ε) → 2*k ≤ n := by
  obtain ⟨P,_⟩ := t
  exact P.count h.zt

end Test


end
end FourCycles.Focus
