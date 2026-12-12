module

public import FourCycles.PoleCurvature
public import FourCycles.PoleDeficit

@[expose] public section

/-! # Exterior curvature for the full transformed negative sink profile -/
namespace FourCycles.PoleBasis
noncomputable section
variable {a b z : ℝ}

theorem outer_basis (hz : 0 < z) (he : z < b) (hx : 5*b < 2*a-1) :
    Good (H a b z) (D a b z-D a b 0/9) (D1 a b z) (D2 a b z) ∧
    Good (H a b z) (T b z-T b 0/9) (T1 b z) (T2 b z) ∧
    Good (H a b z) (N a b z-N a b 0/9) (N1 a b z) (N2 a b z) := by
  have hb := hz.trans he
  have ha : 0 < a := by linarith
  have hab : 0 < a-b := by linarith
  have hs := sub_pos.mpr he
  have hj := sub_pos.mpr hx
  have hd := Ddefect_positive hj hz hs
  have ht := Tdefect_positive hj hz hs
  have hn := numerator_positive hj hz hs
  dsimp only at hd ht
  rw [show z+(b-z)=b by ring,show (1+5*b+(2*a-1-5*b))/2=a by ring] at hd ht hn
  obtain ⟨d₁,t₁,n₁⟩ := outer_inc hz he hx
  obtain ⟨d₀,t₀,n₀⟩ := outer_gain hz he hx
  have hD : 0 < D a b 0 := by simp only [D,sub_zero]; positivity
  have hT : 0 < T b 0 := by simp only [T,sub_zero]; positivity
  have hN : 0 < N a b 0 := by simp only [N,G,w,sub_zero,mul_zero,zero_mul,add_zero]; positivity
  refine ⟨⟨by linarith,d₁,hd⟩,⟨by linarith,t₁,ht⟩,⟨by linarith,n₁,?_⟩⟩
  rw [Ndefect a b z hb hz hs.ne']
  positivity

theorem Mix.outer (c : Mix) (hc : c.valid) {γ z : ℝ} (hz : 0 < z) (he : z < c.b)
    (hg : γ ≤ 2/9+c.value 0/9) :
    Good (H c.a c.b z) (2/9-(γ-c.value z)) (c.first z) (c.second z) := by
  obtain ⟨d,t,n⟩ := outer_basis hz he hc.2.1
  have g := ((d.scale hc.2.2.1).add (t.scale hc.2.2.2.1)).add (n.scale hc.2.2.2.2)
  apply g.extend
  unfold Mix.value at hg ⊢
  linarith

end
end FourCycles.PoleBasis

namespace FourCycles.DoubleParams
noncomputable section
variable (p : DoubleParams)

theorem outer_curvature (hp : p.regular) (hl : p.largeNegative) (hg : p.gapBounds)
    {z : ℝ} (hz : 0 < z) (he : z < p.gapScale) :
    PoleBasis.Good (PoleBasis.H (-p.q) p.gapScale z) (2/9-p.slope (1+1/z))
      (p.poleMix.first z) (p.poleMix.second z) := by
  rw [p.slope_poleMix hl.1 hz (sub_pos.mpr he).ne']
  apply p.poleMix.outer (p.poleMix_valid hl hg) hz he
  have hi : p.poleMix.value 0 = p.L := PoleBasis.mix_zero _ _ _ _ _ (hz.trans he)
  rw [hi]
  change p.γ ≤ 2/9+((1-p.q)*p.C+p.γ)/9
  linarith only [p.gamma_lt hp, mul_pos (show 0 < 1-p.q by linarith [hl.2.1]) hl.2.2.1]

end
end FourCycles.DoubleParams
