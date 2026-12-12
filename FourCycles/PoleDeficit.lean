module

public import FourCycles.PoleCombo
public import FourCycles.LargeNegative

@[expose] public section

/-! # The upper root profile as a combination of three basis functions -/
namespace FourCycles.PoleBasis
noncomputable section

structure Mix where
  a : ℝ
  b : ℝ
  d : ℝ
  t : ℝ
  n : ℝ

namespace Mix
variable (c : Mix)
def valid : Prop := 0 < c.b ∧ 5*c.b < 2*c.a-1 ∧ 0 < c.d ∧ 0 < c.t ∧ 0 < c.n
def value (z : ℝ) := c.d*D c.a c.b z + c.t*T c.b z + c.n*N c.a c.b z
def first (z : ℝ) := c.d*D1 c.a c.b z + c.t*T1 c.b z + c.n*N1 c.a c.b z
def second (z : ℝ) := c.d*D2 c.a c.b z + c.t*T2 c.b z + c.n*N2 c.a c.b z

theorem deriv {z : ℝ} (hn : c.b-z ≠ 0) : HasDerivAt c.value (c.first z) z :=
  (((Dd c.a c.b z).const_mul c.d).add ((Td c.b z hn).const_mul c.t)).add
    ((Nd c.a c.b z hn).const_mul c.n)

theorem deriv₂ {z : ℝ} (hn : c.b-z ≠ 0) : HasDerivAt c.first (c.second z) z :=
  (((Dd1 c.a c.b z).const_mul c.d).add ((Td1 c.b z hn).const_mul c.t)).add
    ((Nd1 c.a c.b z hn).const_mul c.n)

theorem increases (hv : c.valid) {z : ℝ} (hz : 0 < z) (he : z < c.b) :
    c.value 0 < c.value z := by
  obtain ⟨hd,ht,hn⟩ := outer_gain hz he hv.2.1
  exact add_lt_add (add_lt_add (mul_lt_mul_of_pos_left hd hv.2.2.1)
    (mul_lt_mul_of_pos_left ht hv.2.2.2.1)) (mul_lt_mul_of_pos_left hn hv.2.2.2.2)
end Mix

def mix (a b L U V : ℝ) : Mix :=
  ⟨a,b,b*U,b*(L-U*b*(a-b)-(1+a)*V*b*(a-b)/(1+b)),b^2*V/(1+b)⟩

theorem mix_zero (a b L U V : ℝ) (hb : 0 < b) :
    (mix a b L U V).value 0 = L := by
  simp only [mix,Mix.value,D,T,N,G,w,sub_zero,add_zero]
  field_simp; ring

theorem mix_formula (a b L U V z : ℝ) (hb : 0 < b) (hz : 0 < z) (h : b-z ≠ 0) :
    let K := 1+1/b
    let y := 1+1/z
    (mix a b L U V).value z =
      y^2/((y-1)*(y-K)) *
        (L+U*((-a*y+(1+a)*1)/(y-1)^2)+V*((-a*y+(1+a)*K)/(y-K)^2)) := by
  dsimp only
  rw [show 1+1/z-(1+1/b)=(b-z)/(b*z) by field_simp; ring,
    show 1+1/z-1=1/z by ring]
  simp only [mix,Mix.value,D,T,N,G,w]
  field_simp; ring

end
end FourCycles.PoleBasis

namespace FourCycles.DoubleParams
noncomputable section
variable (p : DoubleParams)

def poleMix := PoleBasis.mix (-p.q) p.gapScale p.L p.U p.V

theorem poleMix_valid (h : p.largeNegative) (hg : p.gapBounds) : p.poleMix.valid := by
  obtain ⟨hK,hq,_,_,hU,hV⟩ := h
  have hb : 0 < p.gapScale := one_div_pos.mpr (sub_pos.mpr hK)
  have hk : 0 < 1-p.q := by linarith
  have hh := hg.2
  unfold gapDelta k at hh
  simp only [poleMix,PoleBasis.mix,PoleBasis.Mix.valid]
  refine ⟨hb,by linarith [hg.1],by positivity,mul_pos hb ?_,by positivity⟩
  field_simp at hh ⊢
  linarith

theorem slope_poleMix (hK : 1 < p.K) {z : ℝ} (hz : 0 < z) (hn : p.gapScale-z ≠ 0) :
    p.slope (1+1/z) = p.γ-p.poleMix.value z := by
  have hb : 0 < p.gapScale := one_div_pos.mpr (sub_pos.mpr hK)
  have eq := PoleBasis.mix_formula (-p.q) p.gapScale p.L p.U p.V z hb hz hn
  dsimp only at eq
  rw [show 1+1/p.gapScale=p.K by simp [gapScale], neg_neg, ← sub_eq_add_neg] at eq
  unfold slope A B b k poleMix
  rw [eq]

theorem outer_slope_negative (hl : p.largeNegative) (hg : p.gapBounds)
    {z : ℝ} (hz : 0 < z) (he : z < p.gapScale) :
    p.slope (1+1/z) < 0 := by
  have h := p.poleMix.increases (p.poleMix_valid hl hg) hz he
  have hk : 0 < (1-p.q)*p.C := mul_pos (by linarith [hl.2.1]) hl.2.2.1
  rw [p.slope_poleMix hl.1 hz (sub_pos.mpr he).ne']
  have hi : p.poleMix.value 0 = p.L :=
    PoleBasis.mix_zero _ _ _ _ _ (hz.trans he)
  rw [hi] at h
  change (1-p.q)*p.C+p.γ < _ at h
  linarith

end
end FourCycles.DoubleParams
