module

public import FourCycles.OneShellCertificate

@[expose] public section

/-!
# Polynomial for the reflected shell in Lemma 7.17

For −1/2 < q < 0 the power parameter m is less than −3.
Set m = −3 − n, z = 1 + Z and L = m z − v. Expansion in
the single variable w = M⁻¹ − 1 leaves four strictly positive
coefficient polynomials and a square.
-/

noncomputable section

namespace FourCycles.One.Certificate.Reflected

set_option maxRecDepth 4096

private def a (m z L M : ℝ) := R m z L M - 2*(1-z)*B m z L M*K m z L M

private def a₀ (m z L : ℝ) := a m z L 1
private def a₂ (m z L : ℝ) := a m z L 0
private def a₁ (m z L : ℝ) :=
  (m+1) * ((1+m*z)*N m z L 0 + m*z*N m z L 1) -
  2*(1-z)*(B m z L 1*K m z L 0 + B m z L 0*K m z L 1)
private def b (m z L M : ℝ) := 4*(z-1)*(m+1)*B m z L M
private def q₁ (m z L : ℝ) := 2*Q₀ m z L - Q₁ m z L
private def q₂ (m z L : ℝ) := Q₀ m z L - Q₁ m z L + Q₂ m z L

private def c₁ (m z L : ℝ) := 2*a₀ m z L*a₁ m z L + b m z L 1*Q₀ m z L
private def c₂ (m z L : ℝ) :=
  (a₁ m z L)^2 + 2*a₀ m z L*a₂ m z L + b m z L 1*q₁ m z L + b m z L 0*Q₀ m z L
private def c₃ (m z L : ℝ) := 2*a₁ m z L*a₂ m z L + b m z L 1*q₂ m z L + b m z L 0*q₁ m z L
private def c₄ (m z L : ℝ) := (a₂ m z L)^2 + b m z L 0*q₂ m z L

private theorem expansion (m z L w : ℝ) (hw : 1+w ≠ 0) :
    (1+w)^4 * target m z L (1/(1+w)) =
      (a₀ m z L)^2 + c₁ m z L*w + c₂ m z L*w^2 + c₃ m z L*w^3 + c₄ m z L*w^4 := by
  have ha : a m z L (1/(1+w)) =
      (a₀ m z L + a₁ m z L*w + a₂ m z L*w^2)/(1+w)^2 := by
    unfold a₀ a₁ a₂ a R N K B
    field_simp
    ring
  have hb : B m z L (1/(1+w)) = (B m z L 1 + B m z L 0*w)/(1+w) := by
    unfold B
    field_simp
    ring
  unfold target
  change (1+w)^4 * ((a m z L (1/(1+w)))^2 + _) = _
  rw [ha,hb,Q]
  unfold c₁ c₂ c₃ c₄ q₁ q₂ b
  field_simp
  ring

set_option maxHeartbeats 7000000 in
private theorem positive₁ {n Z v : ℝ} (hn : 0 < n) (hz : 0 < Z) (hv : 0 ≤ v) :
    0 < c₁ (-3-n) (1+Z) ((-3-n)*(1+Z)-v) := by
  unfold c₁ a₀ a₁ a b Q₀ R N K B
  ring_nf
  positivity

set_option maxHeartbeats 7000000 in
private theorem positive₂ {n Z v : ℝ} (hn : 0 < n) (hz : 0 < Z) (hv : 0 ≤ v) :
    0 < c₂ (-3-n) (1+Z) ((-3-n)*(1+Z)-v) := by
  unfold c₂ a₀ a₁ a₂ a b q₁ Q₀ Q₁ R N K B
  ring_nf
  positivity

set_option maxHeartbeats 7000000 in
private theorem positive₃ {n Z v : ℝ} (hn : 0 < n) (hz : 0 < Z) (hv : 0 ≤ v) :
    0 < c₃ (-3-n) (1+Z) ((-3-n)*(1+Z)-v) := by
  unfold c₃ a₁ a₂ a b q₁ q₂ Q₀ Q₁ Q₂ R N K B
  ring_nf
  positivity

set_option maxHeartbeats 7000000 in
private theorem positive₄ {n Z v : ℝ} (hn : 0 < n) (hz : 0 < Z) (hv : 0 ≤ v) :
    0 < c₄ (-3-n) (1+Z) ((-3-n)*(1+Z)-v) := by
  unfold c₄ a₂ a b q₂ Q₀ Q₁ Q₂ R N K B
  ring_nf
  positivity

theorem positive {m z L M : ℝ} (hm : m < -3) (hz : 1 < z) (hL : L ≤ m*z)
    (hM : 0 < M) (hM' : M < 1) : 0 < target m z L M := by
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℝ, 0 < n ∧ m = -3-n := ⟨-3-m,by linarith,by ring⟩
  obtain ⟨Z,hZ,rfl⟩ : ∃ Z : ℝ, 0 < Z ∧ z = 1+Z := ⟨z-1,by linarith,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℝ, 0 ≤ v ∧ L = (-3-n)*(1+Z)-v :=
    ⟨_,sub_nonneg.mpr hL,by ring⟩
  let w := 1/M - 1
  have hw : 0 < w := sub_pos.mpr ((lt_div_iff₀ hM).mpr (by simpa using hM'))
  have he : M = 1/(1+w) := by
    have hw' : 1+w = 1/M := by unfold w; ring
    rw [hw',one_div_one_div]
  have h₁ := positive₁ hn hZ hv
  have h₂ := positive₂ hn hZ hv
  have h₃ := positive₃ hn hZ hv
  have h₄ := positive₄ hn hZ hv
  rw [he]
  apply pos_of_mul_pos_right _ (show 0 ≤ (1+w)^4 by positivity)
  rw [expansion _ _ _ _ (by positivity)]
  positivity

end FourCycles.One.Certificate.Reflected
