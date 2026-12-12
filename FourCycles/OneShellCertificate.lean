module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A polynomial certificate for the mean inequality of Lemma 7.3

For the negative parameters we set N = -m = 3+n, y = mz, L = y+v,
and M = 1/(1+w). After multiplying by N²(1+w)⁴, the constant term
is a square. Each of the four other coefficients in w dominates
an explicit nonnegative sum of squares. The residual polynomials
have nonnegative coefficients in n, y and v. All the expansions
and signs below are checked by Lean.
-/

namespace FourCycles.One.Certificate
noncomputable section
set_option maxRecDepth 4096

def B (m z L M : ℝ) := m*L + M + m*z + m
def K (m z L M : ℝ) := 1 + ((m+2)*M-m)*L + m*z*L
def N (m z L M : ℝ) := (1+L)*(z+K m z L M-1) - L*(1-z)*(M+m*z)
def R (m z L M : ℝ) := (M+m*z)*(m+1)*N m z L M
def Q₀ (m z L : ℝ) :=
  (1+(m*z+2)*L)*(m+1+(m+3)*z*(1+m*z)*L+(2+m*(m+3)*z)*L^2)
def Q₁ (m z L : ℝ) :=
  1+(2*m+4+(m^2+3*m+3)*z)*L +
    (3*m+4+(m^3+4*m^2+7*m+10)*z+m*(3*m+7)*z^2)*L^2 +
    (m+2)*(4+m*(m+4)*z)*L^3
def Q₂ (m z L : ℝ) := L*(m+2)*(1+(m+1+2*z)*L+(m+2)*L^2)
def Q (m z L M : ℝ) := Q₀ m z L + Q₁ m z L*(M-1) + Q₂ m z L*(M-1)^2

def target (m z L M : ℝ) :=
  (R m z L M-2*(1-z)*B m z L M*K m z L M)^2 +
    4*B m z L M*(1-z)*(m+1)*(M-1)*Q m z L M

theorem positive {m z L M : ℝ} (hm : 0 < m) (hz : 0 < z) (hz' : z < 1)
    (hL : 0 < L) (hM : 1 < M) : 0 < target m z L M := by
  have h := sub_pos.mpr hM
  have h' := sub_pos.mpr hz'
  have h'' : 0 < M := by linarith
  unfold target B Q Q₀ Q₁ Q₂
  positivity

private def B' (t y L : ℝ) := -t*L+y-t
private def K₀ (y L : ℝ) := 1+(2+y)*L
private def K' (t y L : ℝ) := 1+(t+y)*L
private def U₀ (t y L : ℝ) := (1+L)*(-y+t*(K₀ y L-1))-L*(t+y)*(1+y)
private def U₁ (t y L : ℝ) := (1+L)*(-y+t*(K' t y L-1))-L*(t+y)*y
private def A₀ (t y L : ℝ) :=
  (1-t)*(1+y)*U₀ t y L - 2*(t+y)*(1+B' t y L)*K₀ y L
private def A₁ (t y L : ℝ) :=
  (1-t)*((1+y)*U₁ t y L+y*U₀ t y L) -
    2*(t+y)*((1+B' t y L)*K' t y L+B' t y L*K₀ y L)
private def A₂ (t y L : ℝ) :=
  (1-t)*y*U₁ t y L - 2*(t+y)*B' t y L*K' t y L

private def Q₀' (t y L : ℝ) :=
  (1+(y+2)*L)*(t*(1-t)+(t-3)*y*(1+y)*L+t*(2+(3-t)*y)*L^2)
private def Q₁' (t y L : ℝ) :=
  t+(t*(4-2*t)-(t^2-3*t+3)*y)*L +
    (t*(4-3*t)+(t^3-4*t^2+7*t-10)*y+(3*t-7)*y^2)*L^2 +
    t*(2-t)*(4+(4-t)*y)*L^3
private def Q₂' (t y L : ℝ) :=
  L*(2-t)*(t+(t*(1-t)-2*y)*L+t*(2-t)*L^2)

private def coeff1 (t y L : ℝ) :=
  2*A₀ t y L*A₁ t y L + 4*(t+y)*(t-1)*(1+B' t y L)*Q₀' t y L

private def coeff2 (t y L : ℝ) :=
  2*A₀ t y L*A₂ t y L + (A₁ t y L)^2 +
    4*(t+y)*(t-1)*((1+B' t y L)*(2*Q₀' t y L-Q₁' t y L) + B' t y L*Q₀' t y L)

private def coeff3 (t y L : ℝ) :=
  2*A₁ t y L*A₂ t y L +
    4*(t+y)*(t-1)*((1+B' t y L)*(Q₀' t y L-Q₁' t y L+Q₂' t y L) +
      B' t y L*(2*Q₀' t y L-Q₁' t y L))

private def coeff4 (t y L : ℝ) :=
  (A₂ t y L)^2 + 4*(t+y)*(t-1)*B' t y L*(Q₀' t y L-Q₁' t y L+Q₂' t y L)

private def squares1 (n y v : ℝ) :=
  (2-y*n)^2*(252+2352*y*n+4*y^2*n^2+4*y^3*n^3) +
  (4-y*n)^2*(330*y+380*y^2*n+4*y^3*n^2+6*y^4*n^3) +
  (6-y*n)^2*(321*y^2+68*y^3*n+44*y^4*n^2+2*y^5*n^3) +
  (6-y*n)^2*(220*y^3+96*y^4*n+22*y^5*n^2) +
  (6-y*n)^2*(104*y^4+72*y^5*n+4*y^6*n^2) +
  (6-y*n)^2*(84*y^5+16*y^6*n) +
  (6-y*n)^2*(14*y^6) +
  v*(3-y*n)^2*(592+1902*y*n+16*y^2*n^2+22*y^3*n^3) +
  v*(5-y*n)^2*(873*y+288*y^2*n+160*y^3*n^2+8*y^4*n^3) +
  v*(5-y*n)^2*(818*y^2+326*y^3*n+90*y^4*n^2) +
  v*(5-y*n)^2*(144*y^3+294*y^4*n+16*y^5*n^2) +
  v*(5-y*n)^2*(316*y^4+72*y^5*n) +
  v*(5-y*n)^2*(80*y^5) +
  v^2*(2-y*n)^2*(3158*n+26*y*n^2+30*y^2*n^3) +
  v^2*(4-y*n)^2*(639+482*y*n+214*y^2*n^2+12*y^3*n^3) +
  v^2*(4-y*n)^2*(1320*y+376*y^2*n+138*y^3*n^2) +
  v^2*(5-y*n)^2*(950*y^2+498*y^3*n+24*y^4*n^2) +
  v^2*(5-y*n)^2*(656*y^3+120*y^4*n) +
  v^2*(5-y*n)^2*(132*y^4) +
  v^3*(1-2*y*n)^2*(4*y*n^3) +
  v^3*(2-y*n)^2*(108*n+108*y*n^2+8*y^2*n^3) +
  v^3*(3-y*n)^2*(944+158*y*n+94*y^2*n^2) +
  v^3*(4-y*n)^2*(304*y+338*y^2*n+16*y^3*n^2) +
  v^3*(4-y*n)^2*(396*y^2+88*y^3*n) +
  v^3*(4-y*n)^2*(120*y^3) +
  v^4*(7-3*y*n)^2*(2*y*n^2) +
  v^4*(4-y*n)^2*(162+94*y*n+4*y^2*n^2) +
  v^4*(4-y*n)^2*(132*y+24*y^2*n) +
  v^4*(4-y*n)^2*(36*y^2)

set_option maxHeartbeats 12000000 in
private theorem coeff1_pos {n y v : ℝ} (hn : 0 < n) (hy : 0 < y) (hv : 0 ≤ v) :
    0 < coeff1 (3+n) y (y+v) := by
  have h : 0 ≤ squares1 n y v := by
    unfold squares1
    positivity
  apply h.trans_lt
  apply sub_pos.mp
  simp only [squares1, coeff1, A₀, A₁, B', K₀, K', U₀, U₁, Q₀']
  ring_nf
  positivity

private def squares2 (n y v : ℝ) :=
  (2-y*n)^2*(5667*y^2+236*y^3*n+139*y^4*n^2+6*y^5*n^3) +
  (2-y*n)^2*(200*y^3+152*y^4*n+54*y^5*n^2) +
  (4-y*n)^2*(272*y^4+144*y^5*n+6*y^6*n^2) +
  (4-y*n)^2*(108*y^5+24*y^6*n) +
  (5-y*n)^2*(24*y^6) +
  v*(1-y*n)^2*(25026*y+370*y^2*n+490*y^3*n^2+24*y^4*n^3) +
  v*(1-y*n)^2*(690*y^2+292*y^3*n+222*y^4*n^2) +
  v*(3-y*n)^2*(356*y^3+594*y^4*n+24*y^5*n^2) +
  v*(4-y*n)^2*(588*y^4+108*y^5*n) +
  v*(5-y*n)^2*(118*y^5) +
  v^2*(1-y*n)^2*(20196+1274*y*n+702*y^2*n^2+36*y^3*n^3) +
  v^2*(1-y*n)^2*(3084*y+570*y^2*n+342*y^3*n^2) +
  v^2*(3-y*n)^2*(1374*y^2+990*y^3*n+36*y^4*n^2) +
  v^2*(3-y*n)^2*(780*y^3+180*y^4*n) +
  v^2*(4-y*n)^2*(222*y^4) +
  v^3*(1-y*n)^2*(3436+440*y*n+234*y^2*n^2) +
  v^3*(3-y*n)^2*(1484*y+726*y^2*n+24*y^3*n^2) +
  v^3*(3-y*n)^2*(684*y^2+132*y^3*n) +
  v^3*(4-y*n)^2*(180*y^3) +
  v^4*(1-y*n)^2*(118*n+60*y*n^2) +
  v^4*(2-y*n)^2*(98+186*y*n+6*y^2*n^2) +
  v^4*(3-y*n)^2*(216*y+36*y^2*n) +
  v^4*(3-y*n)^2*(54*y^2)

set_option maxHeartbeats 12000000 in
private theorem coeff2_pos {n y v : ℝ} (hn : 0 < n) (hy : 0 < y) (hv : 0 ≤ v) :
    0 < coeff2 (3+n) y (y+v) := by
  have h : 0 ≤ squares2 n y v := by
    unfold squares2
    positivity
  apply h.trans_lt
  apply sub_pos.mp
  simp only [squares2, coeff2, A₀, A₁, A₂, B', K₀, K', U₀, U₁, Q₀', Q₁']
  ring_nf
  positivity

private def squares3 (n y v : ℝ) :=
  (1-y*n)^2*(4930*y^2+254*y^3*n+162*y^4*n^2+6*y^5*n^3) +
  (1-y*n)^2*(122*y^3+204*y^4*n+50*y^5*n^2) +
  (2-y*n)^2*(40*y^4+120*y^5*n+4*y^6*n^2) +
  (3-y*n)^2*(92*y^5+16*y^6*n) +
  (4-y*n)^2*(16*y^6) +
  v*(1-y*n)^2*(18796*y+1134*y^2*n+620*y^3*n^2+24*y^4*n^3) +
  v*(1-y*n)^2*(1346*y^2+846*y^3*n+206*y^4*n^2) +
  v*(2-y*n)^2*(428*y^3+530*y^4*n+16*y^5*n^2) +
  v*(3-y*n)^2*(468*y^4+72*y^5*n) +
  v*(4-y*n)^2*(80*y^5) +
  v^2*(2-y*n)^2*(1026*y^2+870*y^3*n+24*y^4*n^2) +
  v^2*(3-y*n)^2*(864*y^3+120*y^4*n) +
  v^2*(4-y*n)^2*(148*y^4) +
  v^3*(2-y*n)^2*(920*y+630*y^2*n+16*y^3*n^2) +
  v^3*(2-y*n)^2*(516*y^2+88*y^3*n) +
  v^3*(3-y*n)^2*(120*y^3) +
  v^4*(2-y*n)^2*(282+170*y*n+4*y^2*n^2) +
  v^4*(2-y*n)^2*(156*y+24*y^2*n) +
  v^4*(3-y*n)^2*(36*y^2)

set_option maxHeartbeats 12000000 in
private theorem coeff3_pos {n y v : ℝ} (hn : 0 < n) (hy : 0 < y) (hv : 0 ≤ v) :
    0 < coeff3 (3+n) y (y+v) := by
  have h : 0 ≤ squares3 n y v := by
    unfold squares3
    positivity
  apply h.trans_lt
  apply sub_pos.mp
  simp only [squares3, coeff3, A₁, A₂, B', K₀, K', U₀, U₁, Q₀', Q₁', Q₂']
  ring_nf
  positivity

private def squares4 (n y v : ℝ) :=
  (2-3*y*n)^2*(243+119*y*n+2*y^3*n^3) +
  (1-y*n)^2*(1040*y^2+70*y^3*n+64*y^4*n^2+2*y^5*n^3) +
  (2-y*n)^2*(272*y^3+132*y^4*n+16*y^5*n^2) +
  (2-y*n)^2*(76*y^4+40*y^5*n+1*y^6*n^2) +
  (19-3*y*n)^2*(1*y^5) +
  (3-y*n)^2*(4*y^6) +
  v*(1-3*y*n)^2*(399*n+6*y^2*n^3) +
  v*(1-y*n)^2*(4252*y+208*y^2*n+244*y^3*n^2+8*y^4*n^3) +
  v*(1-y*n)^2*(122*y^2+390*y^3*n+66*y^4*n^2) +
  v*(1-y*n)^2*(4*y^3+166*y^4*n+4*y^5*n^2) +
  v*(2-y*n)^2*(136*y^4+18*y^5*n) +
  v*(3-y*n)^2*(20*y^5) +
  v^2*(1-y*n)^2*(5832+184*y*n+346*y^2*n^2+12*y^3*n^3) +
  v^2*(1-y*n)^2*(404*y+556*y^2*n+102*y^3*n^2) +
  v^2*(1-y*n)^2*(29*y^2+270*y^3*n+6*y^4*n^2) +
  v^2*(2-y*n)^2*(242*y^3+30*y^4*n) +
  v^2*(3-y*n)^2*(37*y^4) +
  v^3*(1-y*n)^2*(32*n^2+50*y*n^3) +
  v^3*(1-y*n)^2*(24*n+216*y*n^2+8*y^2*n^3) +
  v^3*(1-y*n)^2*(408+342*y*n+70*y^2*n^2) +
  v^3*(1-y*n)^2*(24*y+194*y^2*n+4*y^3*n^2) +
  v^3*(2-y*n)^2*(188*y^2+22*y^3*n) +
  v^3*(3-y*n)^2*(30*y^3) +
  v^4*(2-y*n)^2*(1*n^4) +
  v^4*(2-y*n)^2*(12*n^3) +
  v^4*(3-2*y*n)^2*(11*n^2) +
  v^4*(1-y*n)^2*(4+52*y*n+1*y^2*n^2) +
  v^4*(7-3*y*n)^2*(3*y) +
  v^4*(2-y*n)^2*(9*y^2)

set_option maxHeartbeats 12000000 in
private theorem coeff4_pos {n y v : ℝ} (hn : 0 < n) (hy : 0 < y) (hv : 0 ≤ v) :
    0 < coeff4 (3+n) y (y+v) := by
  have h : 0 ≤ squares4 n y v := by
    unfold squares4
    positivity
  apply h.trans_lt
  apply sub_pos.mp
  simp only [squares4, coeff4, A₂, B', K', U₁, Q₀', Q₁', Q₂']
  ring_nf
  positivity

set_option maxHeartbeats 1600000 in
private theorem expansion (t y L w : ℝ) (ht : t ≠ 0) (hw : 1+w ≠ 0) :
    t^2*(1+w)^4*target (-t) (-y/t) L (1/(1+w)) =
      (A₀ t y L)^2 + coeff1 t y L*w + coeff2 t y L*w^2 +
        coeff3 t y L*w^3 + coeff4 t y L*w^4 := by
  have hB : B (-t) (-y/t) L (1/(1+w)) = (1+B' t y L*(1+w))/(1+w) := by
    unfold B B'; field_simp; ring
  have hA : R (-t) (-y/t) L (1/(1+w)) -
      2*(1-(-y/t))*B (-t) (-y/t) L (1/(1+w))*K (-t) (-y/t) L (1/(1+w)) =
      (A₀ t y L+A₁ t y L*w+A₂ t y L*w^2)/(t*(1+w)^2) := by
    unfold R N K B A₀ A₁ A₂ U₀ U₁ B' K₀ K'
    field_simp
    ring
  have h₀ : Q₀ (-t) (-y/t) L = Q₀' t y L/t := by
    unfold Q₀ Q₀'; field_simp; ring
  have h₁ : Q₁ (-t) (-y/t) L = Q₁' t y L/t := by
    unfold Q₁ Q₁'; field_simp; ring
  have h₂ : Q₂ (-t) (-y/t) L = Q₂' t y L/t := by
    unfold Q₂ Q₂'; field_simp; ring
  unfold target Q
  rw [hA, hB, h₀, h₁, h₂]
  field_simp
  unfold coeff1 coeff2 coeff3 coeff4
  ring

theorem negative {m z L M : ℝ} (hm : m < -3) (hz : z < 0) (hL : m*z ≤ L)
    (hM : 0 < M) (hM' : M < 1) : 0 < target m z L M := by
  let n := -m-3
  let y := m*z
  let v := L-y
  let w := 1/M-1
  have hn : 0 < n := by unfold n; linarith
  have hy : 0 < y := mul_pos_of_neg_of_neg (by linarith) hz
  have hv : 0 ≤ v := sub_nonneg.mpr hL
  have hw : 0 < w := sub_pos.mpr ((lt_div_iff₀ hM).mpr (by linarith))
  have ht : 0 < 3+n := by positivity
  have he := expansion (3+n) y (y+v) w ht.ne' (by linarith)
  have h₁ := coeff1_pos hn hy hv
  have h₂ := coeff2_pos hn hy hv
  have h₃ := coeff3_pos hn hy hv
  have h₄ := coeff4_pos hn hy hv
  have hh : 0 < target (-(3+n)) (-y/(3+n)) (y+v) (1/(1+w)) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ (3+n)^2*(1+w)^4 by positivity)
    rw [he]
    positivity
  have hm' : m ≠ 0 := by linarith
  rwa [show 3+n = -m by unfold n; ring, neg_neg,
    show -y/(-m) = z by unfold y; field_simp,
    show y+v = L by unfold v; ring,
    show 1/(1+w) = M by unfold w; field_simp; ring] at hh

/-! ## Recovery of the rational mean inequality -/

def E (m z L M : ℝ) := (M+m*z)*(1+(m+2)*M*L)+(1-z)*m*(1+L)
def H (m z L M : ℝ) :=
  R m z L M*K m z L M - (1-z)*B m z L M*(K m z L M)^2 -
    (m+1)*(M-1)*Q m z L M

set_option maxHeartbeats 4000000 in
theorem factor (m z L M : ℝ) :
    (m+2)*(M+m*z)*(N m z L M)^2 + (m+2)*(m*z*L-M)*N m z L M*E m z L M +
      z*(1+L)*(E m z L M)^2 = (z+(m+2)*M*L)*H m z L M := by
  unfold H R N K B Q Q₀ Q₁ Q₂ E
  ring

theorem target_def (m z L M : ℝ) :
    target m z L M = (R m z L M)^2 - 4*(1-z)*B m z L M*H m z L M := by
  unfold target H
  ring

theorem rational_identity {m z L M A b X : ℝ} (hz : z ≠ 0)
    (hA : A*(M+m*z) = m*z*(1+L)) (hb : b*(1-z) = z+K m z L M-1)
    (hX : X*(b+A-((m+2)*M-m)*L) = A*b-m*z*L) :
    ((b-X)*(m+1)^2*X^2 - 4*(1+X)*((m+2)*X^2+m*(m+2)*(A-1)*X+A*m)) *
      ((M+m*z)^2*(E m z L M)^2) = (b-X)*m^2*target m z L M := by
  have hXE : X*E m z L M = m*N m z L M := by
    apply mul_left_cancel₀ hz
    unfold E N K
    unfold K at hb
    linear_combination (M+m*z)*(1-z)*hX - (M+m*z)*(X-A)*hb -
      ((1-z)*X-(z+((m+2)*M-m)*L+m*z*L))*hA
  have hD : (b-X)*(1-z)*B m z L M = (1+X)*(M+m*z)*(z+(m+2)*M*L) := by
    have he : (1+X)*E m z L M = B m z L M*K m z L M := by
      rw [add_mul, hXE]
      unfold E N B K
      ring
    have he' : E m z L M - (1-z)*B m z L M = (M+m*z)*(z+(m+2)*M*L) := by
      unfold E B
      ring
    linear_combination B m z L M*hb - he + (1+X)*he'
  let P := (m+2)*X^2+m*(m+2)*(A-1)*X+A*m
  have hp : P*(M+m*z)*(E m z L M)^2 = m^2*(z+(m+2)*M*L)*H m z L M := by
    calc
      _ = (m+2)*(M+m*z)*(X*E m z L M)^2 +
        m*(m+2)*(A*(M+m*z)-(M+m*z))*(X*E m z L M)*E m z L M +
          A*(M+m*z)*m*(E m z L M)^2 := by unfold P; ring
      _ = _ := by rw [hA, hXE]; linear_combination m^2 * factor m z L M
  have hid : ((b-X)*(m+1)^2*X^2 - 4*(1+X)*P) * ((M+m*z)^2*(E m z L M)^2) =
      (b-X)*m^2*target m z L M := by
    rw [target_def, R]
    calc
      _ = (b-X)*(m+1)^2*(M+m*z)^2*(X*E m z L M)^2 -
        4*(1+X)*(M+m*z)*(P*(M+m*z)*(E m z L M)^2) := by ring
      _ = _ := by rw [hXE, hp]; linear_combination 4*m^2*H m z L M*hD
  exact hid

theorem rational {m z L M A b X : ℝ} (hm : m ≠ 0) (hz : z ≠ 0)
    (hbX : X < b) (hpos : 0 < target m z L M)
    (hA : A*(M+m*z) = m*z*(1+L)) (hb : b*(1-z) = z+K m z L M-1)
    (hX : X*(b+A-((m+2)*M-m)*L) = A*b-m*z*L) :
    4*(1+X)*((m+2)*X^2+m*(m+2)*(A-1)*X+A*m) < (b-X)*(m+1)^2*X^2 := by
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (show 0 ≤ (M+m*z)^2*(E m z L M)^2 by positivity)
  rw [rational_identity hz hA hb hX]
  exact mul_pos (mul_pos (sub_pos.mpr hbX) (sq_pos_of_ne_zero hm)) hpos

theorem reflected {m z L M A b X : ℝ} (hm : m ≠ 0) (hz : z ≠ 0)
    (hbX : b < X) (hpos : 0 < target m z L M)
    (hA : A*(M+m*z) = m*z*(1+L)) (hb : b*(1-z) = z+K m z L M-1)
    (hX : X*(b+A-((m+2)*M-m)*L) = A*b-m*z*L) :
    (b-X)*(m+1)^2*X^2 < 4*(1+X)*((m+2)*X^2+m*(m+2)*(A-1)*X+A*m) := by
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ (show 0 ≤ (M+m*z)^2*(E m z L M)^2 by positivity)
  rw [rational_identity hz hA hb hX]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hbX) (sq_pos_of_ne_zero hm)) hpos

end
end FourCycles.One.Certificate
