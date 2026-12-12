module

public import FourCycles.Shi

@[expose] public section

/-!
# Outer polygon for the second focus

Each sloping side has y=m x+c. Its inward normal velocity is a
quadratic in x. For the left sides, the preceding constraint forces
x ≤ -t, where the constant and both higher coefficients in -x-t
are positive.
-/

namespace FourCycles.Shi
open Set
noncomputable section

def p₂ (m : ℝ) := 1-b*m-ν*m^2-m*(m^2+a*m-10)
def p₁ (m c : ℝ) := 1-b*c-ν*m*(2*c-1)-m*((2*c-1)*m+ν+a*c)
def p₀ (m c : ℝ) := -(ν+m)*c*(c-1)

theorem edge (m c x : ℝ) : Y x (m*x+c) - m*X x (m*x+c) =
    p₂ m * x^2 + p₁ m c * x + p₀ m c := by
  unfold p₂ p₁ p₀ X Y
  ring

/-- Slopes and intercepts in thousandths, with transition abscissas -t. -/
def sides : ℕ → ℝ × ℝ × ℝ
  | 0 => (15,40,0)
  | 1 => (-30,31,1/5)
  | 2 => (-90,-29,1)
  | 3 => (-180,-389,4)
  | 4 => (-340,-2949,16)
  | 5 => (-575,-17989,64)
  | 6 => (-890,-98629,256)
  | 7 => (-1280,-497989,1024)
  | 8 => (-1720,-2300229,4096)
  | 9 => (-2300,-11802949,16384)
  | 10 => (-3000,-57678149,65536)
  | 11 => (-4000,-319822149,262144)
  | 12 => (-5300,-1682970949,1048576)
  | 13 => (-7100,-9232718149,4194304)
  | _ => (0,0,0)

def m (i : ℕ) := (sides i).1/1000
def c (i : ℕ) := (sides i).2.1/1000
def t (i : ℕ) := (sides i).2.2

theorem side_start (i : ℕ) (hi : i < 14) : c i ≤ 1 := by
  interval_cases i <;> norm_num [c,sides]

set_option maxHeartbeats 4000000 in
theorem side_data (i : ℕ) (hl : 0 < i) (hh : i < 14) :
    m i < m (i-1) ∧ c (i-1) - c i = (m (i-1)-m i)*t i ∧
    0 < p₂ (m i) ∧ 0 < 2*p₂ (m i)*t i - p₁ (m i) (c i) ∧
    0 < p₂ (m i)*(t i)^2 - p₁ (m i) (c i)*t i + p₀ (m i) (c i) := by
  interval_cases i <;> norm_num [m,c,t,sides,p₂,p₁,p₀,ν,a,b,δ,ε]

theorem side_inward (i : ℕ) (hh : i < 14) {x y : ℝ}
    (he : y = m i*x+c i) (hprev : m (i-1)*x+c (i-1) ≤ y) :
    0 < Y x y - m i * X x y := by
  rw [he,edge]
  by_cases h : i = 0
  · subst i
    have h2 : 0 < p₂ (m 0) := by norm_num [p₂,m,sides,ν,a,b,δ,ε]
    have hd : (p₁ (m 0) (c 0))^2 < 4*p₂ (m 0)*p₀ (m 0) (c 0) := by
      norm_num [p₂,p₁,p₀,m,c,sides,ν,a,b,δ,ε]
    apply pos_of_mul_pos_right _ h2.le
    linarith only [hd,sq_nonneg (2*p₂ (m 0)*x+p₁ (m 0) (c 0))]
  obtain ⟨hm,hc,h₂,h₁,h₀⟩ := side_data i (by omega) hh
  have hx : 0 ≤ -x-t i := by
    by_contra! hb
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hm) hb,he,hprev,hc]
  linarith only [mul_nonneg h₂.le (sq_nonneg (-x-t i)),mul_nonneg h₁.le hx,h₀]

theorem steep_inward {x y : ℝ} (he : y = slope*x+99/2500) (hb : m 0*x+c 0 ≤ y) :
    0 < Y x y - slope * X x y := by
  have hp : 0 < x := by
    norm_num [m,sides,c] at hb
    unfold slope at he
    linarith
  have hc : 0 < p₂ slope ∧ 0 < p₁ slope (99/2500) ∧ 0 < p₀ slope (99/2500) := by
    norm_num [p₂,p₁,p₀,slope,ν,a,b,δ,ε]
  obtain ⟨h2,h1,h0⟩ := hc
  rw [he,edge]
  positivity

theorem top_inward {x y : ℝ} (he : y = 2/5*x+roof) (hw : -wall ≤ x) :
    Y x y - 2/5 * X x y < 0 := by
  have hc : p₂ (2/5) < 0 ∧ p₁ (2/5) roof < 0 ∧ p₀ (2/5) roof < p₁ (2/5) roof * wall := by
    norm_num [p₂,p₁,p₀,roof,wall,ν,a,b,δ,ε]
  rw [he,edge]
  linarith only [hc.2.2,mul_le_mul_of_nonpos_left hw hc.2.1.le,
    mul_nonpos_of_nonpos_of_nonneg hc.1.le (sq_nonneg x)]

theorem left_inward {y : ℝ} (hb : m 13*(-wall)+c 13 ≤ y) : 0 < X (-wall) y := by
  norm_num [sides,m,c,wall] at hb
  have hy : 132000000 < y := by linarith
  have ha := mul_le_mul_of_nonneg_right coeff_bounds.2.2.2.1 (show 0 ≤ y by linarith)
  unfold X wall
  nlinarith only [ha,hy,coeff_bounds.2.1,sq_nonneg (y-132000000)]

theorem right_inward {y : ℝ} (hy : 0 ≤ y) (ht : y ≤ 2/5*roof+roof) : X roof y < 0 := by
  have ha := mul_le_mul_of_nonneg_right coeff_bounds.2.2.2.1 hy
  have hh := pow_le_pow_left₀ hy ht 2
  unfold X
  unfold roof at hh ht ⊢
  linarith only [ha,ht,hh,coeff_bounds.2.1]

def r : ℝ := 1/10000

/-- A small strictly repelling ellipse around the second focus. -/
def ellipse (x w : ℝ) : ℝ := 24*x^2+5*x*w+w^2

theorem ellipse_outward {x w : ℝ} (he : ellipse x w = r^2) :
    0 < (48*x+5*w)*X x (1+w)+(5*x+2*w)*Y x (1+w) := by
  have heq : 24*x^2+5*x*w+w^2 = 1/100000000 := by
    unfold ellipse r at he
    linarith
  have hsq : x^2+w^2 ≤ 2/100000000 := by
    nlinarith only [heq,sq_nonneg (5*x+w),sq_nonneg x]
  have hlo : 0 < x^2+w^2 := by nlinarith only [heq,sq_nonneg (x-w),sq_nonneg w]
  have hx : -(1/1000) < x ∧ x < 1/1000 := by
    constructor <;> nlinarith only [hsq,sq_nonneg w]
  have hw : -(1/1000) < w ∧ w < 1/1000 := by
    constructor <;> nlinarith only [hsq,sq_nonneg x]
  let A := ν+a*(1+w)-10*x
  let B := 1+x-b*(1+w)
  let C := -ν*(1+w)
  have hab : 499/100 < a ∧ 2499/100 < b := by norm_num [a,b,δ,ε]
  obtain ⟨hn,hn',_,ha,_,hb⟩ := coeff_bounds
  have hwp : 0 < 1+w := by linarith [hw.1]
  have hA : 49/10 < A ∧ A < 51/10 := by
    unfold A
    constructor
    · linarith only [mul_lt_mul_of_pos_right hab.1 hwp,hx.2,hw.1,hn]
    · linarith only [mul_le_mul_of_nonneg_right ha hwp.le,hx.1,hw.2,hn']
  have hB : -(241/10) < B ∧ B < -(239/10) := by
    unfold B
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hb hwp.le,hx.1,hw.2]
    · linarith only [mul_lt_mul_of_pos_right hab.2 hwp,hx.2,hw.1]
  have hC : 0 ≤ C ∧ C < 1/10 := by
    unfold C
    exact ⟨mul_nonneg (neg_nonneg.mpr hn') hwp.le, by
      linarith only [mul_lt_mul_of_pos_right hn hwp,hw.2]⟩
  have hd : (48*x+5*w)*X x (1+w)+(5*x+2*w)*Y x (1+w) =
      (48*A+5*B)*x^2 + (48*(1+w)+5*A+2*B+5*C)*x*w + (5*(1+w)+2*C)*w^2 := by
    unfold A B C X Y
    ring
  rw [hd]
  have h₁ := mul_le_mul_of_nonneg_right
    (show 100 ≤ 48*A+5*B by linarith [hA.1,hB.1]) (sq_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right
    (show 4 ≤ 5*(1+w)+2*C by linarith [hw.1,hC.1]) (sq_nonneg w)
  have h₃ : 0 ≤ 48*(1+w)+5*A+2*B+5*C := by linarith [hw.1,hA.1,hB.1,hC.1]
  have h₄ : 48*(1+w)+5*A+2*B+5*C ≤ 30 := by linarith [hw.2,hA.2,hB.2,hC.2]
  rcases le_total 0 (x*w) with h|h
  · linarith only [h₁,h₂,mul_nonneg h₃ h,hlo,sq_nonneg x]
  · linarith only [h₁,h₂,mul_le_mul_of_nonpos_right h₄ h,hlo,sq_nonneg (5*x+w),sq_nonneg x]

end
end FourCycles.Shi
