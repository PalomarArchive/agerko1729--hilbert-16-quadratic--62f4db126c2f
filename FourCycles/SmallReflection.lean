module

public import FourCycles.DoubleSmall
public import FourCycles.HyperbolicShell
public import FourCycles.EqualMean

@[expose] public section

/-!
# The reflected mean inequality at a negative index (§7.3)

Work with divided differences of the power functions at the two
positive positions. Only the rational certificate uses negative
arguments. No real power of a negative position is evaluated.
-/

noncomputable section

open Set

namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def lowerPole (y : ℝ) := p.S y / (y - 1)

namespace SmallReflection

variable {p}

structure Pair (p : DoubleParams) where
  hp : p.regular
  hQ : p.q < 0
  l : ℝ
  h : ℝ
  one : 1 < l
  left : l < p.K
  right : p.K < h
  height : p.F l = p.F h
  pole : p.lowerPole l < p.lowerPole h

namespace Pair

variable (v : Pair p)

def Δ := p.S v.h - p.S v.l
def u := p.lowerPole v.h
def t := p.lowerPole v.l
def z := (v.l*p.S v.h - v.h*p.S v.l) / v.Δ
def m (_ : Pair p) := p.k/p.q
def L := v.l*v.h/(v.m*v.z)
def M := v.m/(v.m+2)*(1 - (v.l+v.h)*v.z/(v.l*v.h))
def b := (v.h*v.u - v.l*v.t)/(v.u-v.t)
def X := p.K + (v.u-v.t)/(v.u/(v.h-p.K)+v.t/(p.K-v.l))

theorem hl : 0 < v.l := zero_lt_one.trans v.one
theorem lh : v.l < v.h := v.left.trans v.right
theorem hh : 0 < v.h := v.hl.trans v.lh
theorem hk (v : Pair p) : 0 < p.k := sub_pos.mpr (v.hQ.trans zero_lt_one)
theorem hm : v.m < -1 := by
  unfold m
  apply (div_lt_iff_of_neg v.hQ).mpr
  unfold k
  linarith

theorem hq_ne (v : Pair p) : 1+p.q ≠ 0 := by
  intro h
  exact v.hp.2.2.2.1 (by linarith)

theorem hm_ne : v.m ≠ -3 := by
  intro h
  have he := (div_eq_iff v.hQ.ne).mp h
  apply v.hp.2.2.2.2
  change 1-p.q = -3*p.q at he
  linarith only [he]

theorem hd : 0 < v.Δ := sub_pos.mpr (p.S_incr (v.hQ.trans zero_lt_one) v.hl v.lh)
theorem ht : 0 < v.t := div_pos (p.S_pos v.hl) (sub_pos.mpr v.one)
theorem htu : v.t < v.u := v.pole
theorem hu : 0 < v.u := v.ht.trans v.htu

theorem hz : 1 < v.z := by
  apply (lt_div_iff₀ v.hd).mpr
  have he := (div_lt_div_iff₀ (sub_pos.mpr v.one) (sub_pos.mpr (v.one.trans v.lh))).mp v.pole
  unfold Δ
  nlinarith only [he]

theorem d₁ : p.S v.h/v.h - p.S v.l/v.l = v.z/(v.l*v.h) * v.Δ := by
  unfold z
  field_simp [v.hl.ne',v.hh.ne',v.hd.ne']

theorem d₂ : p.S v.h/v.h^2 - p.S v.l/v.l^2 =
    ((v.l+v.h)*v.z - v.l*v.h)/(v.l*v.h)^2 * v.Δ := by
  unfold z
  field_simp [v.hl.ne',v.hh.ne',v.hd.ne']
  unfold Δ
  ring

theorem product : v.m*v.z*v.L = v.l*v.h := by
  unfold L
  field_simp [(lt_trans v.hm (by norm_num : (-1:ℝ)<0)).ne,(zero_lt_one.trans v.hz).ne']

theorem sum : ((v.m+2)*v.M-v.m)*v.L = -(v.l+v.h) := by
  have hm' : v.m + 2 ≠ 0 := by
    intro h
    have he := (div_eq_iff v.hQ.ne).mp (show v.m = -2 by linarith)
    change 1-p.q = -2*p.q at he
    exact v.hq_ne (by linarith only [he])
  unfold M L
  field_simp [v.hl.ne',v.hh.ne',(lt_trans v.hm (by norm_num : (-1:ℝ)<0)).ne,(zero_lt_one.trans v.hz).ne']
  ring

theorem m_eq : v.m/(v.m+2) = p.k/(1+p.q) := by
  have hq := v.hQ.ne
  have hh : 1+p.q ≠ 0 := v.hq_ne
  unfold m
  rw [show p.k/p.q+2 = (1+p.q)/p.q by field_simp; unfold k; ring]
  field_simp

theorem height_eq : -p.K*(v.M+v.m*v.z) = v.m*v.z*(1+v.L) := by
  have hf : p.F v.h - p.F v.l = v.Δ/p.k + (1+p.K)/p.q * (p.S v.h/v.h-p.S v.l/v.l) -
      p.K/(1+p.q) * (p.S v.h/v.h^2-p.S v.l/v.l^2) := by
    unfold F Δ
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [v.d₁,v.d₂,← v.height,sub_self] at hf
  rw [mul_add (v.m*v.z),mul_one,v.product,M,v.m_eq,m]
  have hq := v.hQ.ne
  have hh : 1+p.q ≠ 0 := v.hq_ne
  have h₁ := v.hl.ne'
  have h₂ := v.hh.ne'
  have h₃ := v.hd.ne'
  have h₄ := v.hk.ne'
  field_simp at hf ⊢
  simp only [zero_mul] at hf
  have he := (mul_eq_zero.mp hf.symm).resolve_left h₃
  linear_combination -he

/-- The geometric mean comparisons depend only on the index,
and so apply unchanged to this chart's two positive positions. -/
theorem bounds (hneg : -1 < p.q) : v.L ≤ v.m*v.z ∧ 0 < v.M ∧ v.M < 1 := by
  let a : Params := ⟨p.q,0,0,0,0⟩
  let Y := Real.sqrt (v.l*v.h)
  have hY := Real.sqrt_pos.mpr (mul_pos v.hl v.hh)
  have hYY : Y^2 = v.l*v.h := Real.sq_sqrt (mul_pos v.hl v.hh).le
  have hlY : v.l < Y := by nlinarith only [hYY,hY,v.hl,mul_lt_mul_of_pos_left v.lh v.hl]
  have hYh : Y < v.h := by nlinarith only [hYY,hY,v.hh,mul_lt_mul_of_pos_right v.lh v.hh]
  have hq : -1 < a.q := hneg
  let D := One.mass a v.h - One.mass a v.l
  let E := One.moment a v.h - One.moment a v.l
  let H := One.moment' a v.h - One.moment' a v.l
  have h₁ := v.hl.ne'
  have h₂ := v.hh.ne'
  have h₃ := v.hd.ne'
  have h₄ := v.hk.ne'
  have h₅ := v.hQ.ne
  have h₆ : 1+p.q ≠ 0 := v.hq_ne
  have heD : D = v.Δ / p.k := by
    change p.S v.h / p.k - p.S v.l / p.k = _
    rw [Δ,sub_div]
  have heE : D * (-(v.m*v.z)) = v.l*v.h * E := by
    change _ = v.l*v.h * (p.S v.h / (v.h * (-p.q)) - p.S v.l / (v.l * (-p.q)))
    rw [heD,m,z]
    field_simp
    ring
  have heH : D * v.M = v.l*v.h * H := by
    change _ = v.l*v.h * (-p.S v.h/(v.h^2*(1+p.q)) - -p.S v.l/(v.l^2*(1+p.q)))
    rw [heD,M,v.m_eq,z]
    field_simp
    unfold Δ
    ring
  have hD : 0 < D := by rw [heD]; exact div_pos v.hd v.hk
  have hH : 0 < H := (One.moment_bounds (p := a) v.hl v.lh hq h₅).1
  have hH' : v.l*v.h*H < D := (mul_lt_mul_left_of_neg v.hQ).mp
    (One.mass_compare (p := a) h₄ hq h₅ v.hl hlY hYh hYY)
  have hE : Y*E < D := One.mean_compare (p := a) h₄ hq v.hQ v.hl hlY hYh hYY
  rw [← heH] at hH'
  have hmz : v.m*v.z < 0 := mul_neg_of_neg_of_pos (by linarith only [v.hm]) (zero_lt_one.trans v.hz)
  have hh : -(v.m*v.z) < Y := by
    apply (mul_lt_mul_iff_right₀ hD).mp
    rw [heE,← hYY]
    nlinarith only [mul_lt_mul_of_pos_left hE hY]
  have hl : v.L ≤ v.m*v.z := (div_le_iff_of_neg hmz).mpr (by
    have h := (sq_lt_sq₀ (neg_pos.mpr hmz).le (show 0 ≤ Y from hY.le)).mpr hh
    rw [neg_sq,hYY] at h
    linarith only [h])
  exact ⟨hl,pos_of_mul_pos_right (heH.symm ▸ mul_pos (mul_pos v.hl v.hh) hH) hD.le,
    (mul_lt_mul_iff_right₀ hD).mp (by simpa using hH')⟩

def d := v.u/(v.h-p.K)+v.t/(p.K-v.l)

theorem dp : 0 < v.d :=
  add_pos (div_pos v.hu (sub_pos.mpr v.right)) (div_pos v.ht (sub_pos.mpr v.left))

theorem order : p.K < v.X ∧ v.X < v.h ∧ v.h < v.b := by
  have h₁ := sub_pos.mpr v.htu
  have h₂ := sub_pos.mpr v.right
  have h₃ := sub_pos.mpr v.left
  have h₄ := div_pos v.ht h₃
  refine ⟨lt_add_of_pos_right _ (div_pos h₁ v.dp),?_,(lt_div_iff₀ h₁).mpr ?_⟩
  · have h : v.u-v.t < (v.h-p.K)*v.d := by
      unfold d
      rw [mul_add,mul_div_cancel₀ _ h₂.ne']
      linarith only [v.ht,mul_pos h₂ h₄]
    have h' := (div_lt_iff₀ v.dp).mpr h
    change p.K + (v.u - v.t) / v.d < _
    linarith only [h']
  · nlinarith only [mul_pos v.ht (sub_pos.mpr v.lh)]

theorem b_eq : -v.b*(1-v.z) = v.z + One.Certificate.K v.m v.z v.L v.M - 1 := by
  rw [One.Certificate.K,v.sum,v.product,b,z]
  have h := (sub_pos.mpr v.htu).ne'
  have h' := v.hd.ne'
  field_simp
  unfold Δ u t lowerPole
  field_simp [(sub_pos.mpr v.one).ne',(sub_pos.mpr (v.one.trans v.lh)).ne']
  ring

theorem X_eq : -v.X*(-v.b+ -p.K - ((v.m+2)*v.M-v.m)*v.L) = (-p.K)*(-v.b) - v.m*v.z*v.L := by
  rw [v.sum,v.product]
  have he : v.X = p.K + (v.u-v.t)/v.d := rfl
  rw [he,b]
  field_simp [v.dp.ne',(sub_pos.mpr v.htu).ne']
  unfold d
  field_simp [(sub_pos.mpr v.right).ne',(sub_pos.mpr v.left).ne']
  ring

theorem shell : 4*(v.X-1)*p.G v.X < (v.b-v.X)*v.X^2 := by
  have hpos : 0 < One.Certificate.target v.m v.z v.L v.M := by
    rcases lt_or_gt_of_ne v.hp.2.2.2.1 with h | h
    · have he : p.k = -p.q+1 := by unfold k; ring
      have hm : v.m = -(-p.q+1)/(-p.q) := by unfold m; rw [he,neg_div_neg_eq]
      have hz : v.z = (v.l*v.h^(-p.q+1)-v.h*v.l^(-p.q+1))/(v.h^(-p.q+1)-v.l^(-p.q+1)) := by
        unfold z Δ S
        rw [he]
      exact SinhPair.reflected (by linarith : 1 < -p.q) v.hl v.lh hm v.hz hz rfl rfl
    obtain ⟨hl,h₁,h₂⟩ := v.bounds h
    have hm : v.m < -2 := by
      apply (div_lt_iff_of_neg v.hQ).mpr
      unfold k
      linarith only [h]
    exact One.Certificate.Reflected.positive_below hm v.hm_ne v.hz hl h₁ h₂
  have hm : v.m ≠ 0 := by linarith only [v.hm]
  have hz := (zero_lt_one.trans v.hz).ne'
  have h := One.Certificate.reflected hm hz (neg_lt_neg (v.order.2.1.trans v.order.2.2))
    hpos v.height_eq v.b_eq v.X_eq
  have hq : p.q ≠ 0 := v.hQ.ne
  have ha : (v.m+1)^2*p.q^2 = 1 := by unfold m k; field_simp; ring
  have hb : ((v.m+2)*(-v.X)^2 + v.m*(v.m+2)*(-p.K-1)*(-v.X)+(-p.K)*v.m)*p.q^2 =
      p.G v.X := by
    unfold m G k
    field_simp
    ring
  have hh := mul_lt_mul_of_pos_right h (sq_pos_of_ne_zero hq)
  rw [show (-v.b - -v.X) * (v.m+1)^2 * (-v.X)^2 * p.q^2 =
    -(v.b-v.X)*v.X^2*((v.m+1)^2*p.q^2) by ring,ha,mul_one,mul_assoc,hb] at hh
  linarith only [hh]

end Pair
end SmallReflection

def reflectedBracket (y : ℝ) := -p.L/p.k*(y-1)+p.U+p.V+(p.K-1)*p.V/(y-p.K)

theorem reflectedBracket_eq (hp : p.regular) {y : ℝ} (hy : 1 < y) (hn : y ≠ p.K) :
    -p.D y = p.γ*p.F y + p.lowerPole y*p.reflectedBracket y := by
  rw [p.D_eq hp (zero_lt_one.trans hy).ne' hy.ne' hn]
  unfold lowerPole reflectedBracket
  field_simp [(sub_pos.mpr hy).ne']
  ring

namespace SmallReflection.Pair

variable {p} (v : Pair p)

theorem interpolate (hd : p.D v.l = p.D v.h) :
    p.reflectedBracket v.X = p.L/p.k*(v.b-v.X) := by
  have heq : v.u * p.reflectedBracket v.h = v.t * p.reflectedBracket v.l := by
    have h₁ := p.reflectedBracket_eq v.hp v.one v.left.ne
    have h₂ := p.reflectedBracket_eq v.hp (v.one.trans v.lh) v.right.ne'
    rw [hd,v.height] at h₁
    unfold u t
    linarith only [h₁,h₂]
  have h₁ : (v.X-p.K)*v.d = v.u-v.t := by
    change (p.K+(v.u-v.t)/v.d-p.K)*v.d = _
    rw [add_sub_cancel_left,div_mul_cancel₀ _ v.dp.ne']
  have h₂ : v.b*(v.u-v.t) = v.h*v.u-v.l*v.t := div_mul_cancel₀ _ (sub_pos.mpr v.htu).ne'
  have h₃ : v.u*p.reflectedBracket v.h - v.t*p.reflectedBracket v.l =
      (-p.L/p.k*(v.b-1)+p.U+p.V)*(v.u-v.t) + (p.K-1)*p.V*v.d := by
    unfold reflectedBracket d
    rw [show p.K-v.l = -(v.l-p.K) by ring,div_neg]
    linear_combination p.L/p.k*h₂
  have hx := (sub_pos.mpr v.order.1).ne'
  have h' : (v.u-v.t)/(v.X-p.K) = v.d := by rw [← h₁,mul_div_cancel_left₀ _ hx]
  rw [heq,sub_self,← h'] at h₃
  apply mul_right_cancel₀ (sub_pos.mpr v.htu).ne'
  unfold reflectedBracket
  linear_combination -h₃

theorem excludes (hl : p.L < -1/(4*(1+2*p.q)^2)) (hd : p.D v.l = p.D v.h)
    (hx : p.D v.X < 0) : False := by
  have hh := v.order
  have hX := v.hp.1.trans hh.1
  have hxp := zero_lt_one.trans hX
  have hs := p.S_pos hxp
  have hk := v.hk
  have hP : 0 < (1+2*p.q)^2 := sq_pos_of_ne_zero v.hp.2.2.2.2
  have hJ : 0 < p.lowerPole v.X := div_pos hs (sub_pos.mpr hX)
  have hb := sub_pos.mpr (hh.2.1.trans hh.2.2)
  have h := p.reflectedBracket_eq v.hp hX hh.1.ne'
  rw [v.interpolate hd] at h
  have he := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hl hk) hb) hJ
  have hpos : 0 < p.γ*p.F v.X + p.lowerPole v.X * (-1/(4*(1+2*p.q)^2)/p.k*(v.b-v.X)) := by
    linarith only [he,h,hx]
  rw [p.G_eq v.hp hxp, lowerPole] at hpos
  have hd' : 0 < 4*(1+2*p.q)^2*p.k*(v.X-1)*v.X^2 := by positivity
  have hs' := mul_pos hpos hd'
  have ht : (p.S v.X * p.G v.X / ((1+2*p.q)^2*v.X^2*p.k) +
      p.S v.X/(v.X-1)*(-1/(4*(1+2*p.q)^2)/p.k*(v.b-v.X))) *
      (4*(1+2*p.q)^2*p.k*(v.X-1)*v.X^2) =
      p.S v.X * (4*(v.X-1)*p.G v.X - (v.b-v.X)*v.X^2) := by
    generalize ht : 1+2*p.q = t
    have hn : t ≠ 0 := ht ▸ v.hp.2.2.2.2
    field_simp [(sub_pos.mpr hX).ne']
    ring
  rw [ht] at hs'
  exact (mul_neg_of_pos_of_neg hs (sub_neg.mpr v.shell)).not_gt hs'

end SmallReflection.Pair

/-- Negative index, nonpositive inactive lower residue, and
nonnegative upper residue. No periodic graph surrounds this mark. -/
theorem Graph.all_reflected {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hp : p.regular) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : 1 < m) (hm' : m ≤ p.K) (hu : p.U ≤ 0) (hv : 0 ≤ p.V) : False := by
  obtain ⟨h,h'⟩ := g.high_only hp hm hu
  obtain ⟨i,hi,e,he,hf,hd⟩ := h.equal_force hp
  have h₁ := h'.trans hi.1
  have h₂ := hp.1.trans he.1
  have hip := zero_lt_one.trans h₁
  have hep := zero_lt_one.trans h₂
  have hia := p.A_middle ⟨h₁,hi.2⟩
  have hea := p.A_high hp.1 he.1
  have hle : p.lowerPole i < p.lowerPole e := by
    by_contra! hn
    have hpi := div_nonpos_of_nonneg_of_nonpos (mul_nonneg (p.S_pos hip).le hv)
      (sub_nonpos.mpr hi.2.le)
    have hpe := div_nonneg (mul_nonneg (p.S_pos hep).le hv) (sub_nonneg.mpr he.1.le)
    rw [p.D_high hp hip hia.ne,p.D_high hp hep hea.ne',hf] at hd
    have hh := mul_lt_mul_of_neg_left (p.S_incr (hQ.trans zero_lt_one) hip (hi.2.trans he.1))
      (div_neg_of_neg_of_pos (p.L_neg hp hl) (show 0 < p.k from sub_pos.mpr (hQ.trans zero_lt_one)))
    have hh' := mul_le_mul_of_nonpos_left hn hu
    unfold lowerPole at hh'
    unfold smoothHigh at hd
    linarith only [hd,hpe,hpi,hh,hh']
  let v : SmallReflection.Pair p := ⟨hp,hQ,i,e,h₁,hi.2,he.1,hf,hle⟩
  apply v.excludes hl hd
  have hX := v.order
  exact mul_neg_of_pos_of_neg (p.S_pos (zero_lt_one.trans (hp.1.trans hX.1)))
    (div_neg_of_neg_of_pos (g.above _ ⟨hm'.trans_lt hX.1,(hX.2.1.trans he.2).le⟩)
      (p.A_high hp.1 hX.1))

theorem Graph.negative_reflected {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hp : p.regular) (_hq : -1 < p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : 1 < m) (hm' : m ≤ p.K) (hu : p.U ≤ 0) (hv : 0 ≤ p.V) : False :=
  g.all_reflected hp hQ hl hm hm' hu hv

theorem Graph.reflected_exclusion {p : DoubleParams} {m : ℝ} (g : Graph p m)
    (hp : p.regular) (hq : -(1/2) < p.q) (hQ : p.q < 0) (hl : p.L < -1/(4*(1+2*p.q)^2))
    (hm : 1 < m) (hm' : m ≤ p.K) (hu : p.U ≤ 0) (hv : 0 ≤ p.V) : False :=
  g.negative_reflected hp (by linarith) hQ hl hm hm' hu hv

end FourCycles.DoubleParams
