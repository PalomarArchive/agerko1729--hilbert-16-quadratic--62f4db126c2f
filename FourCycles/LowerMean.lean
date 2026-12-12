module

public import FourCycles.LowerPacked
public import FourCycles.LowerAdjacent

@[expose] public section

/-! # Reciprocal moment comparison across the lower damping root (§7.3) -/

open Set
noncomputable section
namespace FourCycles.DoubleParams

variable (p : DoubleParams)

def χ := p.q-1
def upperPole (y : ℝ) := p.S y / (p.K-y)
def Λ (y : ℝ) := p.q*(p.q+1)/p.χ-(p.q+1)*(1+p.K)/y+p.q*p.K/y^2

theorem S_decr (hq : 1 < p.q) : StrictAntiOn p.S (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (fun t ht => (p.S_deriv ht).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro t ht
  rw [(p.S_deriv ht).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hq) (p.S_pos ht)) ht

theorem Λ_eq (hq : 1 < p.q) {y : ℝ} (hy : 0 < y) : p.S y*p.Λ y = -(p.q*(p.q+1))*p.F y := by
  have hn : p.χ ≠ 0 := (sub_pos.mpr hq).ne'
  have hn' : p.k = -p.χ := by unfold k χ; ring
  unfold Λ F
  rw [hn']
  field_simp
  ring

namespace LowerMean
variable {p}

structure Pair (p : DoubleParams) where
  hp : p.regular
  hq : 1 < p.q
  x : ℝ
  y : ℝ
  hx : x ∈ Ioo 0 1
  hy : y ∈ Ioo 1 p.K
  height : p.F x = p.F y
  pole : p.upperPole y < p.upperPole x

namespace Pair
variable (v : Pair p)

def A := 1/v.x
def B := 1/v.y
def d := p.S v.x-p.S v.y
def z := (v.A*p.S v.x-v.B*p.S v.y)/v.d
def s := v.A+v.B
def t := v.A*v.B
def C := p.K*v.t/v.z
def j := v.s-v.t/v.z

theorem xp : 0 < v.x := v.hx.1
theorem xy : v.x < v.y := v.hx.2.trans v.hy.1
theorem yp : 0 < v.y := v.xp.trans v.xy
theorem Ap : 1 < v.A := (one_lt_div v.xp).mpr v.hx.2
theorem Bp : 0 < v.B := one_div_pos.mpr v.yp
theorem Bo : v.B < 1 := (div_lt_one v.yp).mpr v.hy.1
theorem lt : v.B < v.A := v.Bo.trans v.Ap
theorem dp : 0 < v.d := sub_pos.mpr (p.S_decr v.hq v.xp v.yp v.xy)
theorem zp : 0 < v.z :=
  div_pos (sub_pos.mpr (mul_lt_mul v.lt (sub_pos.mp v.dp).le (p.S_pos v.yp)
    (zero_lt_one.trans v.Ap).le)) v.dp

theorem z_eq : v.z*v.d = v.A*p.S v.x-v.B*p.S v.y := div_mul_cancel₀ _ v.dp.ne'

theorem j_eq : v.j*v.z*v.d = v.A^2*p.S v.x-v.B^2*p.S v.y := by
  unfold j
  rw [sub_mul,div_mul_cancel₀ v.t v.zp.ne',sub_mul,mul_assoc,v.z_eq]
  unfold s t d
  ring

theorem j_lt : v.j < v.z := by
  have he : (v.z-v.j)*v.z*v.d^2 = (v.A-v.B)^2*p.S v.x*p.S v.y := by
    rw [show (v.z-v.j)*v.z*v.d^2 = (v.z*v.d)^2-v.j*v.z*v.d*v.d by ring,v.z_eq,v.j_eq,d]
    ring
  have hh := mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr v.lt)) (p.S_pos v.xp)) (p.S_pos v.yp)
  rw [←he] at hh
  exact sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_left hh (sq_nonneg _)) v.zp.le)

theorem height_eq : (1+p.K)*v.z/p.q = 1/p.χ + p.K*v.j*v.z/(1+p.q) := by
  have he (s : ℝ) : p.F s = -p.S s / p.χ + (1+p.K)/p.q*(1/s*p.S s)
      -p.K/(1+p.q)*((1/s)^2*p.S s) := by
    unfold F
    rw [show p.k = -p.χ by unfold k χ; ring,div_neg]
    simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  have h := v.height
  rw [he,he] at h
  apply mul_right_cancel₀ v.dp.ne'
  have hj := v.j_eq
  have hz := v.z_eq
  unfold A B d at hj hz
  unfold d
  linear_combination h + ((1+p.K)/p.q)*hz - p.K/(1+p.q)*hj

theorem z_bound : p.χ*v.z < p.q := by
  have hq := v.hq
  have hk := v.hp.1
  have ht : 0 < p.χ := sub_pos.mpr hq
  let f := fun s => p.F s-(p.K-1)*(p.S s/p.χ - p.S s/(p.q*s))
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f (p.K*p.S s*(s-1)^2/s^3) s := by
    have he := p.S_deriv hs
    refine ((p.F_deriv v.hp hs).sub
      (((he.div_const p.χ).sub (he.div ((hasDerivAt_id' s).const_mul p.q)
        (mul_pos (zero_lt_one.trans hq) hs).ne')).const_mul (p.K-1))).congr_deriv ?_
    dsimp [Fd,DoubleParams.A]
    field_simp
    unfold k χ
    ring
  have h₁ (a b : ℝ) (ha : 0 < a) (hab : a < b) (hn : 1 ∉ Ioo a b) : f a < f b := by
    refine Excursion.rises hab (fun s hs => (hd s (ha.trans_le hs.1)).continuousAt.continuousWithinAt) ?_
    intro s hs
    have h := ha.trans hs.1
    have he := p.S_pos h
    have hr : s-1 ≠ 0 := sub_ne_zero.mpr fun h => hn (h ▸ hs)
    rw [(hd s h).deriv]
    positivity
  have he := (h₁ _ _ v.xp v.hx.2 (by simp)).trans (h₁ _ _ zero_lt_one v.hy.1 (by simp))
  unfold f at he
  rw [v.height,sub_lt_sub_iff_left,mul_lt_mul_iff_right₀ (sub_pos.mpr hk)] at he
  have hh : (p.S v.x/p.χ-p.S v.x/(p.q*v.x))-(p.S v.y/p.χ-p.S v.y/(p.q*v.y)) =
      (p.q-p.χ*v.z)*v.d/(p.χ*p.q) := by
    rw [sub_mul,mul_assoc,v.z_eq]
    unfold d A B
    field_simp [v.xp.ne',v.yp.ne']
    ring
  have hp := sub_pos.mpr he
  rw [hh] at hp
  exact sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right (by positivity)).mp hp) v.dp.le)

theorem j_bound : (p.q+1)*v.s < 2*p.q*v.j := by
  have hq := v.hq
  have ht : 0 < p.χ := sub_pos.mpr hq
  let f := fun s => p.S s*(2/(p.q+1)*(1/s)^2 - v.s/p.q*(1/s) - (1/s-v.A)*(1/s-v.B))
  have hd (s : ℝ) (hs : 0 < s) :
      HasDerivAt f (p.χ*p.S s/s*(1/s-v.A)*(1/s-v.B)) s := by
    have he := (hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id' s) hs.ne'
    refine ((p.S_deriv hs).mul ((((he.pow 2).const_mul _).sub (he.const_mul _)).sub
      ((he.sub_const _).mul (he.sub_const _)))).congr_deriv ?_
    dsimp
    field_simp
    unfold k χ Pair.s
    ring
  have hmono : StrictAntiOn f (Icc v.x v.y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hd s (v.xp.trans_le hs.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    have h := v.xp.trans hs.1
    rw [(hd s h).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos (mul_pos ht (p.S_pos h)) h)
      (sub_neg.mpr (one_div_lt_one_div_of_lt v.xp hs.1))) (sub_pos.mpr (one_div_lt_one_div_of_lt h hs.2))
  have he := sub_pos.mpr (hmono ⟨le_rfl,v.xy.le⟩ ⟨v.xy.le,le_rfl⟩ v.xy)
  have hh : f v.x-f v.y = (2*p.q*v.j-(p.q+1)*v.s)*(v.z*v.d)/(p.q*(p.q+1)) := by
    unfold f
    rw [show 1/v.x = v.A from rfl,show 1/v.y = v.B from rfl]
    simp only [sub_self,mul_zero,zero_mul,sub_zero]
    rw [show (2*p.q*v.j-(p.q+1)*v.s)*(v.z*v.d) =
      2*p.q*(v.j*v.z*v.d)-(p.q+1)*v.s*(v.z*v.d) by ring,v.j_eq,v.z_eq]
    field_simp
    ring
  rw [hh] at he
  exact sub_pos.mp (pos_of_mul_pos_left ((div_pos_iff_of_pos_right (by positivity)).mp he)
    (mul_pos v.zp v.dp).le)

def R := p.upperPole v.x
def H := p.upperPole v.y
def b := (v.x*v.R - v.y*v.H)/(v.R-v.H)
def E := v.R/(1-v.x)+v.H/(v.y-1)
def X := 1-(v.R-v.H)/v.E
def N := (p.K*v.A-1)*(p.K*v.B-1)/v.d
def V := v.N*((1-v.B)*v.R+(v.A-1)*v.H)

theorem Hp : 0 < v.H := div_pos (p.S_pos v.yp) (sub_pos.mpr v.hy.2)
theorem hr : v.H < v.R := v.pole
theorem Rp : 0 < v.R := v.Hp.trans v.hr
theorem Ep : 0 < v.E := add_pos (div_pos v.Rp (sub_pos.mpr v.hx.2)) (div_pos v.Hp (sub_pos.mpr v.hy.1))

theorem order : v.b < v.x ∧ v.x < v.X ∧ v.X < 1 := by
  have h₁ := sub_pos.mpr v.hx.2
  have h₂ := sub_pos.mpr v.hy.1
  have h₃ := sub_pos.mpr v.hr
  refine ⟨(div_lt_iff₀ h₃).mpr ?_,?_,sub_lt_self _ (div_pos h₃ v.Ep)⟩
  · linarith only [mul_lt_mul_of_pos_right v.xy v.Hp]
  have h : v.R-v.H < (1-v.x)*v.E := by
    unfold E
    rw [mul_add,mul_div_cancel₀ _ h₁.ne']
    linarith only [v.Hp,mul_pos h₁ (div_pos v.Hp h₂)]
  have hh := (div_lt_iff₀ v.Ep).mpr h
  unfold X
  linarith only [hh]

theorem Np : 0 < v.N := by
  have h₁ := v.hp.1
  have h₂ := v.Ap
  have h₃ := v.hy.2
  have h₄ : 1 < p.K*v.B := by rw [B,mul_one_div]; exact (one_lt_div v.yp).mpr h₃
  unfold N
  exact div_pos (mul_pos (by nlinarith) (sub_pos.mpr h₄)) v.dp

theorem Vp : 0 < v.V := mul_pos v.Np (add_pos (mul_pos (sub_pos.mpr v.Bo) v.Rp)
  (mul_pos (sub_pos.mpr v.Ap) v.Hp))

theorem N_eq : v.N*(v.R-v.H) = p.K*v.t - v.z ∧
    v.N*(v.B*v.R-v.A*v.H) = v.t*(p.K*(v.s-v.z)-1) := by
  have h₁ := v.xp.ne'
  have h₂ := v.yp.ne'
  have h₃ := (sub_pos.mpr (v.hx.2.trans v.hp.1)).ne'
  have h₄ := (sub_pos.mpr v.hy.2).ne'
  have h₅ := v.dp.ne'
  unfold N R H z upperPole t s A B
  constructor <;> field_simp <;> unfold d <;> ring

theorem Ct : v.C*v.z = p.K*v.t := div_mul_cancel₀ _ v.zp.ne'
theorem Cp : 1 < v.C := by
  apply (one_lt_div v.zp).mpr
  exact sub_pos.mp (v.N_eq.1 ▸ mul_pos v.Np (sub_pos.mpr v.hr))

theorem VX : (1/v.X)*v.V = v.V+(v.s-v.t-1)*(p.K*v.t-v.z) := by
  rw [←v.N_eq.1]
  have h₁ := v.xp.ne'
  have h₂ := v.yp.ne'
  have h₃ := (sub_pos.mpr v.hx.2).ne'
  have h₄ := (sub_pos.mpr v.hy.1).ne'
  have h₅ := (v.xp.trans v.order.2.1).ne'
  have h₆ := v.Ep.ne'
  rw [one_div_mul_eq_div,div_eq_iff h₅]
  unfold X
  field_simp
  unfold V E s t A B
  field_simp
  ring

theorem V_eq : v.V = p.K*v.t-v.z-v.t*(p.K*(v.s-v.z)-1) := by
  rw [←v.N_eq.1,←v.N_eq.2]
  unfold V
  ring

theorem sign :
    4*p.χ*(1/v.X)*p.K*v.t*(1+2*p.q+(1+2*p.q-p.q*(1/v.X+v.s))*p.K) ≤ (1+2*p.q)^2 := by
  have hq := v.hq
  have hK := v.hp.1
  have hz := v.zp
  have hh : 0 < p.χ := sub_pos.mpr hq
  have ho : 1+p.χ=p.q := by unfold χ; ring
  have ho' : 2+p.χ=p.q+1 := by unfold χ; ring
  let a := p.q*(v.C-1)
  let c := p.q/v.z-p.χ
  let b := p.χ*p.K-c-p.q-a
  have ha : 0 < a := mul_pos (zero_lt_one.trans hq) (sub_pos.mpr v.Cp)
  have hc : 0 < c := sub_pos.mpr ((lt_div_iff₀ hz).mpr v.z_bound)
  have heq : p.q+a+b = p.χ*p.K-c := by unfold b; ring
  have hz₀ : v.z = p.q/(p.χ+c) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold c
    field_simp
    ring
  have ht₀ : v.t = (p.q+a)/((p.χ+c)*p.K) := by
    apply (eq_div_iff (by positivity)).mpr
    unfold a c C
    field_simp
    ring
  have hj₀ : p.q*p.χ*p.K*v.j = (p.q+1)*(p.χ*p.K-c) := by
    have he := v.height_eq
    unfold c
    field_simp at he ⊢
    linarith only [he]
  have hs₀ : p.q*p.χ*p.K*v.s = (p.q+1)*(p.χ*p.K-c)+(p.q+a)*p.χ := by
    rw [←hj₀]
    unfold j a C
    field_simp
    ring
  have hb : 0 < b := by
    have he := mul_lt_mul_of_pos_left v.j_bound (by positivity : 0 < p.q*p.χ*p.K)
    have he' : (p.q+1)*((p.q+1)*(p.χ*p.K-c)+(p.q+a)*p.χ) <
        2*p.q*((p.q+1)*(p.χ*p.K-c)) := by rw [←hs₀,←hj₀]; linarith only [he]
    apply pos_of_mul_pos_right _ (show 0 ≤ (p.q+1)*p.χ by positivity)
    unfold b χ
    unfold χ at he'
    linarith only [he']
  have hd : c*((1+p.χ)+(2+p.χ)*(a+b)) < 1+p.χ+a+b := by
    have he := mul_lt_mul_of_pos_left v.j_lt (by positivity : 0 < p.q*p.χ*p.K)
    rw [hj₀,hz₀,←mul_div_assoc,lt_div_iff₀ (by positivity)] at he
    unfold b χ
    unfold χ at he
    linarith only [he]
  have hw : p.K*v.t-v.z = a/(p.χ+c) := by rw [ht₀,hz₀]; field_simp; ring
  have hv' := v.V_eq
  have hu' := v.VX
  rw [hw] at hv' hu'
  have he := LowShell.sign hh ha hb hc hd (K := p.K) (S := v.s) (u := 1/v.X)
    (by rw [ho,heq]; ring) (ho.symm ▸ hz₀)
    (by rw [ho,ho',heq]; exact hs₀) (by rw [ho]; exact ht₀) hv' v.Vp
    (by rw [mul_div_assoc]; exact hu')
  rwa [ho,show 3+2*p.χ=1+2*p.q by unfold χ; ring] at he

theorem ratio : (v.X-v.b)*(1-v.X)=(v.X-v.x)*(v.y-v.X) := by
  have h₁ := (sub_pos.mpr v.hx.2).ne'
  have h₂ := (sub_pos.mpr v.hy.1).ne'
  have h₃ := (sub_pos.mpr v.hr).ne'
  have h₄ := v.Ep.ne'
  unfold X b
  field_simp
  unfold E
  field_simp
  ring

def Q (_v : Pair p) (x : ℝ) := (p.K-x)*p.Λ x
def D₁ := -p.q*(p.q+1)/p.χ+p.K*v.t*(1+2*p.q+(1+p.q-p.q*v.s)*p.K)
def D₂ := (1/v.X)*p.K*v.t*(-(1+2*p.q)-(1+p.q-p.q*(1/v.X+v.s))*p.K)

theorem secant : v.Q v.x = (v.x-v.b)*v.D₁ := by
  have hz := v.xp.ne'
  have ht := v.yp.ne'
  have hq := v.hq
  have hk : 0 < p.χ := sub_pos.mpr hq
  have hd : v.Q v.y-v.Q v.x = (v.y-v.x)*v.D₁ := by
    unfold Q D₁ Λ s t A B
    field_simp
    ring
  have he : v.R*v.Q v.x = v.H*v.Q v.y := by
    unfold Q R H upperPole
    rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr (v.hx.2.trans v.hp.1)).ne',
      div_mul_cancel₀ _ (sub_pos.mpr v.hy.2).ne',p.Λ_eq hq v.xp,p.Λ_eq hq v.yp,v.height]
  unfold b
  field_simp [(sub_pos.mpr v.hr).ne']
  linear_combination he + v.H*hd

theorem shell : 4*p.χ*(p.K-v.X)*p.Λ v.X ≤ v.X-v.b := by
  have hz := v.xp.ne'
  have ht := v.yp.ne'
  have hX := (v.xp.trans v.order.2.1).ne'
  have hq := v.hq
  have hk : 0 < p.χ := sub_pos.mpr hq
  have hb := sub_pos.mpr (v.order.1.trans v.order.2.1)
  have hQ : v.Q v.X = v.Q v.x+(v.X-v.x)*v.D₁-(v.X-v.x)*(v.y-v.X)*v.D₂ := by
    unfold Q D₁ D₂ Λ s t A B
    field_simp
    ring
  rw [v.secant,←v.ratio] at hQ
  have he : 4*p.χ*(v.D₁-(1-v.X)*v.D₂) =
      4*p.χ*(1/v.X)*p.K*v.t*(1+2*p.q+(1+2*p.q-p.q*(1/v.X+v.s))*p.K)-4*p.q*(p.q+1) := by
    unfold D₁ D₂
    field_simp
    ring
  have hi : 4*p.χ*(v.D₁-(1-v.X)*v.D₂) ≤ 1 := by rw [he]; linarith only [v.sign]
  rw [mul_assoc (4*p.χ)]
  change 4*p.χ*v.Q v.X ≤ _
  rw [hQ]
  linarith only [mul_le_mul_of_nonneg_left hi hb.le]

end Pair
end LowerMean

def lowerBracket (y : ℝ) := p.L/p.k*(p.K-y)+p.U+p.V+(p.K-1)*p.U/(1-y)

theorem lowerBracket_eq (hp : p.regular) {y : ℝ} (hy : 0 < y) (hn : y ≠ 1) (hy' : y < p.K) :
    p.D y = -p.γ*p.F y + p.upperPole y*p.lowerBracket y := by
  rw [p.D_eq hp hy.ne' hn hy'.ne]
  unfold lowerBracket upperPole
  field_simp [sub_ne_zero.mpr hn.symm,(sub_pos.mpr hy').ne',(sub_neg.mpr hy').ne]
  ring

namespace LowerMean.Pair

variable {p} (v : Pair p)

theorem interpolate (hd : p.D v.x = p.D v.y) : p.lowerBracket v.X = p.L/p.k*(v.b-v.X) := by
  rw [p.lowerBracket_eq v.hp v.xp v.hx.2.ne (v.hx.2.trans v.hp.1),
    p.lowerBracket_eq v.hp v.yp v.hy.1.ne' v.hy.2,v.height] at hd
  have he : v.R*p.lowerBracket v.x = v.H*p.lowerBracket v.y := add_left_cancel hd
  have h₁ : (v.R-v.H)/(1-v.X) = v.E := by
    unfold X
    rw [sub_sub_cancel,div_div_cancel₀ (sub_pos.mpr v.hr).ne']
  have h₂ : v.b*(v.R-v.H) = v.x*v.R-v.y*v.H := div_mul_cancel₀ _ (sub_pos.mpr v.hr).ne'
  unfold lowerBracket at he ⊢
  rw [show 1-v.y=-(v.y-1) by ring,div_neg] at he
  unfold E at h₁
  apply mul_right_cancel₀ (sub_pos.mpr v.hr).ne'
  linear_combination he + (p.K-1)*p.U*h₁ - (p.L/p.k)*h₂

theorem excludes (hl : p.L < -1/(4*(1+2*p.q)^2)) (hd : p.D v.x = p.D v.y)
    (he : 0 < p.D v.X) : False := by
  have hq := v.hq
  have hk := v.hp.1
  have hχ : 0 < p.χ := sub_pos.mpr hq
  have hX := v.xp.trans v.order.2.1
  have hx := v.order.2.2
  have hZ := sub_pos.mpr (hx.trans hk)
  have hs := p.S_pos hX
  have hP : 0 < (1+2*p.q)^2 := by positivity
  have hb := sub_pos.mpr (v.order.1.trans v.order.2.1)
  have ht : 1 < 4*p.χ*(1+2*p.q)^2*(p.L/p.k) := by
    rw [show p.k = -p.χ by unfold k χ; ring]
    rw [lt_div_iff₀ (by positivity)] at hl
    field_simp
    linarith only [hl]
  rw [p.lowerBracket_eq v.hp hX hx.ne (hx.trans hk),v.interpolate hd] at he
  have hr : 4*p.χ*(1+2*p.q)^2*(p.K-v.X)*(-p.γ*p.F v.X+p.upperPole v.X*(p.L/p.k*(v.b-v.X))) =
      p.S v.X*(4*p.χ*(p.K-v.X)*p.Λ v.X-4*p.χ*(1+2*p.q)^2*(p.L/p.k)*(v.X-v.b)) := by
    have h := p.Λ_eq hq hX
    unfold γ upperPole
    generalize p.L/p.k = c
    field_simp
    linear_combination -(p.K-v.X)*h
  have hw := mul_pos (by positivity : 0 < 4*p.χ*(1+2*p.q)^2*(p.K-v.X)) he
  rw [hr] at hw
  have hd' := pos_of_mul_pos_right hw hs.le
  linarith only [v.shell,hd',mul_lt_mul_of_pos_right ht hb]

end LowerMean.Pair

theorem Graph.lower_excludes {p : DoubleParams} {m : ℝ} (g : Graph p m) (hp : p.regular)
    (hq : 1 < p.q) (hl : p.L < -1/(4*(1+2*p.q)^2)) (hv : p.V < 0) (hm : 1 ≤ m) (hm' : m < p.K) :
    False := by
  obtain ⟨h,h'⟩ := g.low_only hp hm' hv.le
  have hu : 0 ≤ p.U := by
    rcases hm.lt_or_eq with hh | hh
    · exact (g.U_pos hp.1 h.start.le hh).le
    rw [U,hh,g.R_mark,zero_div]
  obtain ⟨y,hy,x,hx,hf,hd⟩ := h.equal_force hp
  have hx' := g.lp.trans hx.1
  have hy' := hy.2.trans h'
  have hy₀ := zero_lt_one.trans hy.1
  have hle : p.upperPole y < p.upperPole x := by
    by_contra! hn
    have h₁ := div_nonpos_of_nonneg_of_nonpos (mul_nonneg (p.S_pos hx').le hu) (sub_nonpos.mpr hx.2.le)
    have h₂ := div_nonneg (mul_nonneg (p.S_pos hy₀).le hu) (sub_nonneg.mpr hy.1.le)
    have h₃ := mul_lt_mul_of_pos_left (p.S_decr hq hx' hy₀ (hx.2.trans hy.1))
      (show 0 < p.L/p.k from div_pos_of_neg_of_neg (p.L_neg hp hl) (sub_neg.mpr hq))
    have h₄ := mul_le_mul_of_nonpos_left hn hv.le
    rw [p.low_force_repr hp hx' hx.2.ne (hx.2.trans hp.1),
      p.low_force_repr hp hy₀ hy.1.ne' hy',hf] at hd
    unfold T at hd
    unfold upperPole at h₄
    rw [show p.K-y=-(y-p.K) by ring,show p.K-x=-(x-p.K) by ring,div_neg,div_neg] at h₄
    simp only [div_eq_mul_inv] at hd h₁ h₂ h₃ h₄
    linarith only [hd,h₁,h₂,h₃,h₄]
  let v : LowerMean.Pair p := ⟨hp,hq,x,y,⟨hx',hx.2⟩,⟨hy.1,hy'⟩,hf.symm,hle⟩
  apply v.excludes hl hd.symm
  have h₁ := v.order.2
  exact mul_pos (p.S_pos (hx'.trans h₁.1))
    (div_pos (g.below _ ⟨(hx.1.trans h₁.1).le,h₁.2.trans_le hm⟩) (p.A_low hp.1 h₁.2))

end FourCycles.DoubleParams
