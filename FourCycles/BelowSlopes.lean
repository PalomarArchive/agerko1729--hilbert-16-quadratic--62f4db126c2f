module

public import FourCycles.BelowCoordinates
public import FourCycles.SignedVariation

@[expose] public section

/-!
# Threshold crossings below both damping roots

In the restricted projection the pole term divided by z² has
positive derivative on both sides of the section. For J≥0 one
obtains the same sign after including the regular pole.
-/

open Set Filter
open scoped Topology
namespace FourCycles.DoubleParams.Below
noncomputable section
variable (p : DoubleParams)

def z' (y : ℝ) := d p*p.K/(p.K-y)^2
def b' (y : ℝ) := -(p.q*y+2-p.q)/(y-1)^3
def r := -p.U*p.K*d p^2/p.V
def pair (y : ℝ) := J p+r p*p.b 1 y
def Ψ' (y : ℝ) := (r p*b' p y*(1-z p y)+pair p y*z' p y)/(1-z p y)^2
def slope' (y : ℝ) := a p*z p y*(z' p y*(3*z p y-2*δ p+2*Ψ p y)+z p y*Ψ' p y)
def floor := (2*p.q-1)/(2*p.q+1)

theorem Ψ_eq (y : ℝ) : Ψ p y = pair p y/(1-z p y) := by
  unfold Ψ Φ pair r; ring

theorem floor_pos (hq : 1 < p.q) : 0 < floor p := div_pos (by linarith) (by linarith)
theorem floor_lt (hq : 1 < p.q) : floor p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
theorem bpos (hq : 1 < p.q) {y : ℝ} (hy : floor p < y) : 0 < p.q*y+1-p.q := by
  have h := (div_lt_iff₀ (by linarith : 0 < 2*p.q+1)).mp hy
  apply pos_of_mul_pos_right _ (by linarith : 0 ≤ 2*p.q+1)
  linarith only [mul_lt_mul_of_pos_left h (zero_lt_one.trans hq)]

theorem zd {y : ℝ} (hy : y < p.K) : HasDerivAt (z p) (z' p y) y := by
  have h := hasDerivAt_id' y
  exact ((h.const_mul (d p)).div (h.const_sub _) (sub_pos.mpr hy).ne').congr_deriv (by
    dsimp [z']; ring)

theorem bd {y : ℝ} (hy : y ≠ 1) : HasDerivAt (p.b 1) (b' p y) y := by
  have h := hasDerivAt_id' y
  have hn := sub_ne_zero.mpr hy
  refine (((h.const_mul p.q).add_const (p.k*1)).div ((h.sub_const 1).pow 2) (pow_ne_zero 2 hn)).congr_deriv ?_
  dsimp [b',k]; field_simp; ring

theorem Ψd (hp : p.regular) {y : ℝ} (hy : y ≠ 1) (hK : y < p.K) :
    HasDerivAt (Ψ p) (Ψ' p y) y := by
  have hd := (((bd p hy).const_mul (r p)).const_add (J p)).div ((zd p hK).const_sub 1)
    (sub_ne_zero.mpr (z_ne p hp.1 hy hK).symm)
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall (Ψ_eq p))).congr_deriv ?_
  dsimp [Ψ',pair]; ring

theorem sd (hp : p.regular) (hv : p.V ≠ 0) {y : ℝ} (hy : y ≠ 1) (hK : y < p.K) :
    HasDerivAt p.slope (slope' p y) y := by
  have he : p.slope =ᶠ[𝓝 y] fun t => p.γ + a p*z p t^2*(z p t-δ p+Ψ p t) := by
    filter_upwards [eventually_ne_nhds hy,eventually_lt_nhds hK] with t ht hu
    exact slope_eq p hp hv ht hu
  have h := zd p hK
  have hd := ((((h.pow 2).const_mul (a p)).mul ((h.sub_const (δ p)).add (Ψd p hp hy hK))).const_add p.γ)
  exact (hd.congr_of_eventuallyEq he).congr_deriv (by dsimp [slope']; ring)

structure Range : Prop where
  hp : p.regular
  hq : 1 < p.q
  hu : p.U < 0
  hv : 0 < p.V

namespace Range
variable {p} (s : Range p)
include s

theorem ap : 0 < a p := div_pos s.hv (pow_pos (sub_pos.mpr s.hp.1) _)
theorem rp : 0 < r p := div_pos
  (mul_pos (mul_pos (neg_pos.mpr s.hu) (zero_lt_one.trans s.hp.1)) (pow_pos (sub_pos.mpr s.hp.1) _)) s.hv
theorem zp {y : ℝ} (hy : y < p.K) : 0 < z' p y :=
  div_pos (mul_pos (sub_pos.mpr s.hp.1) (zero_lt_one.trans s.hp.1)) (sq_pos_of_pos (sub_pos.mpr hy))

theorem paired_pos (hj : 0 ≤ J p) {y : ℝ} (hy : floor p < y) (hn : y ≠ 1) : 0 < pair p y := by
  apply add_pos_of_nonneg_of_pos hj
  apply mul_pos s.rp
  apply div_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  unfold k; linarith only [bpos p s.hq hy]

theorem psi_inc {y : ℝ} (hy : floor p < y) (hn : y ≠ 1) (hK : y < p.K)
    (hh : 0 ≤ pair p y) : 0 < Ψ' p y := by
  have ha : -(p.q*y+2-p.q) < 0 := by linarith only [bpos p s.hq hy]
  have hz := z_ne p s.hp.1 hn hK
  apply div_pos _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.symm))
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg hh (s.zp hK).le)
  rcases lt_or_gt_of_ne hn with hl | hl
  · have hb : 0 < b' p y := div_pos_of_neg_of_neg ha (Odd.pow_neg (by decide) (sub_neg.mpr hl))
    exact mul_pos (mul_pos s.rp hb) (sub_pos.mpr (z_low p s.hp.1 hl))
  have hb : b' p y < 0 := div_neg_of_neg_of_pos ha (pow_pos (sub_pos.mpr hl) _)
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg s.rp hb) (sub_neg.mpr (z_middle p ⟨hl,hK⟩))

theorem slope_inc {y : ℝ} (hy : floor p < y) (hn : y ≠ 1) (hK : y < p.K)
    (hh : 0 ≤ pair p y) (hs : 2*δ p ≤ 3*z p y+2*Ψ p y) : 0 < deriv p.slope y := by
  have hx := z_pos p s.hp.1 ⟨(floor_pos p s.hq).trans hy,hK⟩
  rw [(sd p s.hp s.hv.ne' hn hK).deriv,slope']
  exact mul_pos (mul_pos s.ap hx) (add_pos_of_nonneg_of_pos
    (mul_nonneg (s.zp hK).le (by linarith only [hs]))
    (mul_pos hx (s.psi_inc hy hn hK hh)))

theorem exterior_cross (hc : 0 ≤ J p ∨ 3/2 < δ p) {y : ℝ} (hy : y ∈ Ioo (floor p) 1)
    (hs : p.γ ≤ p.slope y) : 0 < deriv p.slope y := by
  have hK := hy.2.trans s.hp.1
  have hx := z_pos p s.hp.1 ⟨(floor_pos p s.hq).trans hy.1,hK⟩
  have ht := z_low p s.hp.1 hy.2
  rw [slope_eq p s.hp s.hv.ne' hy.2.ne hK] at hs
  have h := nonneg_of_mul_nonneg_right (show 0 ≤ a p*z p y^2*(z p y-δ p+Ψ p y) by linarith only [hs])
    (mul_pos s.ap (sq_pos_of_pos hx))
  apply s.slope_inc hy.1 hy.2.ne hK _ (by linarith only [hx,h])
  rcases hc with hc | hc
  · exact (s.paired_pos hc hy.1 hy.2.ne).le
  rw [Ψ_eq] at h
  exact ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp (by linarith only [hc,h,ht])).le

theorem middle_cross (hj : 0 ≤ J p) {y : ℝ} (hy : y ∈ Ioo 1 p.K)
    (hs : p.γ-a p/2 ≤ p.slope y) : 0 < deriv p.slope y := by
  have hy' := (floor_lt p s.hq).trans hy.1
  have hx := z_middle p hy
  apply s.slope_inc hy' hy.1.ne' hy.2 (s.paired_pos hj hy' hy.1.ne').le
  rw [slope_eq p s.hp s.hv.ne' hy.1.ne' hy.2] at hs
  have ht : 1 < z p y^3 := one_lt_pow₀ hx (by decide)
  by_contra! hn
  linarith only [hs,mul_lt_mul_of_pos_left ht s.ap,mul_lt_mul_of_pos_left hn
    (mul_pos s.ap (sq_pos_of_pos (zero_lt_one.trans hx)))]

theorem middle_inc (hj : 0 ≤ J p) {x y : ℝ} (hx : 1 < x) (hxy : x < y) (hy : y < p.K)
    (hs : p.γ-a p/2 ≤ p.slope x) : p.slope x < p.slope y := by
  let f := fun u => p.slope u - p.slope x
  have hem (u : ℝ) (hu : u ∈ Icc x y) : u ∈ Ioo 1 p.K := ⟨hx.trans_le hu.1,hu.2.trans_lt hy⟩
  have hder (u : ℝ) (hu : u ∈ Icc x y) : HasDerivAt f (deriv p.slope u) u :=
    (sd p s.hp s.hv.ne' (hem u hu).1.ne' (hem u hu).2).differentiableAt.hasDerivAt.sub_const _
  exact sub_pos.mp (Excursion.upcross (f := f) hxy (fun u hu => (hder u hu).differentiableAt)
    (fun u hu he => by
      rw [(hder u hu).deriv]
      exact s.middle_cross hj (hem u hu) (hs.trans_eq (sub_eq_zero.mp he).symm))
    (show 0 ≤ f x by simp [f]))

end Range

/-- A sufficient condition for monotonicity of the entire matched
exterior slope, including values below γ. -/
def monotoneRange := 0 ≤ J p ∧ ∀ y ∈ Ioo (floor p) 1, 2*δ p ≤ 3*z p y + 2*Ψ p y

namespace Range
variable {p} (s : Range p)
include s

theorem monotone_of_le (hj : 0 ≤ J p) (hd : δ p ≤ J p+3*z p (floor p)/2) : monotoneRange p := by
  refine ⟨hj,fun y hy => ?_⟩
  have hK := hy.2.trans s.hp.1
  have hx := z_pos p s.hp.1 ⟨(floor_pos p s.hq).trans hy.1,hK⟩
  have ht := z_low p s.hp.1 hy.2
  have h₁ := z_inc p s.hp.1 hy.1 hK
  have hb : 0 < p.b 1 y := by
    apply div_pos _ (sq_pos_of_neg (sub_neg.mpr hy.2))
    unfold k
    linarith only [bpos p s.hq hy.1]
  rw [Ψ_eq]
  have h₂ : J p < pair p y / (1-z p y) := by
    apply (lt_div_iff₀ (sub_pos.mpr ht)).mpr
    unfold pair
    linarith only [mul_pos s.rp hb,mul_nonneg hj hx.le]
  linarith only [h₁,h₂,hd]

theorem monotone_of_small (hq : p.q ≤ 2) {m : ℝ} (hm : m < 1) (g : Graph p m) :
    monotoneRange p := by
  have hδ : δ p < 0 := by
    unfold δ d
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq) (sub_pos.mpr s.hp.1).le]
  rcases necessary p s.hp s.hq s.hv g hm with h | h
  · apply s.monotone_of_le h.le
    linarith only [h,hδ,z_pos p s.hp.1 ⟨floor_pos p s.hq,(floor_lt p s.hq).trans s.hp.1⟩]
  linarith only [hδ,h]

theorem exterior_inc (h : monotoneRange p) : StrictMonoOn p.slope (Ioo (floor p) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun y hy =>
    (sd p s.hp s.hv.ne' hy.2.ne (hy.2.trans s.hp.1)).continuousAt.continuousWithinAt)
  intro y hy
  have ht := interior_subset hy
  exact s.slope_inc ht.1 ht.2.ne (ht.2.trans s.hp.1) (s.paired_pos h.1 ht.1 ht.2.ne).le (h.2 y ht)

theorem exterior_above (h : monotoneRange p) {y : ℝ} (hy : y ∈ Ioo (floor p) 1) :
    p.γ-a p/2 < p.slope y := by
  have hK := hy.2.trans s.hp.1
  have hx := z_pos p s.hp.1 ⟨(floor_pos p s.hq).trans hy.1,hK⟩
  have ht : z p y ^ 3 < 1 := pow_lt_one₀ hx.le (z_low p s.hp.1 hy.2) (by decide)
  rw [slope_eq p s.hp s.hv.ne' hy.2.ne hK]
  linarith only [mul_lt_mul_of_pos_left ht s.ap,
    mul_le_mul_of_nonneg_left (h.2 y hy) (mul_pos s.ap (sq_pos_of_pos hx)).le]

theorem inputs (h : monotoneRange p) {u v e i : ℝ → ℝ} {r : ℝ}
    (hu : StrictMonoOn u (Ioo 0 r)) (hv : StrictAntiOn v (Ioo 0 r))
    (he : ∀ t ∈ Ioo 0 r, u t ∈ Ioo (floor p) 1 ∧ e t = p.slope (u t))
    (hi : ∀ t ∈ Ioo 0 r, v t ∈ Ioo 1 p.K ∧ i t = p.slope (v t)) : PrimaryInput r e i := by
  have hmono : StrictMonoOn e (Ioo 0 r) := by
    intro x hx y hy hxy
    rw [(he x hx).2,(he y hy).2]
    exact s.exterior_inc h (he x hx).1 (he y hy).1 (hu hx hy hxy)
  refine ⟨hmono,?_⟩
  intro x y hx hxy hy hle
  have hx' : x ∈ Ioo 0 r := ⟨hx,hxy.trans hy⟩
  have hy' : y ∈ Ioo 0 r := ⟨hx.trans hxy,hy⟩
  have ht : p.γ-a p/2 < e y := by rw [(he y hy').2]; exact s.exterior_above h (he y hy').1
  rcases lt_or_ge (i y) (p.γ-a p/2) with hlt | hgt
  · exact hlt.trans ht
  apply lt_trans _ (hle.trans_lt (hmono hx' hy' hxy))
  rw [(hi y hy').2] at hgt ⊢
  rw [(hi x hx').2]
  exact s.middle_inc h.1 (hi y hy').1.1 (hv hx' hy' hxy) (hi x hx').1.2 hgt

end Range
end
end FourCycles.DoubleParams.Below
