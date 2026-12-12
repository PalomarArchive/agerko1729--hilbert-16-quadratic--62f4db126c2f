module

public import FourCycles.WorkMoments

@[expose] public section

/-! # Logarithmic derivatives of the normalized work moments (§7.2) -/

namespace FourCycles.SinhPair
open Real Set Filter FourCycles.Saddle FourCycles.One
open scoped Topology
noncomputable section

def rateY (m A x y : ℝ) := (a x (m+2)-a x m-ratio m A x y*delta x m)/2
def rateW (m A x y : ℝ) := rateY m A x y+a x |m-1|-a x 2
def rateE (m A x y : ℝ) := 2*rateY m A x y+a x (2*m)-a x 2

theorem Root.rates {m A x y : ℝ} (h : Root m A x y) :
    2*rateW m A x y < rateE m A x y ∧
    (A ≤ m → -2*rateW m A x y < rateE m A x y) ∧
    (Narrow m A → -rateW m A x y < rateE m A x y) := by
  unfold rateW rateE rateY
  refine ⟨by linarith only [variation_pos h.x_pos h.m_pos],?_,?_⟩
  · intro he
    have ht := h.positive₂ he
    unfold test₂ at ht
    linarith only [ht]
  intro he
  have ht := h.positive₁ he
  unfold test₁ at ht
  linarith only [ht]

theorem Root.rate_eq {m A x y : ℝ} (h : Root m A x y) :
    rateY m A x y*(2*b m A x+c m A y) = b m A x*r (m+2) x - (b m A x+c m A y)*r m x := by
  have hd := h.denom
  unfold rateY ratio delta r
  rw [a_eq h.m_pos,a_eq (show 0 < m+2 by linarith only [h.m_pos]),a_eq zero_lt_one,one_mul]
  field_simp
  ring

theorem Root.y_deriv {m A : ℝ} {X Y : ℝ → ℝ} {t dx : ℝ}
    (h : Root m A (X t) (Y t)) (hX : HasDerivAt X dx t) (hY : DifferentiableAt ℝ Y t)
    (heq : ∀ᶠ u in 𝓝 t, R m (X u)*(Y u)^2 = c m A (Y u)+b m A (X u)) :
    HasDerivAt Y (Y t*(dx/X t)*rateY m A (X t) (Y t)) t := by
  let M := R m (X t)
  let v := dx/X t
  let f := r m (X t)
  let g := r (m+2) (X t)
  let B := b m A (X t)
  let C := c m A (Y t)
  let Z := rateY m A (X t) (Y t)
  have he : M*(Y t)^2 = C+B := h.quadratic
  have hd : HasDerivAt (fun u => R m (X u)) (M*f*v) t := by
    convert! (R_deriv h.m_pos h.x_pos).comp t hX using 1
    unfold M f v; ring
  have hB : HasDerivAt (fun u => b m A (X u)) (B*g*v) t := by
    have hu := (R_deriv (show 0 < m+2 by linarith only [h.m_pos]) h.x_pos).comp t hX
    convert! hu.const_mul (m*A/(m+2)) using 1
    unfold B b g v; ring
  have hl := hd.mul (hY.hasDerivAt.pow 2)
  have hr := (hY.hasDerivAt.const_mul (m*(A-1))).add hB
  have he' := hl.unique (hr.congr_of_eventuallyEq heq)
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he'
  change M*f*v*Y t^2 + M*(2*Y t*deriv Y t) = m*(A-1)*deriv Y t+B*g*v at he'
  have hg : Z*(2*B+C) = B*g-(B+C)*f := h.rate_eq
  have hh : deriv Y t*(2*B+C) = (Y t*v*Z)*(2*B+C) := by
    unfold C c at he hg ⊢
    linear_combination Y t*he' - (2*deriv Y t + Y t*f*v)*he - Y t*v*hg
  have hi : deriv Y t = Y t*(dx/X t)*rateY m A (X t) (Y t) :=
    mul_right_cancel₀ h.denom.ne' hh
  rw [← hi]
  exact hY.hasDerivAt

variable {p : Params} {l n : ℝ}

theorem local_pair (hp : p.saddleRange) (h : Pair p l n) :
    ∀ᶠ u in 𝓝 (height p l), Pair p (left p u) (right p u) := by
  have hl : 0 < l/2 := by linarith only [h.pos]
  have hl' : l/2 < l := by linarith only [h.pos]
  have hn : n < n+1 := by linarith
  have ht := height_pos p hp h.pos h.lower.ne
  have hu := height_anti p hp ⟨hl,(hl'.trans h.lower).le⟩ ⟨h.pos,h.lower.le⟩ hl'
  have hv := height_mono p hp h.upper.le (h.upper.trans hn).le hn
  filter_upwards [eventually_gt_nhds ht,eventually_lt_nhds hu,
    eventually_lt_nhds (h.equal.trans_lt hv)] with t ht hu hv
  obtain ⟨h₁,h₂,h₃,_⟩ := left_spec p hp hl (hl'.trans h.lower) ⟨ht,hu.le⟩
  obtain ⟨h₄,_,h₅,_⟩ := right_spec p hp (h.upper.trans hn) ⟨ht,hv.le⟩
  exact ⟨hl.trans_le h₁,h₂,h₄,h₃.trans h₅.symm⟩

theorem log_derivatives (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) (hm' : m p < 2)
    (h : Pair p l n) :
    let x := X p l n
    let y := Y l n
    Root (m p) p.A x y ∧ ∃ d, 0 < d ∧
      HasDerivAt (fun u => w p (left p u) (right p u)) (w p l n*d*rateW (m p) p.A x y) (height p l) ∧
      HasDerivAt (fun u => E p (left p u) (right p u)) (E p l n*d*rateE (m p) p.A x y) (height p l) := by
  let x := fun t => X p (left p t) (right p t)
  let y := fun t => Y (left p t) (right p t)
  let t := height p l
  have hL : left p t = l := (h.final hp).1
  have hN : right p t = n := (h.final hp).2
  have hm : 0 < m p := div_pos hk hq
  have hl : HasDerivAt (left p) (heightD p l)⁻¹ t := left_deriv p hp h.pos h.lower
  have hn : HasDerivAt (right p) (heightD p n)⁻¹ t := by
    rw [show t=height p n from h.equal]; exact right_deriv p hp h.upper
  have hl' := hl.log (hL.symm ▸ h.pos.ne')
  have hn' := hn.log (hN.symm ▸ h.high.ne')
  let dx := p.q*(((heightD p n)⁻¹/n-(heightD p l)⁻¹/l)/2)
  have hdx : 0 < dx := by
    have dl : (heightD p l)⁻¹ < 0 := by
      rw [← one_div]; exact one_div_neg.mpr (heightD_left p h.pos h.lower)
    exact mul_pos hq (div_pos (sub_pos.mpr ((div_neg_of_neg_of_pos dl h.pos).trans
      (div_pos (inv_pos.mpr (heightD_right p h.high h.upper)) h.high))) (by norm_num))
  have hx : HasDerivAt x dx t := by
    have ht := ((hn'.sub hl').div_const 2).const_mul p.q
    rw [hL,hN] at ht
    exact ht
  have hy : DifferentiableAt ℝ y t := ((hn'.add hl').div_const 2).exp.differentiableAt
  have hx' : x t=X p l n := by unfold x; rw [hL,hN]
  have hy' : y t=Y l n := by unfold y; rw [hL,hN]
  have hroot : Root (m p) p.A (x t) (y t) := by
    rw [hx',hy']
    exact ⟨X_pos hq h.pos (h.lower.trans h.upper),exp_pos _,hm,hm',hp.1,
      quadratic hq hk h.pos (h.lower.trans h.upper) h.equal⟩
  have hyd := hroot.y_deriv hx hy (by
    filter_upwards [local_pair hp h] with u hu
    exact quadratic hq hk hu.pos (hu.lower.trans hu.upper) hu.equal)
  let d := dx / x t
  have hd : 0 < d := div_pos hdx hroot.x_pos
  have hP {j : ℝ} (hj : 0 ≤ j) : HasDerivAt (fun u => P j (x u)) (P j (x t)*d*a (x t) j) t := by
    convert! (P_deriv hroot.x_pos hj).comp t hx using 1
    unfold d; ring
  have h₂ := hP (show (0:ℝ) ≤ 2 by norm_num)
  have h₂' := (P_pos hroot.x_pos (show (0:ℝ) ≤ 2 by norm_num)).ne'
  change HasDerivAt y (y t*d*rateY (m p) p.A (x t) (y t)) t at hyd
  dsimp only
  unfold w E
  rw [← hx',← hy']
  refine ⟨hroot,d,hd,?_,?_⟩
  · convert! (hyd.mul (hP (abs_nonneg (m p-1)))).div h₂ h₂' using 1
    simp only [Pi.mul_apply,rateW]
    field_simp
  convert! ((hyd.pow 2).mul (hP (show 0 ≤ 2*m p by positivity))).div h₂ h₂' using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,rateE]
  field_simp

end
end FourCycles.SinhPair
