module

public import FourCycles.StableEntry
public import FourCycles.SignedTurning

@[expose] public section

/-!
# Equal-height comparison in the node chart (§9)

For the ratios that occur at large tilt, the divided difference can
be bounded directly by subtracting a constant times the height.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable.Node
open Saddle
variable {p : Params} {x y j : ℝ}

def a (p : Params) := (p.q-1)/p.q
def η (p : Params) := (a p*p.A+2*a p-1)/(p.A+a p)
def ξ (p : Params) := (a p*(2*p.A+3)-1)/(2+(3-a p)*p.A)
def extra (p : Params) := (1+p.A*η p)*p.θ-p.β

structure Domain (p : Params) : Prop where
  H : p.saddleRange
  high : 1 < p.q
  ratio : 1-(p.q-1) < (p.q-1)*p.A
  source : p.α < 0
  C : p.C < 0

namespace Domain
variable (w : Domain p)
include w
theorem q : 0 < p.q := zero_lt_one.trans w.high
theorem k : p.k < 0 := sub_neg.mpr w.high
theorem A : 0 < p.A := w.H.1
theorem theta : p.θ < 0 := by
  rw [theta_eq]
  have := w.q
  have h : 0 < p.γ := by unfold Params.γ Params.t;positivity
  exact add_neg w.C (div_neg_of_pos_of_neg h w.k)
theorem apos : 0 < a p := div_pos (sub_pos.mpr w.high) w.q
theorem alt : a p < 1 := (div_lt_one w.q).mpr (sub_lt_self _ zero_lt_one)
theorem aq : p.q*a p = -p.k := by rw [a,mul_div_cancel₀ _ w.q.ne'];unfold Params.k;ring
theorem aeq : p.q*(1-a p) = 1 := by have h := w.aq;unfold Params.k at h;linarith only [h]

theorem bound : 1 < a p*p.A+2*a p := by
  unfold a
  have := w.q
  field_simp
  linarith only [w.ratio]

theorem eta : η p ∈ Ioo 0 (a p) := by
  have hi := add_pos w.A w.apos
  exact ⟨div_pos (sub_pos.mpr w.bound) hi,(div_lt_iff₀ hi).mpr
    (by linarith only [sq_pos_of_pos (sub_pos.mpr w.alt)])⟩

theorem eta_eq : η p*(p.A+a p) = a p*p.A+2*a p-1 :=
  div_mul_cancel₀ _ (add_pos w.A w.apos).ne'

theorem xi_den : 0 < 2+(3-a p)*p.A := by
  have h := mul_pos (show 0 < 3-a p by linarith [w.alt]) w.A
  linarith

theorem xi : ξ p ∈ Ioo 0 (a p) := by
  have hi := w.xi_den
  have hp := w.apos
  have hA := w.A
  refine ⟨div_pos (by linarith only [w.bound,hp,mul_pos hp hA]) hi,(div_lt_iff₀ hi).mpr ?_⟩
  linarith only [mul_pos (sub_pos.mpr w.alt) (show 0 < 1+a p*p.A by positivity)]

end Domain

def zeta (x : ℝ) := x^2/(1+x)^3
def grow (j x : ℝ) := zeta x*(x+j)
theorem g_mono (hj : j ∈ Ioo 0 1) : StrictMonoOn (grow j) (Ioi 0) := by
  have hd (x) (hx : 0 < x) : HasDerivAt (grow j) (x*(2*j+(3-j)*x)/(1+x)^4) x := by
    have hi := hasDerivAt_id' x
    refine ((((hi.pow 2).div ((hi.const_add 1).pow 3) (show (1+x)^3 ≠ 0 by positivity)).mul
      (hi.add_const j))).congr_deriv ?_
    dsimp
    field_simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  change 0 < x at hx
  rw [(hd x hx).deriv]
  have h := hj.1
  have h' : 0 < 3-j := by linarith [hj.2]
  positivity

def base (p : Params) (x : ℝ) := S p x-(1+p.A*η p)*J p x

theorem base_deriv (w : Domain p) (hx : 0 < x) :
    HasDerivAt (base p) (p.k*grow (η p) x*heightD p x) x := by
  refine ((S_deriv p hx).sub ((J_deriv p hx).const_mul _)).congr_deriv ?_
  unfold Sd Jd heightD grow zeta
  have he := w.eta_eq
  have hk : p.k = -p.q*a p := by linarith only [w.aq]
  rw [hk]
  field_simp
  linear_combination p.q*S p x*x*he

theorem base_order (w : Domain p) (hx : 0 < x) (hl : x < p.A) (hr : p.A < y)
    (he : height p x = height p y) : base p y < base p x := by
  let f := fun x => base p x - (p.k*grow (η p) p.A)*height p x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (p.k*(grow (η p) x - grow (η p) p.A)*heightD p x) x := by
    refine ((base_deriv w hx).sub ((height_derivative p w.H hx).const_mul _)).congr_deriv ?_
    ring
  have mono := g_mono ⟨w.eta.1,w.eta.2.trans w.alt⟩
  have neg (x) (hx : 0 < x) (hn : x ≠ p.A) : deriv f x < 0 := by
    rw [(hd x hx).deriv]
    rcases lt_or_gt_of_ne hn with h|h
    · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg w.k (sub_neg.mpr (mono hx w.A h))) (heightD_left p hx h)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos w.k (sub_pos.mpr (mono w.A hx h))) (heightD_right p hx h)
  have dec (i j : ℝ) (hi : 0 < i) (hij : i < j) (hn : p.A ∉ Ioo i j) : f j < f i := by
    have ho : StrictAntiOn f (Icc i j) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun t ht => (hd t (hi.trans_le ht.1)).continuousAt.continuousWithinAt)
      rw [interior_Icc]
      exact fun t ht => neg t (hi.trans ht.1) (fun e => hn (e ▸ ht))
    exact ho (left_mem_Icc.mpr hij.le) (right_mem_Icc.mpr hij.le) hij
  have hv := (dec p.A y w.A hr (by simp)).trans (dec x p.A hx hl (by simp))
  simpa [f,he] using hv

theorem Domain.occupation (w : Domain p) (hs : matched p) : -p.α < p.A*extra p := by
  obtain ⟨l,n,hl,hi,ho,he,hw⟩ := hs.1
  have hn := w.A.trans ho
  have H := w.H
  have hq := w.q
  have hr := base_order w hl hi ho he
  rw [height_eq p (by linarith)] at he
  have hF : F p l = F p n := by linarith only [he]
  have h₁ := force_regular p H.1 H.2.1 H.2.2.1 (by linarith) H.2.2.2 hl hi.ne
  have h₂ := force_regular p H.1 H.2.1 H.2.2.1 (by linarith) H.2.2.2 hn ho.ne'
  rw [h₁,h₂,hF] at hw
  have hs : S p n < S p l := Real.rpow_lt_rpow_of_neg hl (hi.trans ho) w.k
  have hj : J p n < J p l :=
    (div_lt_div_of_pos_right hs (show 0 < 1+n by linarith)).trans
      (div_lt_div_of_pos_left (S_pos p hl) (show 0 < 1+l by linarith) (by linarith))
  have hneg : J p l < -p.A*pole p l := by
    unfold J pole
    rw [show -p.A*(S p l/(l-p.A)) = p.A*S p l/(p.A-l) by rw [←neg_sub p.A l,div_neg];ring]
    apply (div_lt_div_iff₀ (by linarith) (sub_pos.mpr hi)).mpr
    have := w.A
    linarith only [mul_pos (mul_pos hl (S_pos p hl)) (show 0 < 1+p.A by linarith)]
  have hpos : 0 < p.A*pole p n+J p n := by
    have := w.A
    have := S_pos p hn
    unfold pole J
    positivity
  have heq : -p.α*(pole p n-pole p l) < extra p*(J p l-J p n) := by
    unfold base at hr
    unfold extra
    linarith only [hw,mul_lt_mul_of_pos_left hr (neg_pos.mpr w.theta)]
  have hd := mul_lt_mul_of_pos_left (show J p l-J p n < p.A*(pole p n-pole p l) by linarith only [hneg,hpos])
    (neg_pos.mpr w.source)
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hj.le)
  linarith only [hd,mul_lt_mul_of_pos_left heq w.A]

end FourCycles.One.Stable.Node
end
