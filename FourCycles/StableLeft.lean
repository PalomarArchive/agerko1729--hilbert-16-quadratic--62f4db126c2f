module

public import FourCycles.StableExcess
public import FourCycles.StableMinorPacked
public import FourCycles.StableResidual

@[expose] public section

/-! # The left-wing comparison of the force and its first two derivatives -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
set_option maxHeartbeats 2000000

variable {p : Params} {t : ℝ} {b : Positive.Profile}
namespace Mix
variable (w : Mix p)
include w

theorem small_q (hm : 2 ≤ index p) : p.q ≤ 1/3 := by
  rw [index,le_div_iff₀ w.q,Params.k] at hm
  linarith only [hm]

theorem minor_params (h : Positive.Represents p b) (hd : b.d < 0)
    (s : Flights p) (hm : 2 ≤ index p) :
    ∃ c B P u : ℝ, 0 < c ∧ 0 < B ∧ 0 < P ∧ 0 < u ∧ p.A = index p*(1+c)^2 ∧
      -p.θ = u*Cert.Minor.den p.A (index p) ∧
      p.α = u*Cert.Minor.left p.A (index p) P c ∧
      p.β = u*Cert.Minor.right p.A (index p) B P c := by
  let m := index p
  let a := p.A
  let c := Real.sqrt (a/m)-1
  let P := excess b/c
  let B := Pi b-(1+1/level p)-P
  let u := b.u/((1+a)*(a-m))
  have hm' : 0 < m := w.idx
  have ha : 0 < a := w.A
  have hg : 0 < a-m := sub_pos.mpr w.station
  have he : 0 < excess b := by
    have hh := sub_pos.mpr (sub_neg.mp hd)
    have hv := b.S_pos
    have ht := b.A_pos
    unfold excess;positivity
  have hs : 1 < a/m := (one_lt_div hm').mpr w.station
  have hc : 0 < c := by
    unfold c;rw [sub_pos,←Real.sqrt_one];exact Real.sqrt_lt_sqrt zero_le_one hs
  have hP : 0 < P := div_pos he hc
  have hB : 0 < B := sub_pos.mpr ((div_lt_iff₀ hc).mpr (sink_excess h hd s (w.small_q hm)))
  have hu : 0 < u := div_pos b.u_pos (by positivity)
  have hα : (1+a)*p.α = b.u*P*c*a := by
    change (1+p.A)*p.α = _
    rw [h.shift_eq]
    have hpc : P*c = excess b := div_mul_cancel₀ _ hc.ne'
    rw [mul_assoc b.u P c,hpc]
    unfold excess Positive.Profile.d a
    rw [h.A]
    have := w.A
    field_simp;ring
  have hβ := scaleRatio_eq h
  rw [←h.A] at hβ
  change p.β-p.α/a = b.u*(Pi b-1) at hβ
  have hπ : Pi b-1 = B+P+m*(1+a)^2/(a-m) := by
    unfold B
    rw [level_eq w.toConditions.range w.q w.k]
    unfold m a
    rw [one_div_div];ring
  refine ⟨c,B,P,u,hc,hB,hP,hu,?_,?_,?_,?_⟩
  · change a = m*(1+c)^2
    rw [show 1+c = Real.sqrt (a/m) by unfold c;ring,Real.sq_sqrt (by positivity)]
    field_simp
  · rw [←h.u_eq]
    exact (div_mul_cancel₀ _ (by positivity : (1+a)*(a-m) ≠ 0)).symm
  · change p.α = u*Cert.Minor.left a m P c
    unfold u Cert.Minor.left
    field_simp
    linarith only [hα]
  change p.β = u*Cert.Minor.right a m B P c
  have hα' : p.α = b.u*P*c*a/(1+a) := (eq_div_iff (by positivity)).mpr (by linarith only [hα])
  rw [hα',hπ] at hβ
  unfold u Cert.Minor.right
  field_simp at hβ ⊢
  linarith only [hβ]

theorem minor_value (ht : 0 < t) (he : t ≠ p.A) {D L R u : ℝ}
    (hD : -p.θ = u*D) (hL : p.α = u*L) (hR : p.β = u*R) :
    3*D1 p t^2-H p t*D2 p t =
      scale p t^2*u^2*Cert.Minor.value (index p) p.A D L R t 1/((t-p.A)*(1+t))^4 := by
  let m := index p
  let a := p.A
  let K := V p t+p.θ*m
  let T := I p t-Stable.rate a t*K
  have hd : S p t*D2 p t = (m+1)*t*scale p t^2*T := by
    rw [w.scale_height ht he]
    rw [show (index p+1)*t*scale p t*heightD p t*D2 p t =
        (index p+1)*t*scale p t*(D2 p t*heightD p t) by ring,w.D2val ht he]
    unfold T K a m;ring
  have hh : 3*D1 p t^2-H p t*D2 p t =
      scale p t^2*(3*K^2-(m+1)*t*(-p.θ+U p t)*T) := by
    rw [w.Dval ht he,w.Hval ht he,mul_right_comm (S p t),hd]
    unfold K m;ring
  rw [hh]
  have hx : t-a ≠ 0 := sub_ne_zero.mpr he
  have hθ : p.θ = -u*D := by linarith only [hD]
  have hv : 3*K^2-(m+1)*t*(-p.θ+U p t)*T =
      u^2*Cert.Minor.value m a D L R t 1/((t-a)*(1+t))^4 := by
    unfold T K a m U I V Stable.rate va vb da db
    rw [hθ,hL,hR]
    unfold Cert.Minor.value
    field_simp;ring
  rw [hv]
  unfold m a;ring

theorem left_minor (h : Positive.Represents p b) (hd : b.d < 0)
    (s : Flights p) (hm : 2 ≤ index p) (ht : t ∈ Ioo 0 2) :
    H p t*D2 p t < 3*D1 p t^2 := by
  obtain ⟨c,B,P,u,hc,hB,hP,hu,ha,hD,hL,hR⟩ := w.minor_params h hd s hm
  have hpos := Cert.Minor.positive hm hc hB.le hP.le ha ht
  have hh := (ht.2.trans_le hm).trans w.station
  have hx := ht.1
  have hk := w.q
  have hz := sub_ne_zero.mpr hh.ne
  have hv : 0 < scale p t^2 := by unfold scale; positivity
  rw [←sub_pos,w.minor_value hx hh.ne hD hL hR]
  positivity

end Mix

end
end FourCycles.One.Stable
