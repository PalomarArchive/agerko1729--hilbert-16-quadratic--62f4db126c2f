module

public import FourCycles.StableNodeMean

@[expose] public section

/-!
# A wall on the projection of a middle-chart cycle

Use the linear direction (1,−b) of the negative saddle. At a
horizontal tangency its positive rotation bounds the ordinate below.
-/

open Set
noncomputable section
namespace FourCycles.One.Stable.Node
variable {p : Params}

structure Wall (p : Params) where
  domain : Domain p
  b : ℝ
  low : 0 < b
  high : b < p.q-1
  root : p.C*b^2 = b+1-p.q

theorem Domain.wall (w : Domain p) : Nonempty (Wall p) := by
  let f := fun x => x+1-p.q-p.C*x^2
  have h : Continuous f := by unfold f;fun_prop
  have hq := sub_pos.mpr w.high
  have h₁ : f 0 < 0 := by unfold f;linarith [w.high]
  have h₂ : 0 < f (p.q-1) := by
    unfold f
    linarith only [mul_neg_of_neg_of_pos w.C (sq_pos_of_pos hq)]
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc hq.le h.continuousOn ⟨h₁.le,h₂.le⟩
  exact ⟨⟨w,b,hb.1.lt_of_ne (fun e => h₁.ne (e.symm ▸ he)),
    hb.2.lt_of_ne (fun e => h₂.ne' (e ▸ he)),by unfold f at he;linarith only [he]⟩⟩

namespace Wall
variable (w : Wall p)
def N := 2*p.q-1-w.b
def κ := w.b*(1-w.b*p.ξ)/w.N
def D := w.b^2*(-p.θ)/w.N
def B := (w.b*(1-p.A)-w.b^2*p.e)/w.N

theorem Npos : 0 < w.N := by unfold N;linarith [w.high,w.domain.q]
theorem Dpos : 0 < w.D := div_pos (mul_pos (sq_pos_of_pos w.low) (neg_pos.mpr w.domain.theta)) w.Npos

theorem kappapos : 0 < w.κ := by
  have h := w.domain.high
  have hq := w.domain.q
  have hk := w.domain.k
  have h₂ : 0 < p.ξ := by
    unfold Params.ξ
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
      (mul_neg_of_neg_of_pos hk (by positivity))
  have hv : (p.q-1)*p.ξ < 1 := by
    have hkn := hk.ne
    have he : (p.q-1)*p.ξ = (2*p.q-1)*(1+p.q)/(1+2*p.q)^2 := by
      unfold Params.ξ
      field_simp
      unfold Params.k
      ring
    rw [he,div_lt_one (by positivity)]
    nlinarith
  exact div_pos (mul_pos w.low (sub_pos.mpr ((mul_lt_mul_of_pos_right w.high h₂).trans hv))) w.Npos

theorem weights : w.κ+(1+a p)*w.D = a p := by
  have hq := w.domain.q
  have hk := w.domain.k.ne
  have hn := w.Npos
  have hc : p.C = (w.b+1-p.q)/w.b^2 := (eq_div_iff (sq_pos_of_pos w.low).ne').mpr w.root
  have hb := w.low
  unfold κ D a Params.ξ Params.θ
  rw [hc]
  field_simp
  unfold Params.k N
  ring

theorem gap : a p*w.κ < w.b*p.t := by
  have hq := w.domain.q
  have hk := w.domain.k.ne
  have hn := w.Npos
  have hh : w.b*p.t-a p*w.κ = w.b*(w.N+2)/(p.q*w.N*(1+2*p.q)^2) := by
    unfold κ a Params.ξ Params.t
    field_simp
    unfold Params.k N
    ring
  have := w.low
  apply sub_pos.mp
  rw [hh]
  positivity

private theorem coeff (v : Domain p) :
    p.α+p.β = (1-p.A)*(p.ξ+p.θ)-p.e := by
  have hq := v.q
  have hk := v.k.ne
  have ha := v.A
  unfold Params.α Params.β Params.R Params.xNull Params.ξ Params.θ
  field_simp
  unfold Params.k
  ring

theorem bound (h : -p.α < p.A*extra p) :
    w.B < w.κ+p.A*(w.D*(a p-η p)-a p) := by
  have ht := w.domain.source
  have hz := pos_of_mul_pos_right ((neg_pos.mpr ht).trans h) w.domain.A.le
  have hg : p.α+p.β < (1+p.A*η p)*p.θ := by unfold extra at hz;linarith
  have he : w.B = (w.κ+w.D)*(1-p.A)+w.b^2/w.N*(p.α+p.β) := by
    rw [coeff w.domain]
    unfold B κ D
    ring
  have hi : w.D = -(w.b^2/w.N)*p.θ := by unfold D;ring
  linarith only [he,mul_lt_mul_of_pos_left hg (div_pos (sq_pos_of_pos w.low) w.Npos),
    congrArg ((1+p.A*η p)*·) hi,congrArg (p.A*·) w.weights]

theorem fit : w.D*(a p-η p) < a p-ξ p := by
  let u := a p
  have hv := w.domain
  have hu : 0 < u := hv.apos
  have ha := hv.A
  have hl : 0 < 1-u := sub_pos.mpr hv.alt
  have hi : 0 < 2+(3-u)*p.A := hv.xi_den
  have hd : 0 < u*(1+u)*p.A^2+(1-2*u+5*u^2)*p.A+u*(3*u-1) := by
    have hh : 0 < 1-2*u+5*u^2 := by nlinarith only [sq_nonneg (3*u-1)]
    by_cases he : 1 ≤ 3*u
    · positivity
    have hA : 1 < p.A := by
      have h := hv.bound
      change 1 < u*p.A+2*u at h
      apply lt_of_mul_lt_mul_left _ hu.le
      linarith only [h,he]
    have hk := mul_lt_mul_of_pos_left hA hh
    linarith only [hk,he,mul_pos (mul_pos hu (by positivity : 0 < 1+u)) (sq_pos_of_pos ha),sq_nonneg u]
  have h₁ : (u-η p)*(p.A+u) = (1-u)^2 := by
    unfold u;linarith only [hv.eta_eq]
  have h₂ : (u-ξ p)*(2+(3-u)*p.A) = (1-u)*(1+u*p.A) := by
    have hg : ξ p*(2+(3-u)*p.A) = u*(2*p.A+3)-1 := div_mul_cancel₀ _ hi.ne'
    linarith only [hg]
  have hm : u*(u-η p) < (1+u)*(u-ξ p) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos (add_pos ha hu) hi).le
    linarith only [mul_pos hl hd,congrArg (u*(2+(3-u)*p.A)*·) h₁,
      congrArg ((1+u)*(p.A+u)*·) h₂]
  change w.D*(u-η p)<u-ξ p
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+u by positivity)
  have hh : (1+u)*w.D < u := by unfold u;linarith only [w.weights,w.kappapos]
  linarith only [hm,mul_lt_mul_of_pos_right hh (show 0 < u-η p from sub_pos.mpr hv.eta.2)]

def frame : Frame := ⟨(1,-w.b),(0,1),by simp [wedge]⟩

theorem frame_T : p.field.T w.frame.v = 0 := by
  rw [Params.field_T]
  simp only [frame]
  linear_combination w.b*w.root

theorem rotation (z : Plane) :
    p.field.rotation z w.frame.v = w.N*(z.2+w.b*z.1+w.B) := by
  have he : w.N*w.B = w.b*(1-p.A)-w.b^2*p.e := mul_div_cancel₀ _ w.Npos.ne'
  rw [mul_add,he]
  unfold N
  simp only [frame,Field.rotation,Poly.tangent,Poly.dx,Poly.dy,Params.field]
  linear_combination -2*z.2*w.root

theorem tangency {L : Loop p.field} {m z : Plane} (hm : p.field.eval m = 0) (hy : 0 < m.2)
    (hs : Surrounds (range L.z) m) (hz : z ∈ range L.z) (h : (p.field.eval z).2 = 0) :
    w.b*p.t*p.A < z.2*(z.2+w.B) := by
  have hp : p.field.PeriodicOrbit (range L.z) := ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩
  have hl : 0 < z.2 := Confinement.upper_orbit hp hs hm hy hz
  have he := rotation_aligned hp hs hm w.frame w.frame_T hz
  rw [w.rotation] at he
  have hpos : 0 < p.field.Y.dx m := by simpa [Params.field,Poly.dx] using hy
  have hr := pos_of_mul_pos_right (pos_of_mul_pos_right he hpos.le) w.Npos.le
  rw [Params.field_eval] at h
  change z.1*z.2+p.A*p.t = 0 at h
  linarith only [congrArg (w.b*·) h,mul_pos hl hr]

theorem cutoff {x : ℝ} (hx : 0 < x) (h : w.b*p.t*p.A < x*(x+w.B))
    (he : -p.α < p.A*extra p) : p.A*η p < x ∧ p.A*ξ p < x := by
  have hv := w.domain
  have key (y : ℝ) (hy : y < a p) (hfit : w.D*(a p-η p) ≤ a p-y) : p.A*y < x := by
    by_contra! hle
    have hsmall : x+w.B < w.κ := by
      linarith only [w.bound he,hle,mul_le_mul_of_nonneg_left hfit hv.A.le]
    have htop := hle.trans_lt (mul_lt_mul_of_pos_left hy hv.A)
    linarith only [mul_lt_mul_of_pos_left hsmall hx,mul_lt_mul_of_pos_right htop w.kappapos,
      mul_lt_mul_of_pos_right w.gap hv.A,h]
  have h₁ : w.D < 1 := by
    linarith only [w.weights,w.kappapos,mul_pos hv.apos w.Dpos,hv.alt]
  exact ⟨key _ hv.eta.2 (by linarith only [mul_lt_mul_of_pos_right h₁ (sub_pos.mpr hv.eta.2)]),
    key _ hv.xi.2 w.fit.le⟩

end Wall
end FourCycles.One.Stable.Node
end
