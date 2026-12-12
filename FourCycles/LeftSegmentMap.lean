module

public import FourCycles.LeftSegment

@[expose] public section

/-! # The parameter change for the strip rows (§7.2) -/

namespace FourCycles.Source
noncomputable section
namespace Segment

private def endpoint (b : Segment) (upper : Bool) (M N a u U V : ℝ) : Point ℝ :=
  let r := U+V
  let d := N*a-M*u
  let j := M*(a+u)^2
  let h := 100*u^2*d*(u*U+a*r)
  let e := if b.first then r*d*u else h+a*u*j*V
  let f := if b.first then U*(d*u+j) else 100*u*(a+u)*U*j+h-a^2*j*V
  let w := if b.band.last then 2*(2*N-M) else if b.first then N^2 else 2*N^2
  let t := if b.band.last then N else (N+2*M)^2
  ⟨M,N,a,u,r,U,if upper then t*e+w*f else e,if upper then t*f else f⟩

private theorem start_eq (b : Segment) {m A r M N a u U V : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hN : 0 < N) (hu : 0 < u) (hU : 0 < U)
    (hM : M=m*N) (ha : a=A*u) (hV : V=(r-1)*U) :
    ∃ k : ℝ, 0 < k ∧ (endpoint b false M N a u U V).e=k*b.startNum m A r ∧
      (endpoint b false M N a u U V).f=k*b.startDen m A r := by
  rw [hM,ha,hV]
  unfold endpoint startNum startDen
  dsimp only
  by_cases hf : b.first = true
  · simp only [hf,if_true,Bool.false_eq_true,if_false]
    refine ⟨U*N*m*u^2*(1+A)^2,by positivity,?_,?_⟩ <;> unfold level <;> field_simp <;> ring
  simp only [hf,if_false,Bool.false_eq_true]
  refine ⟨100*U*N*m*u^4*(1+A)^2,by positivity,?_,?_⟩ <;> unfold level <;> field_simp <;> ring

private theorem endpoint_good {b : Segment} {m A r M N a u U V : ℝ}
    (hm : 0 < m) (hA : 0 < A) (hN : 0 < N) (hu : 0 < u) (hU : 0 < U)
    (hM : M=m*N) (ha : a=A*u) (hV : V=(r-1)*U) (hD : 0 < b.startDen m A r)
    (h : ∀ i, (endpoint b i M N a u U V).ok) :
    good m A r (b.start m A r) ∧ good m A r (b.start m A r+b.width m) := by
  let p := endpoint b false M N a u U V
  let q := endpoint b true M N a u U V
  let w := if b.band.last then 2*(2*N-M) else if b.first then N^2 else 2*N^2
  let t := if b.band.last then N else (N+2*M)^2
  have hM' : 0 < M := by rw [hM]; positivity
  have ht : 0 < t := by unfold t; split_ifs <;> positivity
  have hw : w/t = b.width m := by
    unfold w t width
    rw [hM]
    split_ifs <;> field_simp
  obtain ⟨k,hk,he,hf⟩ := start_eq b hm hA hN hu hU hM ha hV
  have hp : 0 < p.f := by rw [show p.f=k*b.startDen m A r from hf]; positivity
  have hq : 0 < q.f := mul_pos ht hp
  have h₁ : p.e/p.f = b.start m A r := by
    unfold p start
    rw [he,hf,mul_div_mul_left _ _ hk.ne']
  have h₂ : q.e/q.f=b.start m A r+b.width m := by
    rw [← h₁,← hw]
    change (t*p.e+w*p.f)/(t*p.f)=p.e/p.f+w/t
    field_simp
  have hv (i : Bool) (hf' : 0 < (endpoint b i M N a u U V).f) :
      good m A r ((endpoint b i M N a u U V).e/(endpoint b i M N a u U V).f) := by
    have he := Point.good (h i) hN hu hU hf'
    change good (M/N) (a/u) ((U+V)/U) _ at he
    rwa [show M/N=m from (div_eq_iff hN.ne').mpr hM,
      show a/u=A from (div_eq_iff hu.ne').mpr ha,
      show (U+V)/U=r from (div_eq_iff hU.ne').mpr (by linarith only [hV])] at he
  exact ⟨h₁ ▸ hv false hp,h₂ ▸ hv true hq⟩

theorem apply {b : Segment} {w : ℕ} (hc : b.certificate w)
    {m A r η : ℝ} (hb : b.band.contains m) (hm : 0 < m) (ha : 0 < A)
    (hA : b.J m ≤ A) (hA' : A < Amax m) (hr : 1 ≤ r) (hr' : r < 1+b.emax m)
    (hD : 0 < b.startDen m A r) (he : b.start m A r ≤ η) (he' : η ≤ b.start m A r + b.width m) :
    good m A r η := by
  obtain ⟨s,hs,hs',hn,hm'⟩ := Band.param hb
  let M := b.band.M s
  let N := b.band.N s
  have hN : 0 < N := hn
  have hM : M=m*N := (div_eq_iff hn.ne').mp hm'
  have hM' : 0 < M := by rw [hM]; positivity
  let x := (A-b.J m)/(Amax m-A)
  let y := (r-1)/(1+b.emax m-r)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hA'.le)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'.le)
  have hx' : b.J m+Amax m*x = A*(1+x) := by
    linarith only [show x*(Amax m-A)=A-b.J m from div_mul_cancel₀ _ (sub_pos.mpr hA').ne']
  have hy' : b.emax m*y = (r-1)*(1+y) := by
    linarith only [show y*(1+b.emax m-r)=r-1 from div_mul_cancel₀ _ (sub_pos.mpr hr').ne']
  let a := if b.first then M*(3*N+M)+2*N*(N+2*M)*x else (7*M-4*N)*(3*N+M)+10*N*(N+2*M)*x
  let u := if b.first then N*(3*N+M)*(1+x) else 5*N*(3*N+M)*(1+x)
  let U := if b.sharp then N*(1+y) else 1+y
  let V := if b.sharp then 4*(2*N-M)*y else y
  have hu : 0 < u := by unfold u; split_ifs <;> positivity
  have hU : 0 < U := by unfold U; split_ifs <;> positivity
  have ha' : a=A*u := by
    unfold a u
    rw [hM]
    unfold J Amax at hx'
    split_ifs at hx' ⊢ <;> field_simp at hx' <;>
      linarith only [show N^2*_ = N^2*_ from congrArg (N^2*·) hx']
  have hV : V=(r-1)*U := by
    unfold V U
    rw [hM]
    unfold emax at hy'
    split_ifs at hy' ⊢
    · linear_combination N*hy'
    linarith only [hy']
  have h (i : Bool) : (endpoint b i M N a u U V).ok := point_ok hc hs hs' hx hy i
  obtain ⟨h₁,h₂⟩ := endpoint_good hm ha hN hu hU hM ha' hV hD h
  exact good.eta h₁ h₂ hm (by linarith) he he'

end Segment

end
end FourCycles.Source
