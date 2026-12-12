module

public import FourCycles.RightChecks

@[expose] public section

/-! # Change of variables for the right curvature checks (§7.2) -/

namespace FourCycles.Source.Right
noncomputable section

def jetScale (N u w d V : ℝ) (j : Jet) : Jet :=
  ⟨u*w*d*V^3*j.Z,u*w*d*V^2*j.Z₁,N*u^2*V^3*j.J,N*u^2*V^2*j.J₁⟩

def clusterScale (N u w d V : ℝ) (k : Cluster) : Cluster :=
  ⟨u*w*d*V^4*k.Y,N*u*V^3*k.H,N*u^2*w*d*V^5*k.P,N^2*u^3*V^5*k.Q⟩

theorem jet_scale (m A B C x N u w d V : ℝ) :
    jet (m*N) N (A*u) u (B*w) w (C*d) d (x*V) V =
      jetScale N u w d V (jet m 1 A 1 B 1 C 1 x 1) := by
  unfold jet jetScale; dsimp only; congr 1 <;> ring

theorem cluster_scale (m A B C x N u w d V : ℝ) (j : Jet) :
    cluster (m*N) N (A*u) u (B*w) w (C*d) d (x*V) V (jetScale N u w d V j) =
      clusterScale N u w d V (cluster m 1 A 1 B 1 C 1 x 1 j) := by
  unfold cluster jetScale clusterScale; dsimp only; congr 1 <;> ring

theorem sign_scale (mixed : Bool) (m A B C x N u w d V : ℝ) :
    sign mixed (m*N) N (A*u) u (B*w) w (C*d) d (x*V) V =
      N*u^3*w^2*d^2*V^9*(if mixed then N*u^2*V^3 else 1)*sign mixed m 1 A 1 B 1 C 1 x 1 := by
  unfold sign; dsimp only
  rw [jet_scale,cluster_scale]
  simp only [jetScale,clusterScale]
  split_ifs <;> ring

def threshold (m : ℝ) := 2*(1+2*m)/(3+m)

structure Range (m A B C : ℝ) : Prop where
  lower : 0 < m
  upper : m < 2
  pos : 0 < A
  radius : A < threshold m
  slope : A < B
  low : m < B
  high : B < 1+2*m
  mid : 1+2*m < C
  roots : C*(B-m)=m*B+1+2*m

namespace Range
variable {m A B C : ℝ} (p : Range m A B C)
include p

theorem B_pos : 0 < B := p.lower.trans p.low
theorem C_pos : 0 < C := p.B_pos.trans (p.high.trans p.mid)
theorem gap : B < C := p.high.trans p.mid

theorem threshold_pos : 0 < threshold m := p.pos.trans p.radius

theorem coordinates {x : ℝ} (hx : B < x) (hx' : 2*C/(3+C) < x) :
    ∃ (i : Bool) (s h v : ℝ), 0 ≤ s ∧ 0 < h ∧ 0 ≤ v ∧
      B*(1+s)=(if i then m+threshold m*s else threshold m+(1+2*m)*s) ∧
      A*(1+h)=(if i then B else threshold m) ∧
      x=(if i then 2*C/(3+C) else B)+v := by
  have ha := p.pos
  rcases lt_or_ge B (threshold m) with h | h
  · have hu := sub_pos.mpr h
    have hv := sub_pos.mpr p.low
    refine ⟨true,(B-m)/(threshold m-B),B/A-1,x-2*C/(3+C),by positivity,
      sub_pos.mpr ((one_lt_div ha).mpr p.slope),sub_nonneg.mpr hx'.le,?_,?_,?_⟩
    all_goals simp only [if_true]
    · field_simp; ring
    · field_simp; ring
    ring
  have hu := sub_nonneg.mpr h
  have hv := sub_pos.mpr p.high
  refine ⟨false,(B-threshold m)/(1+2*m-B),threshold m/A-1,x-B,by positivity,
    sub_pos.mpr ((one_lt_div ha).mpr p.radius),sub_nonneg.mpr hx.le,?_,?_,?_⟩
  all_goals simp only [Bool.false_eq_true,if_false]
  · field_simp; ring
  · field_simp; ring
  ring

theorem sign_pos (mixed : Bool) {x : ℝ} (hx : B < x) (hx' : 2*C/(3+C) < x) :
    0 < sign mixed m 1 A 1 B 1 C 1 x 1 := by
  have hm := p.lower
  have ha := p.pos
  have hb := p.B_pos
  have hc := p.C_pos
  have ht := sub_pos.mpr p.upper
  obtain ⟨small,s,h,v,hs,hh,hv,hBs,hAh,hxv⟩ := p.coordinates hx hx'
  let t := m/(2-m)
  have ht' : 0 < t := div_pos hm ht
  let M := 2*t
  let N := 1+t
  let w := N*(3*N+M)*(1+s)
  let b := if small then M*(3*N+M)+2*N*(N+2*M)*s else 2*N*(N+2*M)+(N+2*M)*(3*N+M)*s
  let u := w*(1+h)
  let a := if small then b else 2*N*(1+s)*(N+2*M)
  let c := M*b+(N+2*M)*w
  let d := N*b-M*w
  let V := if small then 3*d+c else w
  let X := if small then 2*c+v*V else b+v*w
  have he := mapped_pos small mixed ht'.le hs hh hv
  change 0 < sign mixed M N a u b w c d X V at he
  have hN : 0 < N := by unfold N; positivity
  have hM : M=m*N := by unfold M N t; field_simp; ring
  have hM' : 0 < M := by rw [hM]; positivity
  have hw : 0 < w := by unfold w; positivity
  have hu : 0 < u := by unfold u; positivity
  have hB : b=B*w := by
    unfold b w
    rw [hM]
    unfold threshold at hBs
    split_ifs at hBs ⊢ <;> field_simp at hBs <;> linear_combination -N^2*hBs
  have hd : d=N*w*(B-m) := by unfold d; rw [hM,hB]; ring
  have hd' : 0 < d := by rw [hd]; exact mul_pos (mul_pos hN hw) (sub_pos.mpr p.low)
  have hC : c=C*d := by
    unfold c
    rw [hM,hB,hd]
    linear_combination -N*w*p.roots
  have hc' : 0 < c := by rw [hC]; positivity
  have hA : a=A*u := by
    unfold a u
    split_ifs at hAh ⊢
    · rw [hB]; linear_combination -w*hAh
    unfold w
    rw [hM]
    unfold threshold at hAh
    field_simp at hAh
    linear_combination -N^2*(1+s)*hAh
  have hV : 0 < V := by unfold V; split_ifs <;> positivity
  have hX : X=x*V := by
    unfold X V
    split_ifs at hxv ⊢
    · rw [hC]
      field_simp at hxv
      linear_combination -d*hxv
    rw [hB,hxv]; ring
  rw [hM,hA,hB,hC,hX,sign_scale] at he
  exact pos_of_mul_pos_right he (by split_ifs <;> positivity)

end Range

end
end FourCycles.Source.Right
