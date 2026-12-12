module

public import FourCycles.StableWideData

@[expose] public section

/-! # Ranges for the work comparison -/

namespace FourCycles.One.Stable.Wide
open Set
noncomputable section

variable {m x t i b d : ℝ}

private theorem parameter (hm : m ∈ Ioo (9/5) (15/7)) :
    ∃ D > 0, ∀ t i b d, 0 ≤ t → 0 ≤ i → 0 ≤ b → 0 ≤ d →
      (0 < b → 0 < upperR (m*D) D (max 2 m*D) t i b d) ∧
      (0 < d → 0 < lowerR (m*D) D (max 2 m*D) t i b d) := by
  have hl : ∃ (hi : Bool) (j : ℝ), 0 ≤ j ∧
      (if hi then 14+15*j else 10+9*j) = m*(if hi then 7*(1+j) else 5*(1+j)) ∧
      (if hi then m else 2) = max 2 m := by
    rcases le_or_gt 2 m with h | h
    · have hv : 0 < 15-7*m := by linarith [hm.2]
      refine ⟨true,(7*m-14)/(15-7*m),div_nonneg (by linarith) hv.le,?_,(max_eq_right h).symm⟩
      simp;field_simp;ring
    have hv : 0 < 5*m-9 := by linarith [hm.1]
    refine ⟨false,(10-5*m)/(5*m-9),div_nonneg (by linarith) hv.le,?_,(max_eq_left h.le).symm⟩
    simp;field_simp;ring
  obtain ⟨hi,j,hj,hM,hE⟩ := hl
  let D := if hi then 7*(1+j) else 5*(1+j)
  have hD : 0 < D := by unfold D;split <;> positivity
  refine ⟨D,hD,?_⟩
  intro t i b d ht hi' hb hd
  have he (x : Bool) := positive hi x hj ht hi' hb hd
  unfold entryR at he
  rw [hM,←hE,ite_mul] at *
  constructor
  · intro hb'
    have hv := sub_nonneg.mp (he true)
    exact pos_of_mul_pos_right ((sq_pos_of_pos hb').trans_le hv) (by positivity)
  intro hd'
  exact hd'.trans_le (sub_nonneg.mp (he false))

private theorem interpolate {n v x : ℝ} (hx : 0 < x) (hv : 0 < v) (h : x*v < n) :
    ∃ t > 0, n*t = x*(v*(1+t)) := by
  have := sub_pos.mpr h
  refine ⟨x*v/(n-x*v),by positivity,?_⟩
  field_simp;ring

namespace Data
variable (f : Data)

theorem left_bound (hm : f.m ∈ Ioo (9/5) (15/7)) (hx : x ∈ Ioo 0 (2/5))
    (hl : f.l = x/(1+x)) (ha : f.a ∈ Ioo 0 (x/(max 2 f.m-x))) (hp : f.a < f.p)
    (hc : f.c ∈ Ioo 0 (x/1000)) (hM : 0 < f.ML) :
    (f.JL+beta f.m*f.BL)*f.TL < top f.m+50*f.c := by
  have hmx : 1 < f.m := by linarith [hm.1]
  obtain ⟨D,hD,hcert⟩ := parameter hm
  have hx' := hx.1
  have hh : 0 < max 2 f.m-x := by linarith [le_max_left 2 f.m,hx.2]
  obtain ⟨t,ht,hx₁⟩ := interpolate hx' (by norm_num : (0:ℝ)<5) (by linarith [hx.2] : x*5<2)
  obtain ⟨i,hi,ha₁⟩ := interpolate ha.1 hh ((lt_div_iff₀ hh).mp ha.2)
  obtain ⟨d,hd,hc₁⟩ := interpolate hc.1 (by norm_num : (0:ℝ)<1000)
    ((lt_div_iff₀ (by norm_num)).mp hc.2)
  let b := f.p-f.a
  have hb : 0 < b := sub_pos.mpr hp
  have h := (hcert t i b d ht.le hi.le hb.le hd.le).1 hb
  let l := 2*t
  let v := 5*(1+t)
  let C := l+v
  let a := D*l*i
  let A := (max 2 f.m*D*v-D*l)*(1+i)
  let s := d*l
  let S := 1000*v*(1+d)
  change l = x*v at hx₁
  change 0 < lnR (f.m*D) D a A l C (a+b*A) s S at h
  have he : l = f.l*C := by unfold C;rw [hl,hx₁];field_simp;ring
  have he' : a = f.a*A := by unfold a A;rw [hx₁];linear_combination D*v*ha₁
  have h₃ : s = f.c*S := by unfold s S;rw [hx₁];linear_combination v*hc₁
  have h₄ : a+b*A = f.p*A := by unfold b;rw [he'];ring
  rw [h₄,he',he,h₃,f.homL] at h
  have hv : 0 < v := by unfold v;positivity
  have hA : 0 < A := by
    rw [show A = (max 2 f.m-x)*D*v*(1+i) by unfold A;rw [hx₁];ring]
    positivity
  have hC : 0 < C := by unfold C l;positivity
  have hS : 0 < S := by unfold S;positivity
  exact f.left_est hmx hM (pos_of_mul_pos_right h (by positivity))

theorem right_bound (hm : f.m ∈ Ioo (9/5) (15/7))
    (ha : f.a ∈ Ioo 0 (1/23)) (hl : f.l ∈ Ioo 0 (f.a/(max 2 f.m*(1+f.a)+f.a)))
    (hp : f.p ∈ Ioo 0 f.a) (hc : f.c ∈ Ioo 0 (1/23)) (hM : 0 < f.MR) :
    bot f.m+f.c < f.JR*f.TR := by
  have hmx : 1 < f.m := by linarith [hm.1]
  obtain ⟨D,hD,hcert⟩ := parameter hm
  have ha' := ha.1
  have he : 0 < max 2 f.m := by linarith [le_max_left 2 f.m]
  have hh : 0 < max 2 f.m*(1+f.a)+f.a := by positivity
  obtain ⟨t,ht,ha₁⟩ := interpolate ha.1 (by norm_num : (0:ℝ)<23)
    ((lt_div_iff₀ (by norm_num)).mp ha.2)
  obtain ⟨i,hi,hl₁⟩ := interpolate hl.1 hh ((lt_div_iff₀ hh).mp hl.2)
  obtain ⟨b,hb,hp₁⟩ := interpolate hp.1 one_pos (show f.p*1 < f.a by simpa using hp.2)
  obtain ⟨d,hd,hc₁⟩ := interpolate hc.1 (by norm_num : (0:ℝ)<23)
    ((lt_div_iff₀ (by norm_num)).mp hc.2)
  simp only [one_mul] at ha₁ hc₁ hp₁
  have h := (hcert t i b d ht.le hi.le hb.le hd.le).2 hd
  let a := t*(1+b)
  let A := 23*(1+t)*(1+b)
  let l := D*t*i
  let C := (max 2 f.m*D*(23+24*t)+D*t)*(1+i)
  let S := 23*(1+d)
  change 0 < rnR (f.m*D) D a A l C (t*b) d S at h
  have h₁ : a = f.a*A := by unfold a A;linear_combination (1+b)*ha₁
  have h₂ : t*b = f.p*A := by unfold A;linear_combination b*ha₁+23*(1+t)*hp₁
  have h₃ : l = f.l*C := by
    unfold l C
    linear_combination D*23*(1+t)*hl₁+D*(i-f.l*(1+i)*(max 2 f.m+1))*ha₁
  change d = f.c*S at hc₁
  rw [h₁,h₂,h₃,hc₁,f.homR] at h
  have hA : 0 < A := by unfold A;positivity
  have hC : 0 < C := by unfold C;positivity
  have hS : 0 < S := by unfold S;positivity
  exact f.right_est hmx hM (pos_of_mul_pos_right h (by positivity))

end Data
end
end FourCycles.One.Stable.Wide
