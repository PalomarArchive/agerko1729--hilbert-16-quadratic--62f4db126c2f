module

public import FourCycles.StableTailPacked

@[expose] public section

/-! # Tail rates below and above index two (§9) -/

namespace FourCycles.One.Stable.Cert.Tail
open FourCycles.Packing Poly Set
noncomputable section
set_option maxHeartbeats 2500000

private def m₀ (hi : Bool) (s : ℝ) := if hi then 14+15*s else 9+10*s
private def d₀ (hi : Bool) (s : ℝ) := if hi then 7*(1+s) else 5*(1+s)
private def j₀ (hi : Bool) (s : ℝ) := if hi then m₀ hi s else 2*d₀ hi s

private def vals (w : Wing) (M D J u v : ℝ) : Data ℝ :=
  let A := J+D*u
  let T := match w with
    | .near => 2+10*v
    | .outer => A+D*v
    | _ => 2*v
  let Z := if w = .outer then D else 5*(1+v)
  let W := match w with
    | .near => J
    | .uniform => 50*J+7*D
    | .shape => 4*J*A+D^2*u
    | .outer => 4*T+15*Z*u
  let G := match w with
    | .near => 2*D
    | .uniform => 100*D
    | .shape => 8*A*D
    | .outer => 4*T
  ⟨M,D,A,D,T,Z,(M+2*D)*W,D*G,0,1⟩

private theorem evaluate (hi : Bool) (w : Wing) (s u v : ℝ) :
    (profile hi w).real ![s,u,v] = vals w (m₀ hi s) (d₀ hi s) (j₀ hi s) u v := by
  cases hi <;> cases w <;> simp [Data.real,profile.eq_def,vals.eq_def,m₀,d₀,j₀]

variable {s u v m a t c : ℝ}

private theorem cert (hi : Bool) (w : Wing) (hs : 0 ≤ s) (hu : 0 < u)
    (hv : 0 ≤ v) (hv' : w ≠ .near → 0 < v)
    (h : Spec (vals w (m₀ hi s) (d₀ hi s) (j₀ hi s) u v) m a t c 0) :
    Columns m a t c 0 := by
  rw [←evaluate] at h
  let x := ![s,u,v]
  have hx : ∀ i, 0 ≤ x i := by intro i; fin_cases i <;> simp [x,hs,hu.le,hv]
  have hw : 0 < eval x (witness w) := by
    by_cases hn : w = .near
    · subst w
      simp [witness,x,sq_pos_of_pos hu]
    have := hv' hn
    cases w <;> simp [witness,x] <;> positivity
  have hg : 0 < eval x (mult w) := by
    cases w <;> simp [mult,x] <;> positivity
  have hh (q : P) (hq : Poly.Test 240 (mult w*q-witness w)) : 0 < eval x q := by
    have ht := sound hq hx
    rw [eval_sub,eval_mul,sub_nonneg] at ht
    exact pos_of_mul_pos_right (hw.trans_le ht) hg.le
  have hD := h.posD
  have hB := h.posB
  have hZ := h.posZ
  have hE := h.posE
  have hV := h.posV
  simp only [Data.real] at hD hB hZ hE hV
  constructor
  · have ht := hh _ (checkedF hi w)
    unfold x at ht
    rw [h.evalF] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  · have ht := hh _ (checkedB hi w)
    unfold x at ht
    rw [h.evalB] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  · have ht := hh _ (checkedP hi w)
    unfold x at ht
    rw [h.evalP] at ht
    exact pos_of_mul_pos_right ht (by positivity)

private theorem parameters (hm : m ∈ Ioo (9/5) (15/7)) :
    ∃ hi s, 0 ≤ s ∧ 0 < d₀ hi s ∧ m₀ hi s = m*d₀ hi s ∧ j₀ hi s = max 2 m*d₀ hi s := by
  rcases lt_or_ge m 2 with h | h
  · let s := (5*m-9)/(10-5*m)
    have hv : 0 < 10-5*m := by linarith
    have hs : 0 ≤ s := div_nonneg (by linarith [hm.1]) hv.le
    refine ⟨false,s,hs,by simp [d₀];positivity,?_,by simp [j₀,max_eq_left h.le]⟩
    simp [m₀,d₀,s];field_simp;ring
  let s := (7*m-14)/(15-7*m)
  have hv : 0 < 15-7*m := by linarith [hm.2]
  have hs : 0 ≤ s := div_nonneg (by linarith) hv.le
  have he : m₀ true s = m*d₀ true s := by simp [m₀,d₀,s];field_simp;ring
  exact ⟨true,s,hs,by simp [d₀];positivity,he,by simpa [j₀,max_eq_right h] using he⟩

def rate (w : Wing) (m a t : ℝ) :=
  match w with
  | .near => max 2 m/2
  | .uniform => max 2 m/2+7/100
  | .shape => max 2 m/2+(a-max 2 m)/(8*a)
  | .outer => 1+15*(a-max 2 m)/(4*t)

def region (w : Wing) (a : ℝ) :=
  match w with
  | .near => Ico (2/5) 2
  | .outer => Ioi a
  | _ => Ioo 0 (2/5)

theorem columns (w : Wing) (hm : m ∈ Ioo (9/5) (15/7)) (ha : max 2 m < a)
    (ht : t ∈ region w a) : Columns m a t ((m+2)*rate w m a t) 0 := by
  obtain ⟨i,s,hs,hd,hM,hJ⟩ := parameters hm
  let D := d₀ i s
  let u := a-max 2 m
  have hD : 0 < D := hd
  have hu : 0 < u := sub_pos.mpr ha
  have ha' : 0 < a := by linarith [le_max_left 2 m]
  have hA : j₀ i s + D*u = a*D := by rw [hJ];unfold D u;ring
  have h₁ (ht : t ∈ Ioo 0 (2/5)) : ∃ v > 0, 2*v = t*(5*(1+v)) := by
    have hv : 0 < 2-5*t := by linarith [ht.2]
    refine ⟨5*t/(2-5*t),div_pos (by linarith [ht.1]) hv,?_⟩
    field_simp;ring
  cases w
  · change t ∈ Ico (2/5) 2 at ht
    let v := (5*t-2)/(10-5*t)
    have hv : 0 < 10-5*t := by linarith [ht.2]
    have hv' : 0 ≤ v := div_nonneg (by linarith [ht.1]) hv.le
    have he : 2+10*v = t*(5*(1+v)) := by unfold v; field_simp;ring
    apply cert i .near hs hu hv' (fun h => (h rfl).elim)
    simp only [vals.eq_def,rate,reduceCtorEq,↓reduceIte]
    refine ⟨hd,hd,by positivity,by positivity,by positivity,hM,hA,he,?_,by simp⟩
    dsimp only;rw [hM,hJ];ring
  · obtain ⟨v,hv,he⟩ := h₁ ht
    apply cert i .uniform hs hu hv.le (fun _ => hv)
    simp only [vals.eq_def,rate,reduceCtorEq,↓reduceIte]
    refine ⟨hd,hd,by positivity,by positivity,by positivity,hM,hA,he,?_,by simp⟩
    dsimp only;rw [hM,hJ];ring
  · obtain ⟨v,hv,he⟩ := h₁ ht
    apply cert i .shape hs hu hv.le (fun _ => hv)
    simp only [vals.eq_def,rate,reduceCtorEq,↓reduceIte]
    unfold D at hA
    have hi : 0 < j₀ i s+d₀ i s*u := by rw [hA]; positivity
    refine ⟨hd,hd,by positivity,by positivity,by positivity,hM,hA,he,?_,by simp⟩
    dsimp only;rw [hA,hM,hJ];unfold u;field_simp;ring
  change a < t at ht
  have hv := sub_pos.mpr ht
  have ht' := ha'.trans ht
  apply cert i .outer hs hu hv.le (fun _ => hv)
  simp only [vals.eq_def,rate,↓reduceIte]
  unfold D at hA
  have he : j₀ i s+d₀ i s*u+d₀ i s*(t-a) = t*d₀ i s := by rw [hA];ring
  have hi : 0 < j₀ i s+d₀ i s*u+d₀ i s*(t-a) := by rw [he];positivity
  refine ⟨hd,hd,hd,by positivity,by positivity,hM,hA,he,?_,by simp⟩
  dsimp only;rw [he,hM];unfold u;field_simp

end
end FourCycles.One.Stable.Cert.Tail
