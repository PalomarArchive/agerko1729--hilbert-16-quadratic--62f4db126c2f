module

public import FourCycles.StableSign

@[expose] public section

/-! # Maps from the positive orthants to the coefficient ranges in §§8–9 -/

namespace FourCycles.One.Stable.Cert
open Set FourCycles.Packing
noncomputable section
set_option maxHeartbeats 2000000

def rad (m : ℝ) := (4*m+2)/(m+3)
def middle (m : ℝ) := 6*(m+3)^2*(3*m+4)/(125*(m+1))
def weight (m a t : ℝ) := (m*a^2+(2-m)*t^2)/(2*a^2)
def offset (m : ℝ) :=
  4*(2*m+1)^3*(6*(m+3)^2*(3*m+4)-25*(m+1)*(10*m+1))/(3125*(2-m)*(1+m)^3)

variable {m a t c b : ℝ}

private def lo (M D A B T Z X Y : ℝ) : Data ℝ :=
  ⟨M,D,A,B,T,Z,10*M*Y+D*X,5*D*Y,
    4*X*(2*M+D)^3*(6*(M+3*D)^2*(3*M+4*D)-25*D*(M+D)*(10*M+D)),
    3125*Y*D^2*(2*D-M)*(D+M)^3⟩

private def mid (M D A B T Z : ℝ) : Data ℝ :=
  ⟨M,D,A,B,T,Z,6*(M+3*D)^2*(3*M+4*D),125*(M+D)*D^2,0,1⟩

private def hi (M D A T Z : ℝ) : Data ℝ :=
  ⟨M,D,A,1,T,Z,M+2*D,D,0,1⟩

private def vals (d : Row) (s u v : ℝ) : Data ℝ :=
  match d with
  | .lowLeft | .lowZero | .lowOne =>
    let M := 3*s
    let D := 2*(1+s)
    let B := M+3*D
    let A := 4*M+2*D+B*u
    let T := if d = .lowLeft then (4*M+2*D)*v else A+B*v
    let Z := if d = .lowLeft then B*(1+v) else B
    let X := if d = .lowLeft then M*A^2*Z^2+(2*D-M)*B^2*T^2 else if d = .lowOne then 1 else 0
    let Y := if d = .lowLeft then 2*D*A^2*Z^2 else 1
    lo M D A B T Z X Y
  | .midLeft | .midRight =>
    let M := 3+4*s
    let D := 2*(1+s)
    let B := (M+3*D)*(1+u)
    let A := 4*M+2*D+2*(M+3*D)*u
    let T := if d = .midLeft then A*v else A+B*v
    let Z := if d = .midLeft then B*(1+v) else B
    mid M D A B T Z
  | .highLeft | .highRight =>
    let A := 2+u
    let M := 15*(A-1)+2*(9*A-8)*s
    let D := 10*(A-1)*(1+s)
    let T := if d = .highLeft then 2*v else A+v
    let Z := if d = .highLeft then 1+v else 1
    hi M D A T Z

private theorem eval_vals (d : Row) (s u v : ℝ) :
    (data d).real ![s,u,v] = vals d s u v := by
  cases d <;> simp [data,Data.real,vals,lo,mid,hi]

variable {s u v M D A B T Z X Y e : ℝ}

private theorem cert (d : Row) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 < v)
    (h : Spec (vals d s u v) m a t c b) : Columns m a t c b := by
  rw [←eval_vals] at h
  exact h.columns (by intro i; fin_cases i <;> simp [hs,hu,hv.le]) hv

private theorem lo_spec (hm : m ∈ Ioo 0 2) (hD : 0 < D) (hB : 0 < B) (hZ : 0 < Z)
    (hY : 0 < Y) (hM : M = m*D) (hA : A = a*B) (hT : T = t*Z) (hX : X = e*Y) :
    Spec (lo M D A B T Z X Y) m a t (2*m+e/5) (e*offset m) := by
  have hg := sub_pos.mpr hm.2
  have hh := hm.1
  have hz : 0 < 2*D-M := by rw [hM,←sub_mul]; exact mul_pos hg hD
  have hM' : 0 < M := hM.symm ▸ mul_pos hh hD
  unfold lo
  refine ⟨hD,hB,hZ,by positivity,by positivity,hM,hA,hT,?_,?_⟩
  · dsimp; rw [hM,hX];ring
  dsimp only
  rw [hM,hX,offset]
  field_simp

private theorem mid_spec (hm : 0 < m) (hD : 0 < D) (hB : 0 < B) (hZ : 0 < Z)
    (hM : M = m*D) (hA : A = a*B) (hT : T = t*Z) :
    Spec (mid M D A B T Z) m a t (middle m) 0 := by
  have hM' : 0 < M := hM.symm ▸ mul_pos hm hD
  unfold mid
  refine ⟨hD,hB,hZ,by positivity,by positivity,hM,hA,hT,?_,by simp⟩
  dsimp only
  rw [hM,middle]; field_simp

private theorem hi_spec (hD : 0 < D) (hZ : 0 < Z)
    (hM : M = m*D) (hA : A = a) (hT : T = t*Z) :
    Spec (hi M D A T Z) m a t (m+2) 0 := by
  unfold hi
  refine ⟨hD,by positivity,hZ,hD,by positivity,hM,by simpa using hA,hT,?_,by simp⟩
  dsimp;rw [hM]; ring

private theorem interval_var {x y t : ℝ} (hx : x ≤ t) (hy : t < y) :
    ∃ s ≥ 0, x+y*s = t*(1+s) := by
  have hh := sub_pos.mpr hy
  refine ⟨(t-x)/(y-t), div_nonneg (sub_nonneg.mpr hx) hh.le,?_⟩
  field_simp; ring

private theorem positive_var {y t : ℝ} (h : t ∈ Ioo 0 y) :
    ∃ s > 0, y*s = t*(1+s) := by
  have hh := sub_pos.mpr h.2
  refine ⟨t/(y-t),div_pos h.1 hh,?_⟩
  field_simp; ring

theorem middle_columns (hm : m ∈ Ico (3/2) 2) (ha : a ∈ Ico (rad m) 2)
    (ht : t ∈ Ioo 0 a ∨ a < t) : Columns m a t (middle m) 0 := by
  obtain ⟨s,hs,he⟩ := interval_var hm.1 hm.2
  obtain ⟨u,hu,hf⟩ := interval_var ha.1 ha.2
  let M := 3+4*s
  let D := 2*(1+s)
  let B := (M+3*D)*(1+u)
  let A := 4*M+2*D+2*(M+3*D)*u
  have hm' : 0 < m := by linarith [hm.1]
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B M; positivity
  have hM : M = m*D := by unfold M D; linarith only [he]
  have hA : A = a*B := by
    unfold A B
    rw [hM]
    unfold rad at hf
    field_simp at hf
    linear_combination D*hf
  rcases ht with ht | ht
  · obtain ⟨v,hv,hg⟩ := positive_var ht
    apply cert .midLeft hs hu hv
    have hT : A*v = t*(B*(1+v)) := by rw [hA]; linear_combination B*hg
    exact mid_spec hm' hD hB (mul_pos hB (by positivity)) hM hA hT
  apply cert .midRight hs hu (sub_pos.mpr ht)
  have hT : A+B*(t-a) = t*B := by rw [hA];ring
  exact mid_spec hm' hD hB hB hM hA hT

def upper (a : ℝ) := (9*a-8)/(5*(a-1))

theorem high_columns (hm : m ∈ Ico (3/2) (upper a)) (ha : 2 ≤ a)
    (ht : t ∈ Ioo 0 2 ∨ a < t) : Columns m a t (m+2) 0 := by
  obtain ⟨s,hs,he⟩ := interval_var hm.1 hm.2
  let u := a-2
  let A := 2+u
  let M := 15*(A-1)+2*(9*A-8)*s
  let D := 10*(A-1)*(1+s)
  have hA : A = a := by unfold A u; ring
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hD : 0 < D := by
    have h : 0 < A-1 := by linarith
    unfold D; positivity
  have hM : M = m*D := by
    unfold M D
    rw [hA]
    unfold upper at he
    have h : 0 < a-1 := by linarith
    field_simp at he
    linarith only [he]
  rcases ht with ht | ht
  · obtain ⟨v,hv,hg⟩ := positive_var ht
    apply cert .highLeft hs hu hv
    exact hi_spec hD (by positivity : 0 < 1+v) hM hA hg
  apply cert .highRight hs hu (sub_pos.mpr ht)
  exact hi_spec hD one_pos hM hA (show A+(t-a) = t*1 by rw [hA]; ring)

theorem low_columns (hm : m ∈ Ioo 0 (3/2)) (ha : rad m ≤ a)
    (ht : t ∈ Ioo 0 (rad m) ∧ e = weight m a t ∨ a < t ∧ (e = 0 ∨ e = 1)) :
    Columns m a t (2*m+e/5) (e*offset m) := by
  obtain ⟨s,hs,he⟩ := positive_var hm
  let u := a-rad m
  let M := 3*s
  let D := 2*(1+s)
  let B := M+3*D
  let A := 4*M+2*D+B*u
  have hm' : m ∈ Ioo 0 2 := ⟨hm.1,by linarith [hm.2]⟩
  have hu : 0 ≤ u := sub_nonneg.mpr ha
  have hh := hm.1
  have hrad : 0 < rad m := by unfold rad;positivity
  have ha' := hrad.trans_le ha
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B M; positivity
  have hA' : 0 < A := by unfold A M; positivity
  have hM : M = m*D := by unfold M D; linarith only [he]
  have hf : 4*M+2*D = rad m*B := by
    unfold B rad
    rw [hM]
    field_simp
  have hA : A = a*B := by unfold A u;rw [hf];ring
  rcases ht with ⟨ht,rfl⟩ | ⟨ht,he⟩
  · obtain ⟨v,hv,hg⟩ := positive_var ht
    apply cert .lowLeft hs.le hu hv
    let T := (4*M+2*D)*v
    let Z := B*(1+v)
    have hT : T = t*Z := by unfold T Z;rw [hf];linear_combination B*hg
    have hZ : 0 < Z := by unfold Z;positivity
    have hX : M*A^2*Z^2+(2*D-M)*B^2*T^2 = weight m a t*(2*D*A^2*Z^2) := by
      rw [hM,hA,hT,weight]
      field_simp
    exact lo_spec hm' hD hB hZ (by positivity : 0 < 2*D*A^2*Z^2) hM hA hT hX
  have hT : A+B*(t-a) = t*B := by rw [hA];ring
  rcases he with rfl | rfl
  · apply cert .lowZero hs.le hu (sub_pos.mpr ht)
    exact lo_spec hm' hD hB hB one_pos hM hA hT (mul_one 0).symm
  apply cert .lowOne hs.le hu (sub_pos.mpr ht)
  exact lo_spec hm' hD hB hB one_pos hM hA hT (mul_one 1).symm

private theorem affine_pos {e a b c : ℝ} (he : e ∈ Icc 0 1)
    (ha : 0 < a) (hb : 0 < b) (h : c = (1-e)*a+e*b) : 0 < c := by
  rw [h]
  rcases he.2.eq_or_lt with rfl | h'
  · simpa using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h') ha) (mul_nonneg he.1 hb.le)

theorem low_right (hm : m ∈ Ioo 0 (3/2)) (ha : rad m ≤ a) (ht : a < t) (he : e ∈ Icc 0 1) :
    Columns m a t (2*m+e/5) (e*offset m) := by
  have h₀ := low_columns hm ha (.inr ⟨ht,Or.inl rfl⟩)
  have h₁ := low_columns hm ha (.inr ⟨ht,Or.inr rfl⟩)
  exact ⟨affine_pos he h₀.f h₁.f (by unfold colF;ring),
    affine_pos he h₀.b h₁.b (by unfold colB;ring),
    affine_pos he h₀.p h₁.p (by unfold colP colB;ring)⟩

theorem weight_mem (hm : m ∈ Ioo 0 2) (ht : t ∈ Ioo 0 a) : weight m a t ∈ Icc 0 1 := by
  have ha := ht.1.trans ht.2
  have hg := sub_pos.mpr hm.2
  have hh := hm.1
  constructor
  · unfold weight;positivity
  rw [weight,div_le_one (by positivity)]
  linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ht.2 ht.1.le (by norm_num : 2 ≠ 0)) hg]

def First (m a : ℝ) : Prop := m ≤ 9/5 ∨ m < 2 ∧ a ≤ 2

theorem First.bound (h : First m a) : m < 2 := by
  rcases h with h | h
  · linarith
  exact h.1

theorem First.below (h : First m a) (ha : 2 ≤ a) : m < upper a := by
  rcases h with h | h
  · apply h.trans_lt
    unfold upper
    rw [lt_div_iff₀ (by linarith)]
    linarith
  rw [le_antisymm h.2 ha]
  norm_num [upper]
  exact h.1

theorem First.columns {x y : ℝ} (h : First m a) (hm : 0 < m) (ha : rad m ≤ a)
    (hx : x ∈ Ioo 0 (rad m)) (hy : a < y) :
    ∃ c b, 0 < c ∧ Columns m a x c b ∧ Columns m a y c b := by
  have ht : x ∈ Ioo 0 a := ⟨hx.1,hx.2.trans_le ha⟩
  rcases lt_or_ge m (3/2) with h₁ | h₁
  · have he := weight_mem ⟨hm,h.bound⟩ ht
    have hpos : 0 < 2*m+weight m a x/5 := by linarith [he.1]
    exact ⟨_,_,hpos,low_columns ⟨hm,h₁⟩ ha (.inl ⟨hx,rfl⟩),low_right ⟨hm,h₁⟩ ha hy he⟩
  rcases lt_or_ge a 2 with h₂ | h₂
  · have hpos : 0 < middle m := by unfold middle;positivity
    exact ⟨_,_,hpos,middle_columns ⟨h₁,h.bound⟩ ⟨ha,h₂⟩ (.inl ht),
      middle_columns ⟨h₁,h.bound⟩ ⟨ha,h₂⟩ (.inr hy)⟩
  have h₃ : rad m < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith [h.bound])
  exact ⟨m+2,0,by linarith,high_columns ⟨h₁,h.below h₂⟩ h₂ (.inl ⟨hx.1,hx.2.trans h₃⟩),
    high_columns ⟨h₁,h.below h₂⟩ h₂ (.inr hy)⟩

end
end FourCycles.One.Stable.Cert
