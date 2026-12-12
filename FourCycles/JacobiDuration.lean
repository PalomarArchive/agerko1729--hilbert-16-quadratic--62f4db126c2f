module

public import FourCycles.JacobiExtra

@[expose] public section

/-!
# Duration bounds above an interior cut, Lemma 14.9

Two explicit affine upper bounds for the reciprocals of the
comparison constants have sum `2.21 + 4.4 v`. We differentiate
the power of the remaining height in visit time. This avoids
an improper integration at the turn.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter
open scoped Topology

namespace Extra

def force (d v : ℝ) := 1-7/5*d-16/5*v^2
def Cplus (v : ℝ) := 221/200+7/20*v
def Cminus (v : ℝ) := 221/200+81/20*v

theorem constants {d v : ℝ} (hd : d < 2/25) (hv : v ∈ Ioo (0:ℝ) (3/20)) :
    0 < force d v ∧ 0 < Cplus v ∧ 0 < Cminus v ∧
      1+d < force d v*(Cplus v)^2 ∧ 1+d+5*v*Cminus v < force d v*(Cminus v)^2 := by
  have hp := hv.1
  have h₁ := mul_lt_mul_of_pos_left hv.2 hp
  have h₂ := mul_lt_mul_of_pos_left hv.2 (sq_pos_of_pos hp)
  have h₃ := mul_lt_mul_of_pos_left hv.2 (pow_pos hp 3)
  have hh : 0 < force d v := by unfold force; linarith only [hd,h₁,hv.2]
  have hu : 0 < Cplus v := by unfold Cplus; positivity
  have hz : 0 < Cminus v := by unfold Cminus; positivity
  refine ⟨hh,hu,hz,?_,?_⟩
  · have h := mul_lt_mul_of_pos_left hd (sq_pos_of_pos hu)
    unfold Cplus at h
    unfold Cplus force
    linarith only [h,h₁,h₂,h₃,hp,hd]
  · have h := mul_lt_mul_of_pos_left hd (sq_pos_of_pos hz)
    unfold Cminus at h
    unfold Cminus force
    linarith only [h,h₁,h₂,h₃,hp,hd]

/-- A barrier with no lower bound on its derivative at the initial
endpoint. Any positive violation has a maximum away from that
endpoint, where its left derivative is nonnegative. -/
theorem barrier {t : ℝ} {f : ℝ → ℝ} (ht : 0 ≤ t) (hc : ContinuousOn f (Icc 0 t))
    (h₀ : f 0 ≤ 0) (hd : ∀ x ∈ Ioc 0 t, 0 < f x → ∃ d, d < 0 ∧ HasDerivAt f d x) : f t ≤ 0 := by
  by_contra! hn
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  have hh := hn.trans_le (hm (right_mem_Icc.mpr ht))
  have hp : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact hh.not_ge h₀)
  obtain ⟨d,hd,hv⟩ := hd x ⟨hp,hx.2⟩ hh
  have hu : ∀ᶠ y in 𝓝[<] x, slope f x y < 0 :=
    (hv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually (eventually_lt_nhds hd)
  obtain ⟨y,hy,he⟩ := (hu.and (Ioo_mem_nhdsLT hp)).exists
  have ha := hm (show y ∈ Icc 0 t from ⟨he.1.le,he.2.le.trans hx.2⟩)
  rw [slope_def_field] at hy
  exact hy.not_ge (div_nonneg_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr he.2.le))

variable {t : ℝ}

section
variable {U G f W P : ℝ → ℝ} {h A D C η : ℝ}

theorem lower_speed (ht : 0 ≤ t) (hc : 0 < C) (hd : 0 < D)
    (hg : h+A*C ≤ D*C^2)
    (hu : ContinuousOn U (Icc 0 t)) (hp : ContinuousOn P (Icc 0 t)) (h₀ : U 0 ≤ C*P 0)
    (hm : ∀ x ∈ Ioc 0 t, 0 < U x ∧ 0 < G x ∧ 0 < f x ∧ 0 < P x ∧ D*G x ≤ W x ∧ -A*G x ≤ η*U x)
    (hU : ∀ x ∈ Ioc 0 t, HasDerivAt U (f x*h*G x/U x) x)
    (hP : ∀ x ∈ Ioc 0 t, HasDerivAt P (f x*(W x/P x+η)) x) : U t ≤ C*P t := by
  apply sub_nonpos.mp
  apply barrier (f := fun x => U x-C*P x) ht (hu.sub (continuousOn_const.mul hp)) (sub_nonpos.mpr h₀)
  intro x hx hi
  obtain ⟨hu,hv,hf,hp,hw,he⟩ := hm x hx
  have hh := (mul_pos hd hv).trans_le hw
  have ha : W x*C < W x/P x*U x := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hp]
    linarith only [mul_pos hh hi]
  have hk : h*G x < C*(W x/P x+η)*U x := by
    linarith only [mul_lt_mul_of_pos_left ha hc,mul_le_mul_of_nonneg_left he hc.le,
      mul_le_mul_of_nonneg_right hw (sq_nonneg C),mul_le_mul_of_nonneg_right hg hv.le]
  refine ⟨_,?_,(hU _ hx).sub ((hP _ hx).const_mul C)⟩
  rw [sub_neg,div_lt_iff₀ hu]
  linarith only [mul_lt_mul_of_pos_left hk hf]

end

variable {tE tEE T : ℝ} {i : SingularFlight tE tEE} (v : Visits i T)

structure Passage (t : ℝ) where
  mem : t ∈ Ioo 0 T
  d : ℝ
  ratio : ℝ
  s : ℝ
  R : ℝ → ℝ
  U : ℝ → ℝ
  G : ℝ → ℝ
  small : d < 2/25
  narrow : ratio ∈ Ioo (0:ℝ) (3/20)
  positive : 0 < s
  rc : ContinuousOn R (Icc 0 t)
  uc : ContinuousOn U (Icc 0 t)
  r₀ : R 0 = 0
  u₀ : U 0 = 0
  up : ∀ x ∈ Ioc 0 t, 0 < U x
  gp : ∀ x ∈ Ioc 0 t, 0 < G x
  upper : ∀ x ∈ Ioc 0 t, U x ≤ 5*ratio*G x
  lower : ∀ x ∈ Ioc 0 t, force d ratio*G x ≤ v.W (v.heightOf x)
  rd : ∀ x ∈ Ioc 0 t, HasDerivAt R (v.flux x*s/U x) x
  ud : ∀ x ∈ Ioc 0 t, HasDerivAt U (v.flux x*(1+d)*G x/U x) x

namespace Passage

variable {v} (q : Passage v t)

theorem launch : v.p 0 = 0 ∧ v.n 0 = 0 := by
  simp only [Visits.p,Visits.n,Visits.r,Function.comp_apply,Pi.neg_apply,add_zero,v.turn]
  have hv := i.C.velocity (Ioo_subset_Icc_self i.C.turn)
  rw [i.C.r_turn] at hv
  change i.vel i.C.τ = _ at hv
  constructor <;> linarith only [hv]

theorem bounds {x : ℝ} (hx : x ∈ Ioc 0 t) :
    q.U x ≤ Cplus q.ratio*v.p x ∧ q.U x ≤ Cminus q.ratio*v.n x := by
  obtain ⟨hd,hc₁,hc₂,he,hf⟩ := constants q.small q.narrow
  have hh : ∀ y ∈ Ioc 0 x, y ∈ Ioc 0 t := fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
  have hi : ∀ y ∈ Ioc 0 x, y ∈ Ioo 0 T := fun _ hy => ⟨hy.1,(hh _ hy).2.trans_lt q.mem.2⟩
  have hz : Icc (0:ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right (hx.2.trans q.mem.2.le)
  have hu := q.uc.mono (Icc_subset_Icc_right hx.2)
  constructor
  · apply lower_speed (A := 0) (η := 1) (W := v.W ∘ v.heightOf) (h := 1+q.d)
      hx.1.le hc₁ hd (by linarith only [he]) hu (v.p_cont.mono hz) (by rw [q.u₀,(launch (v := v)).1,mul_zero])
      _ (fun _ h => q.ud _ (hh _ h))
    · intro y hy
      obtain ⟨hp,hn⟩ := v.positive (Ioo_subset_Ioc_self (hi _ hy))
      apply (v.speeds (hi _ hy)).1.congr_deriv
      simp only [Visits.flux,Visits.L,Visits.heightOf,Pi.add_apply,Function.comp_apply]
      field_simp
      ring
    · intro y hy
      have ht := hh _ hy
      have hv := Ioo_subset_Ioc_self (hi _ hy)
      exact ⟨q.up _ ht,q.gp _ ht,v.flux_pos hv,(v.positive hv).1,q.lower _ ht,by linarith only [q.up _ ht]⟩
  · apply lower_speed (A := 5*q.ratio) (η := -1) (W := v.W ∘ v.heightOf)
      hx.1.le hc₂ hd hf.le hu (v.n_cont.mono hz) (by rw [q.u₀,(launch (v := v)).2,mul_zero])
      _ (fun _ h => q.ud _ (hh _ h))
    · intro y hy
      obtain ⟨hp,hn⟩ := v.positive (Ioo_subset_Ioc_self (hi _ hy))
      apply (v.speeds (hi _ hy)).2.congr_deriv
      simp only [Visits.flux,Visits.L,Visits.heightOf,Pi.add_apply,Function.comp_apply]
      field_simp
      ring
    · intro y hy
      have ht := hh _ hy
      have hv := Ioo_subset_Ioc_self (hi _ hy)
      exact ⟨q.up _ ht,q.gp _ ht,v.flux_pos hv,(v.positive hv).2,q.lower _ ht,by linarith only [q.upper _ ht]⟩

theorem time : t*q.s ≤ (221/100+22/5*q.ratio)*q.R t := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope q.R (fun y => v.flux y*q.s/q.U y) q.mem.1 q.rc
    (fun _ h => q.rd _ (Ioo_subset_Ioc_self h))
  have ht := Ioo_subset_Ioc_self hx
  obtain ⟨hp,hn⟩ := v.positive ⟨hx.1,(hx.2.trans q.mem.2).le⟩
  obtain ⟨h₁,h₂⟩ := q.bounds ht
  have h₃ : q.U x ≤ (221/100+22/5*q.ratio)*v.flux x := by
    unfold Visits.flux Visits.L
    simp only [Pi.add_apply]
    rw [←mul_div_assoc,le_div_iff₀ (add_pos hp hn)]
    unfold Cplus at h₁
    unfold Cminus at h₂
    linarith only [mul_le_mul_of_nonneg_right h₁ hn.le,mul_le_mul_of_nonneg_right h₂ hp.le]
  rw [q.r₀,sub_zero,sub_zero,div_eq_div_iff (q.up _ ht).ne' q.mem.1.ne'] at he
  apply le_of_mul_le_mul_left _ (q.up _ ht)
  linarith only [congrArg (fun y => (221/100+22/5*q.ratio)*y) he,
    mul_le_mul_of_nonneg_right h₃ (mul_pos q.mem.1 q.positive).le]

end Passage

variable {v}

/-- The cut and the scale of its primitive. The final two bounds
on position are taken in the original, unit-section normalization. -/
structure Ray (v : Visits i T) (t : ℝ) where
  d : ℝ
  ratio : ℝ
  s : ℝ
  A : ℝ
  X : ℝ → ℝ
  mem : t ∈ Ioo 0 T
  dpos : 0 < d
  small : d < 2/25
  narrow : ratio ∈ Ioo (0:ℝ) (3/20)
  spos : 0 < s
  Apos : 0 < A
  cut : 0 < X t
  high : ∀ x ∈ Ioc 0 t, X t ≤ X x
  scale : 1/X t ≤ 5*ratio*s
  hc : ContinuousOn v.heightOf (Icc 0 t)
  rel : ∀ x ∈ Ioc 0 t, v.heightOf x < v.heightOf 0
  height : ∀ x ∈ Ioc 0 t, (2+d)*(v.heightOf 0-v.heightOf x) ≤ A*(1/X x)^(2+d)
  force : ∀ x ∈ Ioc 0 t, Extra.force d ratio*A*s^2*(1/X x)^d ≤ v.W (v.heightOf x)

namespace Ray
variable (q : Ray v t) {x : ℝ}

def Y (x : ℝ) := (2+q.d)*(v.heightOf 0-v.heightOf x)/q.A
def R (x : ℝ) := q.Y x^(1/(2+q.d))
def U (x : ℝ) := q.A*q.s*q.Y x^((1+q.d)/(2+q.d))
def G (x : ℝ) := q.A*q.s^2*q.Y x^(q.d/(2+q.d))

theorem dp : 0 < 2+q.d := by linarith only [q.dpos]
theorem hp : 0 < 1+q.d := by linarith only [q.dpos]

theorem yp (hx : x ∈ Ioc 0 t) : 0 < q.Y x := div_pos (mul_pos q.dp (sub_pos.mpr (q.rel _ hx))) q.Apos
theorem up (hx : x ∈ Ioc 0 t) : 0 < q.U x :=
  mul_pos (mul_pos q.Apos q.spos) (Real.rpow_pos_of_pos (q.yp hx) _)
theorem gp (hx : x ∈ Ioc 0 t) : 0 < q.G x :=
  mul_pos (mul_pos q.Apos (sq_pos_of_pos q.spos)) (Real.rpow_pos_of_pos (q.yp hx) _)

theorem yc : ContinuousOn q.Y (Icc 0 t) :=
  (continuousOn_const.mul (continuousOn_const.sub q.hc)).div_const _
theorem yd (hx : x ∈ Ioc 0 t) : HasDerivAt q.Y ((2+q.d)*v.flux x/q.A) x := by
  have h := v.height_deriv ⟨hx.1,hx.2.trans_lt q.mem.2⟩
  apply ((((h.const_sub (v.heightOf 0)).const_mul (2+q.d)).div_const _)).congr_deriv
  simp only [neg_neg]

theorem UR (hx : x ∈ Ioc 0 t) : q.U x*q.R x = q.A*q.s*q.Y x := by
  have hd := q.dp
  rw [U,R,mul_assoc,←Real.rpow_add (q.yp hx),
    show (1+q.d)/(2+q.d)+1/(2+q.d) = 1 by field_simp; ring,Real.rpow_one]

theorem GR (hx : x ∈ Ioc 0 t) : q.G x*q.R x = q.U x*q.s := by
  rw [G,R,mul_assoc,←Real.rpow_add (q.yp hx),
    show q.d/(2+q.d)+1/(2+q.d) = (1+q.d)/(2+q.d) by ring,U]
  ring

theorem rd (hx : x ∈ Ioc 0 t) : HasDerivAt q.R (v.flux x*q.s/q.U x) x := by
  have hy := q.yp hx
  have hd := q.dp
  have ha := q.Apos
  have hu := q.up hx
  apply ((q.yd hx).rpow_const (p := 1/(2+q.d)) (.inl hy.ne')).congr_deriv
  rw [Real.rpow_sub hy,Real.rpow_one]
  change _ * (q.R x/q.Y x) = _
  field_simp
  linear_combination v.flux x*(q.UR hx)

theorem ud (hx : x ∈ Ioc 0 t) : HasDerivAt q.U (v.flux x*(1+q.d)*q.G x/q.U x) x := by
  have hy := q.yp hx
  have hd := q.dp
  have ha := q.Apos
  have hu := q.up hx
  have hs := q.spos
  have hr : q.Y x ^ ((1+q.d)/(2+q.d)) = q.U x/(q.A*q.s) := by rw [U,mul_div_cancel_left₀ _ (mul_ne_zero ha.ne' hs.ne')]
  have hv : q.U x^2 = q.G x*q.A*q.Y x := by
    apply mul_right_cancel₀ hs.ne'
    linear_combination q.G x*(q.UR hx) - q.U x*(q.GR hx)
  apply (((q.yd hx).rpow_const (p := (1+q.d)/(2+q.d)) (.inl hy.ne')).const_mul (q.A*q.s)).congr_deriv
  rw [Real.rpow_sub hy,Real.rpow_one,hr]
  field_simp
  rw [hv]
  ring

theorem bound {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ Ioc 0 t) :
    q.Y x^(c/(2+q.d)) ≤ (1/q.X x)^c := by
  have hi := q.cut.trans_le (q.high _ hx)
  have h : q.Y x ≤ (1/q.X x)^(2+q.d) := (div_le_iff₀ q.Apos).mpr (by rw [mul_comm _ q.A]; exact q.height _ hx)
  refine (Real.rpow_le_rpow (q.yp hx).le h (div_nonneg hc q.dp.le)).trans_eq ?_
  rw [←Real.rpow_mul (by positivity),mul_div_cancel₀ _ q.dp.ne']

theorem r_bound (hx : x ∈ Ioc 0 t) : q.R x ≤ 1/q.X x := by
  simpa only [R,Real.rpow_one] using q.bound (by norm_num : (0:ℝ) ≤ 1) hx

theorem u_bound (hx : x ∈ Ioc 0 t) : q.U x ≤ 5*q.ratio*q.G x := by
  have hh := (q.r_bound hx).trans ((one_div_le_one_div_of_le q.cut (q.high _ hx)).trans q.scale)
  apply le_of_mul_le_mul_right _ q.spos
  linarith only [q.GR hx,mul_le_mul_of_nonneg_left hh (q.gp hx).le]

theorem g_bound (hx : x ∈ Ioc 0 t) : Extra.force q.d q.ratio*q.G x ≤ v.W (v.heightOf x) := by
  have hd := (constants q.small q.narrow).1
  have ha := q.Apos
  refine le_trans ?_ (q.force _ hx)
  unfold G
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.bound q.dpos.le hx) (by positivity)

def passage : Passage v t where
  mem := q.mem
  d := q.d
  ratio := q.ratio
  s := q.s
  R := q.R
  U := q.U
  G := q.G
  small := q.small
  narrow := q.narrow
  positive := q.spos
  rc := q.yc.rpow_const (fun _ _ => .inr (one_div_nonneg.mpr q.dp.le))
  uc := continuousOn_const.mul (q.yc.rpow_const (fun _ _ => .inr (div_nonneg q.hp.le q.dp.le)))
  r₀ := by simp only [R,Y,sub_self,mul_zero,zero_div,Real.zero_rpow (one_div_pos.mpr q.dp).ne']
  u₀ := by simp only [U,Y,sub_self,mul_zero,zero_div,Real.zero_rpow (div_pos q.hp q.dp).ne',mul_zero]
  up := fun _ hx => q.up hx
  gp := fun _ hx => q.gp hx
  upper := fun _ hx => q.u_bound hx
  lower := fun _ hx => q.g_bound hx
  rd := fun _ hx => q.rd hx
  ud := fun _ hx => q.ud hx

theorem time : t*q.s*q.X t ≤ 221/100+22/5*q.ratio ∧ t ≤ 5*q.ratio*(221/100+22/5*q.ratio) := by
  have hp := q.narrow.1
  have hb : 0 < 221/100+22/5*q.ratio := by positivity
  have hh : t*q.s ≤ (221/100+22/5*q.ratio)*q.R t := q.passage.time
  have he := hh.trans (mul_le_mul_of_nonneg_left (q.r_bound (right_mem_Ioc.mpr q.mem.1)) hb.le)
  refine ⟨(le_div_iff₀ q.cut).mp (by simpa only [mul_one_div] using he),?_⟩
  apply le_of_mul_le_mul_right _ q.spos
  linarith only [he,mul_le_mul_of_nonneg_left q.scale hb.le]

include q in
theorem short : t < 22/10 :=
  by linarith only [q.time.2,q.narrow.2,mul_lt_mul_of_pos_left q.narrow.2 q.narrow.1]

theorem small_deficit (hr : q.ratio < 3/25) {l : ℝ}
    (hl : l < 101/100*q.s^2*q.X t^2*q.d*(1-8*q.ratio)) :
    t^2*l < q.d*(5-14/10*t-6/10*t^2) := by
  have hp := q.narrow.1
  have hd := q.dpos
  have ht := q.mem.1
  have hs := q.spos
  have hx := q.cut
  have h₀ : 0 ≤ q.d*(1-8*q.ratio) := mul_nonneg hd.le (by linarith)
  have h₁ : t < 14*q.ratio := by linarith only [q.time.2,mul_lt_mul_of_pos_left hr hp,hp]
  have h₂ : 101/100*(221/100+22/5*q.ratio)^2*(1-8*q.ratio) < 5-14/10*t-6/10*t^2 := by
    linarith only [h₁,pow_lt_pow_left₀ h₁ ht.le (n := 2) (by decide),hp,sq_nonneg q.ratio,pow_pos hp 3]
  have h₃ := pow_le_pow_left₀ (show 0 ≤ t*q.s*q.X t by positivity) q.time.1 2
  linarith only [mul_lt_mul_of_pos_left hl (sq_pos_of_pos ht),mul_le_mul_of_nonneg_right h₃ h₀,
    mul_lt_mul_of_pos_left h₂ hd]

end Ray

end Extra

end FourCycles.Jacobi
