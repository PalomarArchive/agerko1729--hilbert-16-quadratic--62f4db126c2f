module

public import FourCycles.JacobiAffine

@[expose] public section

/-!
# Affine comparison flights below one quarter

The parameter is the square root of the deficit. The removable
singularity in the hyperbolic sine solution is filled by the
linear solution at deficit zero. The two positive denominators
also determine the imbalance and the normalized clock.
-/

noncomputable section

namespace FourCycles.Jacobi

open Real Set Filter
open scoped Topology

structure Reference where
  k : ℝ
  nonneg : 0 ≤ k
  small : k < 1/2

namespace Reference

variable (p : Reference)

def l := 1/4-p.k^2
def C (t : ℝ) := cosh (p.k*t)
def S (t : ℝ) := if p.k = 0 then t else sinh (p.k*t)/p.k
def E (t : ℝ) := exp (t/2)
def A (t : ℝ) := E t - p.C t - p.S t/2
def B (t : ℝ) := (E t)⁻¹ - p.C t + p.S t/2

def v (t : ℝ) := p.B t/p.A t
def z (t : ℝ) := (p.A t-p.B t)/(p.A t+p.B t)
def a (t : ℝ) := 1/2+p.l*p.S t/p.A t
def h (t : ℝ) := -1/2+p.l*p.S t/p.B t
def F (t : ℝ) := p.l*E t/(p.A t-p.B t)
def N (t : ℝ) := p.a t-p.h t
def σ (t : ℝ) := (p.a t+p.h t)/4

theorem lpos : 0 < p.l := by
  unfold l
  nlinarith only [(sq_lt_sq₀ p.nonneg (by norm_num)).mpr p.small]

theorem epos (t : ℝ) : 0 < E t := exp_pos _

theorem spos {t : ℝ} (ht : 0 < t) : 0 < p.S t := by
  unfold S
  split_ifs with h
  · exact ht
  · have hk := p.nonneg.lt_of_ne' h
    exact div_pos (sinh_pos_iff.mpr (mul_pos hk ht)) hk

theorem relation (t : ℝ) : p.C t^2-p.k^2*p.S t^2 = 1 := by
  unfold S C
  split_ifs with h
  · simp [h]
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 h)]
    exact cosh_sq_sub_sinh_sq _

theorem dC (t : ℝ) : HasDerivAt p.C (p.k^2*p.S t) t := by
  convert! ((hasDerivAt_id t).const_mul p.k).cosh using 1
  simp only [id_eq, S]
  split_ifs with h
  · simp [h]
  · field_simp

theorem dS (t : ℝ) : HasDerivAt p.S (p.C t) t := by
  by_cases h : p.k = 0
  · have he : p.S = id := by funext t; simp [S, h]
    rw [he, C, h, zero_mul, cosh_zero]
    exact hasDerivAt_id t
  · have he : p.S = fun t => sinh (p.k*t)/p.k := by funext t; simp [S, h]
    rw [he]
    convert! (((hasDerivAt_id t).const_mul p.k).sinh.div_const p.k) using 1
    simp only [C, id_eq]
    field_simp

theorem dE (t : ℝ) : HasDerivAt E (E t/2) t := by
  convert! ((hasDerivAt_id t).div_const 2).exp using 1
  simp only [id_eq, E]
  ring

theorem dA (t : ℝ) : HasDerivAt p.A (p.A t/2+p.l*p.S t) t := by
  convert! ((dE t).sub (p.dC t)).sub ((p.dS t).div_const 2) using 1
  unfold A l
  ring

theorem dB (t : ℝ) : HasDerivAt p.B (-p.B t/2+p.l*p.S t) t := by
  have he := epos t
  convert! (((dE t).inv he.ne').sub (p.dC t)).add ((p.dS t).div_const 2) using 1
  unfold B l
  field_simp
  ring

theorem start : p.A 0 = 0 ∧ p.B 0 = 0 := by simp [A, B, E, C, S]

private theorem force_pos {f : ℝ → ℝ} {r : ℝ} (he : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (r*f t+p.l*p.S t) t) {t : ℝ} (ht : 0 < t) : 0 < f t := by
  let g := fun t => exp (-r*t)*f t
  have h : ∀ t, HasDerivAt g (exp (-r*t)*p.l*p.S t) t := by
    intro u
    convert! (((hasDerivAt_id u).const_mul (-r)).exp).mul (hd u) using 1
    simp only [id_eq]
    ring
  obtain ⟨x, hx, h₁⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun u _ => (h u).continuousAt.continuousWithinAt) (fun u _ => h u)
  have h₂ := mul_pos (mul_pos (exp_pos (-r*x)) p.lpos) (p.spos hx.1)
  rw [h₁, sub_zero, div_pos_iff_of_pos_right ht] at h₂
  simp only [g, he, mul_zero, sub_zero] at h₂
  exact pos_of_mul_pos_right h₂ (exp_pos _).le

theorem apos {t : ℝ} (ht : 0 < t) : 0 < p.A t := by
  apply p.force_pos (r := 1/2) p.start.1 _ ht
  intro x
  convert! p.dA x using 1
  ring

theorem bpos {t : ℝ} (ht : 0 < t) : 0 < p.B t := by
  apply p.force_pos (r := -(1/2)) p.start.2 _ ht
  intro x
  convert! p.dB x using 1
  ring

theorem drop_deriv (t : ℝ) : HasDerivAt (p.A-p.B) ((p.A t+p.B t)/2) t := by
  convert! (p.dA t).sub (p.dB t) using 1
  ring

theorem order {t : ℝ} (ht : 0 < t) : p.B t < p.A t := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope _ _ ht
    (fun u _ => (p.drop_deriv u).continuousAt.continuousWithinAt) (fun u _ => p.drop_deriv u)
  have hh := half_pos (add_pos (p.apos hx.1) (p.bpos hx.1))
  rw [h, sub_zero, div_pos_iff_of_pos_right ht] at hh
  simpa only [Pi.sub_apply, p.start.1, p.start.2, sub_self, sub_zero, sub_pos] using hh

theorem speed {t : ℝ} (ht : 0 < t) : p.v t ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (p.bpos ht) (p.apos ht), (div_lt_one (p.apos ht)).mpr (p.order ht)⟩

theorem zmem {t : ℝ} (ht : 0 < t) : p.z t ∈ Ioo (0:ℝ) 1 := by
  have hb := p.bpos ht
  have ha := add_pos (p.apos ht) hb
  exact ⟨div_pos (sub_pos.mpr (p.order ht)) ha, (div_lt_one ha).mpr (by linarith only [hb])⟩

theorem fpos {t : ℝ} (ht : 0 < t) : 0 < p.F t :=
  div_pos (mul_pos p.lpos (epos t)) (sub_pos.mpr (p.order ht))

end Reference


namespace Reference

variable (p : Reference)

theorem dF {t : ℝ} (ht : 0 < t) : HasDerivAt p.F (-Cut.w (p.v t)*p.F t) t := by
  have hd := sub_pos.mpr (p.order ht)
  have ha := p.apos ht
  convert! ((dE t).const_mul p.l).div (p.drop_deriv t) hd.ne' using 1
  simp only [F, Cut.w, v, Pi.sub_apply]
  field_simp
  ring

theorem da {t : ℝ} (ht : 0 < t) : HasDerivAt p.a (-p.l*E t*p.B t/p.A t^2) t := by
  have he := epos t
  have ha := p.apos ht
  have h : p.C t*p.A t - p.S t*(p.A t/2+p.l*p.S t) = -E t * p.B t := by
    unfold A B l
    field_simp
    nlinarith only [p.relation t]
  convert! (((p.dS t).const_mul p.l).div (p.dA t) ha.ne').const_add (1/2) using 1
  linear_combination -p.l/p.A t^2*h

theorem dh {t : ℝ} (ht : 0 < t) : HasDerivAt p.h (-p.l*(E t)⁻¹*p.A t/p.B t^2) t := by
  have he := epos t
  have hb := p.bpos ht
  have h : p.C t*p.B t - p.S t*(-p.B t/2+p.l*p.S t) = -(E t)⁻¹ * p.A t := by
    unfold A B l
    field_simp
    nlinarith only [congrArg (E t * ·) (p.relation t)]
  convert! (((p.dS t).const_mul p.l).div (p.dB t) hb.ne').const_add (-1/2) using 1
  linear_combination -p.l/p.B t^2*h

theorem out_eq {t : ℝ} (ht : 0 < t) : HasDerivAt p.a (-p.F t * Cut.θ (p.v t)) t := by
  have hd := sub_pos.mpr (p.order ht)
  have ha := p.apos ht
  convert! p.da ht using 1
  unfold F Cut.θ v
  field_simp

theorem in_eq {t : ℝ} (ht : 0 < t) : HasDerivAt p.h
    (-p.F t * Cut.base t^3 * (1-p.v t)/p.v t^2) t := by
  have hd := sub_pos.mpr (p.order ht)
  have ha := p.apos ht
  have hb := p.bpos ht
  have he := epos t
  have h : Cut.base t^3 = (E t^2)⁻¹ := by
    rw [Late.base_eq, Real.exp_neg, E, ← exp_nat_mul]
    congr 2
    ring
  convert! p.dh ht using 1
  rw [h]
  unfold F v
  field_simp

theorem n_eq {t : ℝ} (ht : 0 < t) : HasDerivAt p.N (-p.F t * Cut.ψ (Cut.base t) (p.v t)) t := by
  convert! (p.out_eq ht).sub (p.in_eq ht) using 1
  unfold Cut.θ Cut.ψ
  ring

theorem zd {t : ℝ} (ht : 0 < t) :
    HasDerivAt p.z ((1-p.z t^2)*(1/2-2*p.z t*p.σ t)) t := by
  have ha := p.apos ht
  have hb := p.bpos ht
  convert! (p.drop_deriv t).div ((p.dA t).add (p.dB t)) (add_pos ha hb).ne' using 1
  simp only [z, σ, a, h, Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

theorem column_identity {t : ℝ} (ht : 0 < t) :
    (p.a t^2-p.k^2)*p.A t^2 = p.l*E t*(p.A t+p.B t) ∧
    (p.h t^2-p.k^2)*p.B t^2 = p.l*(E t)⁻¹*(p.A t+p.B t) := by
  have ha := p.apos ht
  have hb := p.bpos ht
  have he := epos t
  have h₁ : p.A t^2+p.A t*p.S t+p.l*p.S t^2 = E t*(p.A t+p.B t) := by
    unfold A B l
    field_simp
    nlinarith only [p.relation t]
  have h₂ : p.B t^2-p.B t*p.S t+p.l*p.S t^2 = (E t)⁻¹*(p.A t+p.B t) := by
    unfold A B l
    field_simp
    nlinarith only [congrArg (E t^2 * ·) (p.relation t)]
  constructor
  · rw [mul_assoc, ← h₁, a]
    unfold l
    field_simp
    ring
  · rw [mul_assoc, ← h₂, h]
    unfold l
    field_simp
    ring

theorem σd {t : ℝ} (ht : 0 < t) :
    HasDerivAt p.σ (-(1+3*p.z t^2)*p.σ t^2+p.z t*p.σ t-p.l/4) t := by
  have ha := p.apos ht
  have hb := p.bpos ht
  obtain ⟨h₁, h₂⟩ := p.column_identity ht
  have h₃ := (eq_div_iff (sq_pos_of_pos ha).ne').mpr h₁
  have h₄ := (eq_div_iff (sq_pos_of_pos hb).ne').mpr h₂
  have hs : HasDerivAt p.σ
      (-(p.B t*(p.a t^2-p.k^2)+p.A t*(p.h t^2-p.k^2))/(4*(p.A t+p.B t))) t := by
    convert! ((p.da ht).add (p.dh ht)).div_const 4 using 1
    rw [h₃, h₄]
    have he := epos t
    field_simp
    ring
  convert! hs using 1
  unfold σ z a h l
  field_simp
  ring

end Reference


namespace Reference

variable (p : Reference)

private theorem first {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt f v 0) (he : f 0 = 0) :
    Tendsto (fun t => f t/t) (𝓝[>] 0) (𝓝 v) := by
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  refine h.congr' (.of_forall fun x => ?_)
  simp [slope, he, div_eq_inv_mul]

private theorem next {n : ℕ} {f g : ℝ → ℝ} {v : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (he : f 0 = 0) (hg : Tendsto (fun t => g t / t^n) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun t => f t / t^(n+1)) (𝓝[>] 0) (𝓝 (v/(n+1))) := by
  have h := (hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [he] at h
  apply Visits.power_limit (by norm_num : (0:ℝ) < 1) (by omega) (fun t _ => hd t) h
  refine (hg.div_const (n+1)).congr' (.of_forall fun t => ?_)
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, div_div, mul_comm]

theorem S₁ : Tendsto (fun t => p.S t/t) (𝓝[>] 0) (𝓝 1) := by
  simpa [C] using first (p.dS 0) (by simp [S])

theorem S₂ : Tendsto (fun t => (p.S t-t)/t^2) (𝓝[>] 0) (𝓝 0) := by
  have hd : ∀ t, HasDerivAt (p.S-id) (p.C t-1) t := fun t => (p.dS t).sub (hasDerivAt_id t)
  have h : Tendsto (fun t => (p.C t-1)/t^1) (𝓝[>] 0) (𝓝 0) := by
    simpa [S] using first ((p.dC 0).sub_const 1) (by simp [C])
  simpa only [Pi.sub_apply, id_eq, Nat.reduceAdd, zero_div] using next hd (by simp [S]) h

private theorem denominators {r : ℝ} {f : ℝ → ℝ} (he : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (r*f t+p.l*p.S t) t) :
    Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 (p.l/2)) ∧
    Tendsto (fun t => (f t-p.l*t^2/2)/t^3) (𝓝[>] 0) (𝓝 (r*p.l/6)) := by
  have h₁ : Tendsto (fun t => f t/t) (𝓝[>] 0) (𝓝 0) := by simpa [he, S] using first (hd 0) he
  have h₂ : Tendsto (fun t => (r*f t+p.l*p.S t)/t^1) (𝓝[>] 0) (𝓝 p.l) := by
    simpa only [pow_one, add_div, mul_div_assoc, mul_zero, zero_add, mul_one] using
      (h₁.const_mul r).add (p.S₁.const_mul p.l)
  have hf : Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 (p.l/2)) := by
    convert! next hd he h₂ using 1
    norm_num
  refine ⟨hf, ?_⟩
  have hg : ∀ t, HasDerivAt (fun u => f u-p.l*u^2/2) (r*f t+p.l*(p.S t-t)) t := by
    intro t
    convert! (hd t).sub (((hasDerivAt_pow 2 t).const_mul p.l).div_const 2) using 1
    ring
  have h₃ : Tendsto (fun t => (r*f t+p.l*(p.S t-t))/t^2) (𝓝[>] 0) (𝓝 (r*(p.l/2))) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (hf.const_mul r).add (p.S₂.const_mul p.l)
  convert! next hg (by simp [he]) h₃ using 1
  congr 1
  ring

theorem A₂ : Tendsto (fun t => p.A t/t^2) (𝓝[>] 0) (𝓝 (p.l/2)) ∧
    Tendsto (fun t => (p.A t-p.l*t^2/2)/t^3) (𝓝[>] 0) (𝓝 (p.l/12)) := by
  have h := p.denominators (r := 1/2) p.start.1 (fun t => by convert! p.dA t using 1; ring)
  rwa [show 1/2*p.l/6 = p.l/12 by ring] at h

theorem B₂ : Tendsto (fun t => p.B t/t^2) (𝓝[>] 0) (𝓝 (p.l/2)) ∧
    Tendsto (fun t => (p.B t-p.l*t^2/2)/t^3) (𝓝[>] 0) (𝓝 (-p.l/12)) := by
  have h := p.denominators (r := -1/2) p.start.2 (fun t => by convert! p.dB t using 1; ring)
  rwa [show -1/2*p.l/6 = -p.l/12 by ring] at h

theorem drop₃ : Tendsto (fun t => (p.A t-p.B t)/t^3) (𝓝[>] 0) (𝓝 (p.l/6)) := by
  have h := p.A₂.2.sub p.B₂.2
  rw [show p.l/12 - -p.l/12 = p.l/6 by ring] at h
  refine h.congr' (.of_forall fun t => ?_)
  ring

end Reference

namespace Reference

variable (p : Reference)

theorem F₀ : Tendsto (fun t => t^3*p.F t) (𝓝[>] 0) (𝓝 6) := by
  have he : Tendsto E (𝓝[>] 0) (𝓝 1) := by
    simpa [E] using (dE 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := p.lpos
  have h := (he.const_mul p.l).div p.drop₃ (by positivity)
  rw [show p.l*1/(p.l/6)=6 by field_simp] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [F, Pi.div_apply, div_div_eq_mul_div]
  ring

theorem zlim : Tendsto (fun t => p.z t/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  have hl := p.lpos
  have h := p.drop₃.div (p.A₂.1.add p.B₂.1) (by positivity)
  rw [show p.l/6/(p.l/2+p.l/2)=1/6 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have ha := p.apos ht'
  have hb := p.bpos ht'
  simp only [Pi.div_apply, z]
  field_simp

private theorem log_limit {f : ℝ → ℝ} {l : ℝ} (hf : ∀ t, 0 < t → 0 < f t)
    (h₂ : Tendsto (fun t => f t/t^2) (𝓝[>] 0) (𝓝 (p.l/2)))
    (h₃ : Tendsto (fun t => (f t-p.l*t^2/2)/t^3) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun t => p.l*p.S t/f t - 2/t) (𝓝[>] 0) (𝓝 (-4*l/p.l)) := by
  have hl := p.lpos
  have h := ((p.S₂.const_mul p.l).sub (h₃.const_mul 2)).div h₂ (by positivity)
  rw [show (p.l*0 - 2*l)/(p.l/2) = -4*l/p.l by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hp := hf _ ht'
  simp only [Pi.div_apply]
  field_simp
  ring

theorem columns : Tendsto (fun t => p.a t-2/t) (𝓝[>] 0) (𝓝 (1/6)) ∧
    Tendsto (fun t => p.h t-2/t) (𝓝[>] 0) (𝓝 (-(1/6))) := by
  have hl := p.lpos
  constructor
  · have h := (p.log_limit (fun _ ht => p.apos ht) p.A₂.1 p.A₂.2).const_add (1/2)
    rw [show 1/2 + -4*(p.l/12)/p.l = 1/6 by field_simp; ring] at h
    simpa only [a, add_sub_assoc] using h
  · have hh := (p.log_limit (fun _ ht => p.bpos ht) p.B₂.1 p.B₂.2).const_add (-1/2)
    rw [show -1/2 + -4*(-p.l/12)/p.l = -(1/6) by field_simp; ring] at hh
    simpa only [h, add_sub_assoc] using hh

theorem N₀ : Tendsto p.N (𝓝[>] 0) (𝓝 (1/3)) := by
  have hh := p.columns.1.sub p.columns.2
  rw [show (1/6:ℝ)-(-(1/6)) = 1/3 by norm_num] at hh
  refine hh.congr' (.of_forall fun t => ?_)
  unfold N
  ring

theorem σlim : Tendsto (fun t => p.σ t-1/t) (𝓝[>] 0) (𝓝 0) := by
  have hh := (p.columns.1.add p.columns.2).div_const 4
  rw [add_neg_cancel, zero_div] at hh
  refine hh.congr' (.of_forall fun t => ?_)
  unfold σ
  ring

/-- The affine constant-input solution of the singular response system. -/
def response (T : ℝ) : Response.Order.Curve T where
  z := p.z
  σ := p.σ
  input := fun _ => p.l
  zmem := fun _ ht => p.zmem ht.1
  zcont := fun _ ht => (p.zd ht.1).continuousAt.continuousWithinAt
  zd := fun _ ht => p.zd ht.1
  σd := fun _ ht => p.σd ht.1
  zlim := p.zlim
  σlim := p.σlim

theorem vdiff {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ p.v t :=
  (p.dB _).differentiableAt.div (p.dA _).differentiableAt (p.apos ht).ne'

def cut (T : ℝ) : Cut.CutPair T where
  u := p.v
  F := p.F
  a := p.a
  N := p.N
  uCont := fun _ ht => (p.vdiff ht.1).continuousAt.continuousWithinAt
  fCont := fun _ ht => (p.dF ht.1).continuousAt.continuousWithinAt
  aCont := fun _ ht => (p.da ht.1).continuousAt.continuousWithinAt
  speed := fun _ ht => p.speed ht.1
  pos := fun _ ht => p.fpos ht.1
  diff := fun _ ht => p.vdiff ht.1
  fEq := fun _ ht => p.dF ht.1
  aEq := fun _ ht => p.out_eq ht.1
  nCont := fun _ ht => (p.n_eq ht.1).continuousAt.continuousWithinAt
  nEq := fun _ ht => p.n_eq ht.1
  initial := by
    have hh := (p.N₀.add_const (1/3)).sub (((Visits.base_limit.pow 3).const_mul 3).mul p.F₀)
    rw [show (1/3:ℝ)+1/3-3*(1/3)^3*6 = 0 by norm_num] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    field_simp

end Reference


namespace Reference

variable (p : Reference)

private theorem linear_top {r : ℝ} (hr : 0 < r) : Tendsto (fun t : ℝ => r*t) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [eventually_ge_atTop (x/r)] with y hy
  linarith only [(div_le_iff₀ hr).mp hy]

private theorem invE : Tendsto (fun t => (E t)⁻¹) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (linear_top (by norm_num : (0:ℝ) < 1/2))
  refine h.congr' (.of_forall fun t => ?_)
  simp only [E, Function.comp_apply, exp_neg, show 1/2*t=t/2 by ring]

private theorem exp_gap {k : ℝ} (hk : k < 1/2) :
    Tendsto (fun t => exp (k*t)/E t) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (linear_top (sub_pos.mpr hk))
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply, E, ← exp_sub]
  congr 1
  ring

theorem C_top : Tendsto (fun t => p.C t/E t) atTop (𝓝 0) := by
  have h := ((exp_gap p.small).add (exp_gap (show -p.k < 1/2 by linarith only [p.nonneg]))).div_const 2
  rw [add_zero, zero_div] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [C, cosh_eq, neg_mul]
  ring

theorem S_top : Tendsto (fun t => p.S t/E t) atTop (𝓝 0) := by
  by_cases hk : p.k = 0
  · have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (linear_top (by norm_num : (0:ℝ) < 1/2))).const_mul 2
    rw [mul_zero] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [S, hk, if_true, E, Function.comp_apply, exp_neg, show 1/2*t=t/2 by ring]
    ring
  have h := ((exp_gap p.small).sub (exp_gap (show -p.k < 1/2 by linarith only [p.nonneg]))).div_const (2*p.k)
  rw [sub_zero, zero_div] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [S, ite_eq_right hk, sinh_eq, neg_mul]
  ring

theorem invS : Tendsto (fun t => (p.S t)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto p.S atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_ge_atTop x, eventually_gt_atTop (0:ℝ)] with t ht ht'
    refine ht.trans ?_
    unfold S
    split_ifs with hk
    · rfl
    · have h := p.nonneg.lt_of_ne' hk
      exact (le_div_iff₀ h).mpr ((mul_comm _ _).trans_le (self_lt_sinh_iff.mpr (mul_pos h ht')).le)
  exact tendsto_inv_atTop_zero.comp h

theorem ratio_top : Tendsto (fun t => p.C t/p.S t) atTop (𝓝 p.k) := by
  have h := ((p.invS.pow 2).add_const (p.k^2)).sqrt
  rw [zero_pow (by norm_num), zero_add, sqrt_sq p.nonneg] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hs := p.spos ht
  have hc : 0 < p.C t := cosh_pos _
  apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hc hs).le).mp
  rw [sq_sqrt (by positivity)]
  field_simp
  nlinarith only [p.relation t]

theorem A_top : Tendsto (fun t => p.A t/E t) atTop (𝓝 1) := by
  have h := (p.C_top.const_sub 1).sub (p.S_top.div_const 2)
  simp only [zero_div, sub_zero] at h
  refine h.congr' (.of_forall fun t => ?_)
  have := epos t
  unfold A
  field_simp

theorem B_top : Tendsto (fun t => p.B t/p.S t) atTop (𝓝 (1/2-p.k)) := by
  have hh := ((invE.mul p.invS).sub p.ratio_top).add_const (1/2)
  rw [show (0:ℝ)*0-p.k+1/2=1/2-p.k by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have := p.spos ht
  unfold B
  field_simp

theorem F_top : Tendsto p.F atTop (𝓝 p.l) := by
  have h : Tendsto (fun t => (p.A t-p.B t)/E t) atTop (𝓝 1) := by
    have hh := ((invE.pow 2).const_sub 1).sub p.S_top
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    have := epos t
    unfold A B
    field_simp
    ring
  have hf := (h.inv₀ one_ne_zero).const_mul p.l
  rw [inv_one, mul_one] at hf
  refine hf.congr' (.of_forall fun t => ?_)
  rw [inv_div, F, mul_div_assoc]

theorem N_top : Tendsto p.N atTop (𝓝 (1/2-p.k)) := by
  have hh := ((p.S_top.const_mul p.l).div p.A_top one_ne_zero).const_add (1/2)
  have hf := (((p.B_top.inv₀ (sub_pos.mpr p.small).ne').const_mul p.l).const_add (-1/2))
  have h := hh.sub hf
  have he : 1/2+p.l*0/1 - (-1/2+p.l*(1/2-p.k)⁻¹) = 1/2-p.k := by
    have hv := sub_pos.mpr p.small
    have hp : 0 < 1-2*p.k := by linarith
    unfold l
    field_simp
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have := epos t
  have := p.apos ht
  have := p.bpos ht
  simp only [Pi.div_apply, N, a, Reference.h, inv_div]
  field_simp

/-- All affine-limit hypotheses of the clock comparison are derived
from the explicit solution, including the zero-deficit limit. -/
theorem limit (T : ℝ) : Cut.AffineLimit (p.cut T) (p.k^2) where
  nonneg := sq_nonneg _
  nLimit := by rw [Real.sqrt_sq p.nonneg]; exact p.N_top
  fLimit := p.F_top
  speed := fun _ ht => p.speed ht
  pos := fun _ ht => p.fpos ht
  derivative := by
    intro t ht
    exact (p.cut (t+1)).derivative ⟨ht, by linarith⟩

end Reference


namespace Reference

def baseline : Reference := ⟨1/6, by norm_num, by norm_num⟩
def quarter : Reference := ⟨0, le_rfl, by norm_num⟩

theorem exp_triple (t : ℝ) : E t = exp (t/6)^3 := by
  rw [E, ← exp_nat_mul]
  congr 1
  ring

theorem base_square (t : ℝ) : Cut.base t = (exp (t/6)^2)⁻¹ := by
  rw [Cut.base, neg_div, exp_neg, ← exp_nat_mul]
  congr 2
  ring

theorem baseline_eq {t : ℝ} (ht : 0 < t) : baseline.v t = Cut.base t := by
  rw [v, div_eq_iff (baseline.apos ht).ne', base_square, B, A, exp_triple]
  simp only [C, S, baseline, ite_eq_right (by norm_num : (1/6:ℝ) ≠ 0), cosh_eq, sinh_eq, exp_neg,
    show 1/6*t = t/6 by ring]
  field_simp
  ring

theorem quarter_eq (t : ℝ) :
    quarter.A t*quarter.B t = Affine.den (t/2) ∧
    quarter.A t-quarter.B t = 2*(sinh (t/2)-t/2) := by
  simp only [A, B, C, S, E, quarter, zero_mul, exp_zero, if_true, Affine.den, sinh_eq, cosh_eq, exp_neg]
  constructor <;> field_simp <;> ring

theorem quarter_N {t : ℝ} (ht : 0 < t) :
    quarter.N t-1/3 = Affine.num (t/2)/(3*Affine.den (t/2)) := by
  obtain ⟨he, hd⟩ := quarter_eq t
  have ha := quarter.apos ht
  have hb := quarter.bpos ht
  have h : quarter.l*quarter.S t = t/4 := by simp [l, S, quarter]; ring
  unfold N a Reference.h
  rw [h, ← he]
  field_simp
  unfold Affine.num
  unfold Affine.den at he
  nlinarith only [congrArg (t * ·) hd, he]

theorem quarter_F {t : ℝ} (ht : 0 < t) :
    9/2*(1-Cut.base t)^3*quarter.F t = Affine.ratio (t/2) := by
  have h : (1-Cut.base t)^3*E t = 8*sinh (t/6)^3 := by
    rw [base_square, exp_triple, sinh_eq, exp_neg]
    field_simp
    ring
  have hl : quarter.l = 1/4 := by norm_num [quarter, l]
  have hp := sub_pos.mpr (self_lt_sinh_iff.mpr (half_pos ht))
  rw [F, hl, (quarter_eq t).2, Affine.ratio, show t/2/3 = t/6 by ring]
  have hden : 0 < 2*sinh (t/2) - t := by linarith only [hp]
  field_simp
  nlinarith only [h]

theorem clock_limit {u v : ℝ → ℝ}
    (hu : Tendsto (fun t => t^3*u t) (𝓝[>] 0) (𝓝 6))
    (hv : Tendsto (fun t => t^3*v t) (𝓝[>] 0) (𝓝 6)) : Tendsto (u/v) (𝓝[>] 0) (𝓝 1) := by
  have h := hu.div hv (by norm_num)
  rw [div_self (by norm_num : (6:ℝ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_mul_left _ _ (pow_ne_zero _ (ne_of_gt (show (0:ℝ) < t from ht)))

/-- Speed order is the reverse of imbalance order. -/
theorem input_test {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (h : (A-B)/(A+B) ≤ (C-D)/(C+D)) : D/C ≤ B/A := by
  rw [div_le_div_iff₀ (add_pos ha hb) (add_pos hc hd)] at h
  rw [div_le_div_iff₀ hc ha]
  nlinarith only [h]

theorem input_order (a b : Reference) (h : a.l ≤ b.l) {t : ℝ} (ht : 0 < t) :
    b.v t ≤ a.v t := by
  have hh := (a.response (t+1)).forward (b.response (t+1)) le_rfl ⟨ht, by linarith⟩
    (by simp) (fun _ _ => h)
  exact input_test (a.apos ht) (a.bpos ht) (b.apos ht) (b.bpos ht) hh.1

theorem factor_order (a b : Reference) (h : a.l ≤ b.l) {t : ℝ} (ht : 0 < t) :
    a.F t ≤ b.F t :=
  (a.cut t).toClock.order (b.cut t).toClock (clock_limit a.F₀ b.F₀) ⟨ht, le_rfl⟩
    (fun _ hx => a.input_order b h hx.1)

theorem speed_bound (a : Reference) (h : 2/9 ≤ a.l) {t : ℝ} (ht : 0 < t) :
    a.v t ≤ Cut.base t := by
  rw [← baseline_eq ht]
  exact baseline.input_order a (by norm_num [baseline, l] at h ⊢; exact h) ht

end Reference


namespace Reference

def ofDeficit (δ : ℝ) (h : δ < 1/4) : Reference where
  k := sqrt δ
  nonneg := sqrt_nonneg _
  small := by
    rcases le_total δ 0 with hn | hp
    · rw [sqrt_eq_zero_of_nonpos hn]; norm_num
    · nlinarith only [sq_sqrt hp, h]

theorem exact_slope {δ : ℝ} (h : δ < 1/4) (hp : 0 ≤ δ) :
    (ofDeficit δ h).l = 1/4-δ := by rw [l, ofDeficit, sq_sqrt hp]

theorem exact_limit {δ : ℝ} (h : δ < 1/4) (hp : 0 ≤ δ) (T : ℝ) :
    Cut.AffineLimit ((ofDeficit δ h).cut T) δ := by
  have he := (ofDeficit δ h).limit T
  have hs : (ofDeficit δ h).k^2 = δ := sq_sqrt hp
  rwa [hs] at he

def short (p : Reference) (hp : 2/9 ≤ p.l) (T : ℝ) : Affine.QuarterFlight (p.cut T) where
  ref := quarter.cut T
  limit := by simpa only [quarter, zero_pow (by norm_num : 2 ≠ 0)] using quarter.limit T
  nFormula := fun _ h => quarter_N h
  fFormula := fun _ h => quarter_F h
  initial := clock_limit p.F₀ quarter.F₀
  order := by
    intro t ht
    have h : p.l ≤ quarter.l := by simp [l, quarter, sq_nonneg]
    exact ⟨p.input_order quarter h ht.1, p.speed_bound hp ht.1⟩

end Reference

namespace Visits

variable {tE tiEE teEE T : ℝ} {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  (a : Visits i T)

theorem below_input (b : Reference) (hi : ∀ t ∈ Ioo 0 T, a.input t ≤ b.l)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : b.v t ≤ a.u t := by
  have hh := a.response.forward (b.response T) le_rfl ht (by simp)
    (fun s hs => hi s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  exact Reference.input_test hp hn (b.apos ht.1) (b.bpos ht.1) hh.1

theorem above_input (b : Reference) (hi : ∀ t ∈ Ioo 0 T, b.l ≤ a.input t)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : a.u t ≤ b.v t := by
  have hh := (b.response T).forward a.response le_rfl ht (by simp)
    (fun s hs => hi s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  exact Reference.input_test (b.apos ht.1) (b.bpos ht.1) hp hn hh.1

/-- The star comparison has affine deficit `1/128`. -/
def star_estimate (hi : ∀ t ∈ Ioo 0 T, a.input t ≤ 31/128) : Cut.StarBound a.moving := by
  have hc : (1/128:ℝ) < 1/4 := by norm_num
  let q := Reference.ofDeficit (1/128) hc
  have hq : q.l = 31/128 := by
    rw [Reference.exact_slope hc (by norm_num)]
    norm_num
  exact ⟨q.cut T, Reference.exact_limit hc (by norm_num) T, Reference.clock_limit a.F_limit q.F₀,
    by simpa only [sub_self] using! q.N₀.sub a.N_limit, fun _ ht => q.n_eq ht,
    fun _ ht => q.speed_bound (by rw [hq]; norm_num) ht,
    fun _ ht => a.below_input q (fun x hx => (hi x hx).trans_eq hq.symm) ht⟩

end Visits


/-- All moving affine comparisons follow from exterior curvature and
the interior slope lower bound in the small-deficit case of Lemma 15.14. -/
def Visits.affine {tE tiEE teEE : ℝ} {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
    (a : Visits i e.C.t) (b : Visits e e.C.t)
    (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ e.Z r) (hd : 1/128 ≤ e.δ) (hu : e.δ < 1/36)
    (c : ExteriorArc e.C.τ e.δ) (hc : ContinuousOn b.Y (Icc 0 e.C.τ))
    (hzero : b.Y 0 = 0) (hW : ∀ s ∈ Ioo 0 e.C.τ, 0 ≤ b.W (b.Y s))
    (hslope : ∀ s ∈ Ioo 0 e.C.τ, e.C.a s = deriv c.V (b.Y s/b.Y e.C.τ))
    (hin : 8 < e.C.t → e.δ < 9/1000 → ∀ t ∈ Ioo 0 e.C.t, 1/4-2*e.δ ≤ a.input t) :
    AffineEstimates a b := by
  have hp : 0 ≤ e.δ := by linarith only [hd]
  have hδ : e.δ < 1/4 := by linarith only [hu]
  let q := Reference.ofDeficit e.δ hδ
  have hq : q.l = 1/4-e.δ := Reference.exact_slope hδ hp
  have hq' : 2/9 ≤ q.l := by rw [hq]; linarith only [hu]
  have hout : ∀ t ∈ Ioo 0 e.C.t, b.input t ≤ q.l := by
    intro t ht
    rw [hq, SingularFlight.δ, sub_sub_cancel]
    exact Visits.slope_max ext (b.out_mem ht)
  have hstar : ∀ t ∈ Ioo 0 e.C.t, b.input t ≤ 31/128 :=
    fun t ht => Visits.cap ext hd _ (b.out_mem ht)
  have hs := b.slope_of_arc c hc hzero hW hslope ext hp
  refine ⟨b.star_estimate hstar, q.cut e.C.t, Reference.exact_limit hδ hp _,
    Reference.clock_limit b.F_limit q.F₀, fun _ ht => b.below_input q hout ht,
    fun _ => hs.1, fun ht => (q.short hq' e.C.t).estimate e.C.t_pos ht,
    fun ht => hs.2 ht.le, ?_⟩
  intro hlong hsmall
  have hp' : 0 ≤ 2*e.δ := by linarith
  have hδ' : 2*e.δ < 1/4 := by linarith
  let r := Reference.ofDeficit (2*e.δ) hδ'
  have hr : r.l = 1/4-2*e.δ := Reference.exact_slope hδ' hp'
  have hle : r.l ≤ q.l := by linarith only [hq, hr, hp]
  have hr' : 2/9 ≤ r.l := by rw [hr]; linarith only [hsmall]
  refine ⟨r.cut e.C.t, Reference.exact_limit hδ' hp' _, Reference.clock_limit r.F₀ a.F_limit,
    fun t ht => ⟨r.input_order q hle ht, r.speed_bound hr' ht, r.factor_order q hle ht⟩, ?_⟩
  intro t ht
  exact a.above_input r (fun x hx => hr.trans_le (hin hlong hsmall x hx)) ht


/-- The two cubic bounds of Lemma 14.1 at the exterior turn and
along the interior cuts. -/
structure ProjectedSlopes {tE tiEE teEE : ℝ} {i : SingularFlight tE tiEE}
    (e : SingularFlight tE teEE) (a : Visits i e.C.t) where
  D : ℝ
  σ : ℝ
  j : ℝ
  w : ℝ
  B : ℝ
  domain : ProjectedDomain D σ j w
  positive : 0 < B
  reference : e.C.a e.C.τ ≤ refSlope D σ j w
  exterior : B*(j*(1-w))^2*(D-j-j*(1-w)) ≤ gamma (2*D+5*σ) - e.C.a e.C.τ
  interior : ∀ t ∈ Ioo 0 e.C.t, ∃ z : ℝ, 0 ≤ z ∧ gamma (2*D+5*σ) - a.input t ≤ B*z^2*(D-j-z)

namespace ProjectedSlopes

variable {tE tiEE teEE : ℝ} {i : SingularFlight tE tiEE} {e : SingularFlight tE teEE}
  {a : Visits i e.C.t} (p : ProjectedSlopes e a)

include p

theorem lower : 1/128 ≤ e.δ := by
  unfold SingularFlight.δ
  linarith only [p.reference, refSlope_margin p.domain]

theorem small (h : e.δ < 9/1000) {t : ℝ} (ht : t ∈ Ioo 0 e.C.t) : 1/4-2*e.δ ≤ a.input t := by
  let P := 2*p.D+5*p.σ
  have hp : 0 < P := by
    unfold P
    rcases p.domain.side with ⟨hs, hD, _⟩ | ⟨hs, hD, _⟩ <;> rw [hs] <;> linarith only [hD]
  have hi : 1/4+(1-p.w)^2*(p.D+p.σ-2*p.j)*(p.D-(2-p.w)*p.j) ≤ P^2 * e.δ := by
    have he : P^2*(1/4-refSlope p.D p.σ p.j p.w) =
        1/4+(1-p.w)^2*(p.D+p.σ-2*p.j)*(p.D-(2-p.w)*p.j) := by
      unfold refSlope gamma
      rw [← show P = 2*p.D+5*p.σ from rfl]
      field_simp
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left p.reference _) (sq_nonneg _)
  obtain ⟨z, hz, hu⟩ := p.interior _ ht
  have hh := small_deficit p.domain h p.positive hz hi
    (by simpa only [SingularFlight.δ, sub_sub_cancel] using p.exterior) hu
  linarith only [hh]

end ProjectedSlopes

/-- High-slope comparison inputs after eliminating the affine
estimates. The two remaining interior speed and stationary-point
conditions correspond to Lemmas 14.8 and 15.16. The sampled heights
must use the same exterior force as the chord estimate. -/
structure ProjectedPair (d3 : ℝ) extends VisitData d3 where
  slopes : ProjectedSlopes e vI
  sampled : ∀ s ∈ Ioo 0 e.C.τ, e.C.a s = deriv roots.arc.V (vE.Y s/vE.Y e.C.τ)
  decrease : e.J (1/2) < i.J (1/2) → ∀ t ∈ Ioo 0 e.C.t, deriv vI.u t ≤ 0
  stop : e.J (1/2) < i.J (1/2) → 1/2 ≤ (roots.leg (-1) (Or.inl rfl)).stop

def ProjectedPair.visits {d3 : ℝ} (p : ProjectedPair d3) : VisitComparison d3 where
  toVisitData := p.toVisitData
  lower := p.slopes.lower
  early := by
    intro hturn
    have hdec := p.decrease hturn
    refine ⟨hdec, ?_, p.stop hturn⟩
    obtain ⟨sw, _⟩ := p.vI.orderSwitch p.vE p.ordered
    have h := p.vI.early p.vE sw p.launch p.finish hturn p.roots.exterior p.slopes.lower hdec
    have hc : ContinuousOn p.vE.Y (Icc 0 p.e.C.τ) := p.sectionHeight.symm ▸ p.outer.heightCont
    have h₀ : p.vE.Y 0 = 0 := p.sectionHeight.symm ▸ p.outer.heightStart
    have hw : ∀ s ∈ Ioo 0 p.e.C.τ, 0 ≤ p.vE.W (p.vE.Y s) := by
      intro s hs
      rw [p.sectionHeight, p.sectionForce, ← p.inForce]
      have hm := p.outer.rising
      have hh := p.e.C.turn.1
      have hlo := hm ⟨le_rfl, hh.le⟩ (Ioo_subset_Icc_self hs) hs.1
      have hhi := hm (Ioo_subset_Icc_self hs) ⟨hh.le, le_rfl⟩ hs.2
      rw [p.outer.heightStart] at hlo
      rw [p.outer.heightTurn, ← p.inHeight] at hhi
      exact (p.incoming.positive _ ⟨hlo, hhi.le⟩).le
    exact ⟨p.vI.affine p.vE p.roots.exterior p.slopes.lower h.2.1 p.roots.arc hc h₀ hw p.sampled
      (fun _ hsmall _ hx => p.slopes.small hsmall hx)⟩

/-- Conditional Theorem 15.18. -/
theorem ProjectedPair.sign {d3 : ℝ} (p : ProjectedPair d3) : d3 < 0 := p.visits.sign

end FourCycles.Jacobi
