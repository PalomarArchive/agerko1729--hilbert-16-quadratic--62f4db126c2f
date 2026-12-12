module

public import FourCycles.JacobiClocks
public import FourCycles.ResponseOrder

@[expose] public section

/-!
# Exterior column bounds for the early switch (Lemmas 15.9–15.11)

The change of the speed imbalance gives a direct bound for the time
to the exterior turn. Positive potentials and the ordered heights
on the two legs control the conjugated Jacobi columns.
-/

noncomputable section

namespace FourCycles.Jacobi

open Set Filter
open scoped Topology

variable {tE tiEE teEE T : ℝ}

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

/-- The rate of change of the logarithm of the speed ratio. -/
def m (t : ℝ) := 1-a.W (a.Y (a.s t))*(a.p t-a.n t)/(a.p t*a.n t)

theorem speed_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.u (-a.m t * a.u t) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! a.u_deriv ht using 1
  simp only [m, u, Pi.div_apply]
  field_simp
  ring

theorem z_mem {t : ℝ} (ht : t ∈ Ioc 0 T) : a.z t ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hp, hn⟩ := a.positive ht
  exact ⟨div_pos (sub_pos.mpr (a.inequality ht)) (add_pos hp hn),
    (div_lt_one (add_pos hp hn)).mpr (by linarith only [hn])⟩

theorem z_zero : a.z 0 = 0 := by simp [z, p, n, r, a.turn, turn_speed]

theorem z_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.z ((1-a.z t^2)*a.m t/2) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! ((a.speeds ht).1.sub (a.speeds ht).2).div (a.total_deriv ht) (add_pos hp hn).ne' using 1
  simp only [m, z, Pi.sub_apply, L, Pi.add_apply]
  field_simp
  ring

theorem m_deriv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.m (((4*i.C.a (a.s t)-1+a.m t^2)*a.z t^2+(1-a.m t)*(1-3*a.m t))/(4*a.z t)) t := by
  have h := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive h
  have hv := sub_pos.mpr (a.inequality h)
  obtain ⟨hp', hn'⟩ := a.speeds ht
  have hw := (a.force_deriv (a.out_mem ht)).comp t (a.times ht).1
  convert! (((hw.mul (hp'.sub hn')).div (hp'.mul hn') (mul_pos hp hn).ne').const_sub 1) using 1
  simp only [m, z, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, show i.vel (a.s t) = a.p t from rfl]
  field_simp
  ring

theorem m_limit : Tendsto a.m (𝓝[>] 0) (𝓝 (1/3)) := by
  have hw := a.force_pos
  have h := ((a.W_limit.mul a.speed_gap).div (a.speeds_limit.1.mul a.speeds_limit.2)
    (by positivity)).const_sub 1
  rw [show 1-a.W₀*(a.W₀/6)/(a.W₀/2*(a.W₀/2)) = 1/3 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  simp only [m, Pi.div_apply]
  field_simp

theorem z_limit : Tendsto a.z (𝓝[>] 0) (𝓝 0) := by
  have h := (a.speeds_limit.1.sub a.speeds_limit.2).div a.total_limit a.force_pos.ne'
  rw [sub_self, zero_div] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  simp only [L, z, Pi.add_apply, Pi.div_apply]
  field_simp

theorem z_cont : ContinuousOn a.z (Icc 0 T) := by
  have h : ContinuousOn a.z (Ioc 0 T) :=
    ((a.p_cont.sub a.n_cont).mono Ioc_subset_Icc_self).div ((a.p_cont.add a.n_cont).mono Ioc_subset_Icc_self)
      (fun _ ht => (add_pos (a.positive ht).1 (a.positive ht).2).ne')
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hl
  · have h₀ : ContinuousWithinAt a.z (Ioi 0) 0 := by
      change Tendsto a.z _ (𝓝 (a.z 0)); rw [a.z_zero]; exact a.z_limit
    exact h₀.insert.mono (fun _ hu => hu.1.eq_or_lt.imp_left Eq.symm)
  · exact (h t ⟨hl, ht.2⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hl)] with u hu hv
      exact ⟨hv, hu.2⟩)

end Visits


/-- A downward-pointing derivative at a proposed first crossing
keeps the function strictly below the barrier. -/
theorem stays_below {B l : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioo 0 T)) (hlim : Tendsto f (𝓝[>] 0) (𝓝 l))
    (hinit : l < B) (hd : ∀ t ∈ Ioo 0 T, f t = B → deriv f t < 0) :
    ∀ t ∈ Ioo 0 T, f t < B := by
  intro t ht
  by_contra! hn
  obtain ⟨u, hu, hv⟩ := ((hlim.eventually (eventually_lt_nhds hinit)).and (Ioo_mem_nhdsGT ht.1)).exists
  have hsub : Icc u t ⊆ Ioo 0 T := fun _ hx => ⟨hv.1.trans_le hx.1, hx.2.trans_lt ht.2⟩
  let S := Icc u t ∩ f ⁻¹' Ici B
  have hs : IsCompact S := (hc.mono hsub).upperSemicontinuousOn.isCompact_inter_preimage_Ici isCompact_Icc B
  obtain ⟨z, hz, hmin⟩ := hs.exists_isLeast (show S.Nonempty from ⟨t, ⟨hv.2.le, le_rfl⟩, hn⟩)
  have hl : u < z := hz.1.1.lt_of_ne (by rintro rfl; exact hu.not_ge hz.2)
  have he : f z = B := by
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hl.le
      ((hc.mono hsub).mono (Icc_subset_Icc_right hz.1.2)) ⟨hu.le, hz.2⟩
    have h := hmin ⟨⟨hq.1, hq.2.trans hz.1.2⟩, he.ge⟩
    rwa [le_antisymm hq.2 h] at he
  obtain ⟨q, hq, hr⟩ := ((falls (hd z (hsub hz.1) he)).and (Ioo_mem_nhdsLT hl)).exists
  exact hr.2.not_ge (hmin ⟨⟨hr.1.le, hr.2.le.trans hz.1.2⟩, he.ge.trans hq.le⟩)

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

/-- The imbalance barrier for short flights. -/
theorem m_half (h : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1/4) : ∀ t ∈ Ioo 0 T, a.m t < 1/2 := by
  apply stays_below (fun _ ht => (a.m_deriv ht).continuousAt.continuousWithinAt)
    a.m_limit (by norm_num)
  intro t ht he
  have hz := a.z_mem (Ioo_subset_Ioc_self ht)
  have hh := h _ (a.out _ ht)
  rw [(a.m_deriv ht).deriv, he]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (by norm_num) hz.1)
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (a.z t)),
    pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2 ≠ 0)]

theorem times_z {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt a.s ((a.z t-1)/2) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! (a.times ht).1 using 1
  unfold z
  field_simp
  ring

/-- Direct comparison of the derivatives avoids a hyperbolic tangent bound. -/
theorem outgoing_time (h : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1/4)
    {t : ℝ} (ht : t ∈ Ioc 0 T) : a.z t < i.C.τ-a.s t := by
  have hm : StrictAntiOn (a.s+a.z) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (a.cont.add a.z_cont)
    rw [interior_Icc]
    intro x hx
    have hz := a.z_mem (Ioo_subset_Ioc_self hx)
    change deriv (a.s+a.z) x < 0
    rw [((a.times_z hx).add (a.z_deriv hx)).deriv]
    nlinarith only [mul_lt_mul_of_pos_left (a.m_half h _ hx)
      (sub_pos.mpr (pow_lt_one₀ hz.1.le hz.2 (by norm_num : 2 ≠ 0))), sq_nonneg (1-a.z x)]
  have hh := hm ⟨le_rfl, a.duration_pos.le⟩ (Ioc_subset_Icc_self ht) ht.1
  simp only [Pi.add_apply, a.turn, a.z_zero] at hh
  linarith only [hh]

/-- The returning visit is farther from the turn than the outgoing one. -/
theorem shorter {t : ℝ} (ht : t ∈ Ioc 0 T) : 2*i.C.τ - a.s t < a.r t := by
  have hm : StrictMonoOn (a.s+a.r) (Icc 0 T) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (a.cont.add a.r_cont)
    rw [interior_Icc]
    intro x hx
    change 0 < deriv (a.s+a.r) x
    have hr : HasDerivAt a.r ((a.z x-1)/2+1) x := (a.times_z hx).add (hasDerivAt_id x)
    rw [((a.times_z hx).add hr).deriv]
    linarith only [(a.z_mem (Ioo_subset_Ioc_self hx)).1]
  have hh := hm ⟨le_rfl, a.duration_pos.le⟩ (Ioc_subset_Icc_self ht) ht.1
  simp only [Pi.add_apply, r, a.turn, add_zero] at hh
  unfold r
  linarith only [hh]

end Visits


/-- Conjugating out the unit damping changes the potential to `1/4-W'`. -/
structure Conjugate (C : Columns) where
  X : ℝ → ℝ
  D : ℝ → ℝ
  cont : ContinuousOn X (Icc 0 C.t)
  first : ∀ s ∈ Ioo 0 C.t, HasDerivAt X (D s) s
  second : ∀ s ∈ Ioo 0 C.t, HasDerivAt D ((1/4-C.a s)*X s) s

namespace Conjugate

variable {C : Columns}

def φ (C : Columns) (s : ℝ) := Real.exp ((s-C.τ)/2)

theorem factor_deriv (s : ℝ) : HasDerivAt (φ C) (φ C s/2) s := by
  convert! (((hasDerivAt_id s).sub_const C.τ).div_const 2).exp using 1
  simp only [φ, id_eq]
  ring

def column (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 C.t))
    (hd : ∀ s ∈ Ioo 0 C.t, DifferentiableAt ℝ f s)
    (he : ∀ s ∈ Ioo 0 C.t, HasDerivAt (deriv f) (-deriv f s - C.a s*f s) s) : Conjugate C where
  X := φ C * f
  D := fun s => φ C s*(deriv f s + f s/2)
  cont := (show Continuous (φ C) by unfold φ; fun_prop).continuousOn.mul hc
  first := by
    intro s hs
    convert! (factor_deriv s).mul (hd s hs).hasDerivAt using 1
    ring
  second := by
    intro s hs
    convert! (factor_deriv s).mul ((he s hs).add ((hd s hs).hasDerivAt.div_const 2)) using 1
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

def U (C : Columns) := column C.U C.uCont C.uDiff C.uEq
def V (C : Columns) := column C.V C.vCont C.vDiff C.vEq

def sub (a b : Conjugate C) : Conjugate C where
  X := a.X-b.X
  D := a.D-b.D
  cont := a.cont.sub b.cont
  first := fun s hs => (a.first s hs).sub (b.first s hs)
  second := by
    intro s hs
    convert! (a.second s hs).sub (b.second s hs) using 1
    simp only [Pi.sub_apply]
    ring

def v (C : Columns) := (U C).sub (V C)

theorem value_v (s : ℝ) : (v C).X s = φ C s*(C.U s-C.V s) := by
  simp only [v, U, V, sub, column, Pi.sub_apply, Pi.mul_apply, mul_sub]

theorem posU {s : ℝ} (hs : s ∈ Ioo 0 C.t) : 0 < (U C).X s :=
  mul_pos (Real.exp_pos _) (C.columns_pos hs).1

theorem posV {s : ℝ} (hs : s ∈ Ioo 0 C.t) : 0 < (V C).X s :=
  mul_pos (Real.exp_pos _) (C.columns_pos hs).2

theorem turn_values : (U C).X C.τ = C.U C.τ ∧ (V C).X C.τ = C.U C.τ ∧ (v C).X C.τ = 0 := by
  simp [U, V, v, sub, column, φ, C.atTurn]

theorem endpoint_values : (U C).X C.t = 0 ∧ (V C).X 0 = 0 := by
  simp [U, V, column, C.finish, C.launch]

/-- Nonnegative potential and column imply the outgoing tangent bound. -/
theorem tangent (c : Conjugate C) (hv : ∀ x ∈ Ioo 0 C.τ, 0 ≤ c.X x)
    (hs : ∀ x ∈ Ioo 0 C.τ, C.a x ≤ 1/4) : c.X C.τ - c.X 0 ≤ C.τ*c.D C.τ := by
  have hsub : Ioc (0:ℝ) C.τ ⊆ Ioo 0 C.t := fun x hx => ⟨hx.1, hx.2.trans_lt C.turn.2⟩
  have hm : MonotoneOn c.D (Ioc 0 C.τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun _ hx => (c.second _ (hsub hx)).continuousAt.continuousWithinAt)
      (fun _ hx => (c.second _ (hsub (interior_subset hx))).differentiableAt.differentiableWithinAt)
    rw [interior_Ioc]
    intro x hx
    rw [(c.second _ (hsub (Ioo_subset_Ioc_self hx))).deriv]
    exact mul_nonneg (sub_nonneg.mpr (hs _ hx)) (hv _ hx)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ _ C.turn.1
    (c.cont.mono (Icc_subset_Icc_right C.turn.2.le))
    (fun _ hx => c.first _ (hsub (Ioo_subset_Ioc_self hx)))
  have hh := hm (Ioo_subset_Ioc_self hx) ⟨C.turn.1, le_rfl⟩ hx.2.le
  rw [he, sub_zero, div_le_iff₀ C.turn.1] at hh
  linarith only [hh]

end Conjugate

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

theorem turn_derivs :
    (Conjugate.U i.C).D i.C.τ = -i.hTurn*i.C.U i.C.τ ∧
    (Conjugate.V i.C).D i.C.τ = i.aTurn*i.C.U i.C.τ ∧
    (Conjugate.v i.C).D i.C.τ = -a.W₀ := by
  have hp : 0 < 4*i.J (1/2) := mul_pos (by norm_num) (i.rate.pos (by norm_num))
  obtain ⟨_, hU, hV', hU'⟩ := a.at_turn
  rw [← hU] at hV' hU'
  have hu : (Conjugate.U i.C).D i.C.τ = -i.hTurn*i.C.U i.C.τ := by
    simp only [Conjugate.U, Conjugate.column, Conjugate.φ, sub_self, zero_div, Real.exp_zero, one_mul]
    apply mul_left_cancel₀ hp.ne'
    linear_combination hU'
  have hv : (Conjugate.V i.C).D i.C.τ = i.aTurn*i.C.U i.C.τ := by
    simp only [Conjugate.V, Conjugate.column, Conjugate.φ, sub_self, zero_div, Real.exp_zero, one_mul]
    rw [← i.C.atTurn]
    apply mul_left_cancel₀ hp.ne'
    linear_combination hV'
  refine ⟨hu, hv, ?_⟩
  simp only [Conjugate.v, Conjugate.sub, Pi.sub_apply, hu, hv, ← hU, SingularFlight.hTurn, SingularFlight.aTurn]
  ring

/-- Tangency for both the outgoing Jacobi column and velocity. -/
theorem lower_bounds (hs : ∀ x ∈ Ioo 0 i.C.τ, i.C.a x ≤ 1/4) :
    1 ≤ i.C.τ*i.aTurn ∧ i.C.τ*a.W₀ ≤ (Conjugate.v i.C).X 0 := by
  obtain ⟨_, hv, hw⟩ := a.turn_derivs
  obtain ⟨_, hV, hvel⟩ := Conjugate.turn_values (C := i.C)
  have h₁ := (Conjugate.V i.C).tangent
    (fun _ hx => (Conjugate.posV ⟨hx.1, hx.2.trans i.C.turn.2⟩).le) hs
  have h₂ := (Conjugate.v i.C).tangent (fun _ hx => by
    rw [Conjugate.value_v]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (i.C.outgoing _ ⟨hx.1.le, hx.2⟩).le)) hs
  rw [hv, hV, (Conjugate.endpoint_values (C := i.C)).2, sub_zero] at h₁
  rw [hw, hvel] at h₂
  constructor
  · exact le_of_mul_le_mul_right (by linarith only [h₁]) (i.C.columns_pos i.C.turn).1
  · linarith only [h₂]

end Visits

namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

theorem endpoint_identity :
    a.F T*(1-a.u T)^2*(Conjugate.v i.C).X 0 ^2 = a.W₀^2 * a.z T := by
  have he : Conjugate.φ i.C 0 ^2 = Real.exp (-i.C.τ) := by
    rw [Conjugate.φ, ← Real.exp_nat_mul]
    congr 1
    ring
  have ht : T ∈ Ioc 0 T := ⟨a.duration_pos, le_rfl⟩
  obtain ⟨hp, hn⟩ := a.positive ht
  have hd : 0 < a.p T^2 - a.n T^2 := a.loss ht
  rw [Conjugate.value_v, i.C.launch, sub_zero, ← a.ends.1, mul_pow, he, a.force_sq]
  simp only [F, a.launch, neg_zero, Real.exp_zero, mul_one, drop, Pi.sub_apply, Pi.pow_apply, z, u, Pi.div_apply]
  field_simp
  ring

/-- The exterior endpoint bound in Lemma 15.11. -/
theorem endpoint_bound (hs : ∀ s ∈ Ioo 0 i.C.τ, i.C.a s ≤ 1/4) :
    a.F T * Cut.χ (a.u T) < a.A T := by
  obtain ⟨hA, hv⟩ := a.lower_bounds hs
  have hτ := i.C.turn.1
  have ht : T ∈ Ioc 0 T := ⟨a.duration_pos, le_rfl⟩
  have hz := a.outgoing_time hs ht
  rw [a.launch, sub_zero] at hz
  have h₁ := pow_le_pow_left₀ (mul_pos hτ a.force_pos).le hv 2
  have hh : 0 ≤ a.F T*(1-a.u T)^2 := mul_nonneg (a.F_pos ht).le (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hh
  rw [a.endpoint_identity] at h₂
  have h₃ : a.F T*(1-a.u T)^2*i.C.τ < 1 := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hτ (sq_pos_of_pos a.force_pos)).le
    nlinarith only [h₂, mul_lt_mul_of_pos_left hz (sq_pos_of_pos a.force_pos)]
  have h₄ : a.F T * Cut.χ (a.u T) ≤ a.F T*(1-a.u T)^2 := by
    unfold Cut.χ
    rw [← mul_assoc]
    exact mul_le_of_le_one_right hh (by linarith only [(a.ratio_mem ht).1])
  rw [a.terminal.1]
  exact h₄.trans_lt (lt_of_mul_lt_mul_right (by nlinarith only [h₃, hA]) hτ.le)

end Visits


namespace Conjugate

variable {C : Columns}

/-- A positive solution with a zero at the right endpoint must
decay faster at the turn than the pure exponential with rate `k`. -/
theorem comparison (c : Conjugate C) {k : ℝ}
    (hp : ∀ x ∈ Ioo 0 C.t, 0 < c.X x) (hend : c.X C.t = 0)
    (hs : ∀ x ∈ Ioo C.τ C.t, k^2 ≤ 1/4-C.a x) : c.D C.τ + k*c.X C.τ < 0 := by
  let f := fun x => Real.exp (k*x) * c.X x
  let g := fun x => Real.exp (-k*x) * (c.D x + k*c.X x)
  have hi : Ico C.τ C.t ⊆ Ioo 0 C.t := fun _ hx => ⟨C.turn.1.trans_le hx.1, hx.2⟩
  have hf : ∀ x ∈ Ioo 0 C.t, HasDerivAt f (Real.exp (k*x)*(c.D x + k*c.X x)) x := by
    intro x hx
    convert! (((hasDerivAt_id x).const_mul k).exp).mul (c.first x hx) using 1
    simp only [id_eq]
    ring
  have hg : ∀ x ∈ Ioo 0 C.t, HasDerivAt g (Real.exp (-k*x)*c.X x*(1/4-C.a x-k^2)) x := by
    intro x hx
    convert! (((hasDerivAt_id x).const_mul (-k)).exp).mul
      ((c.second x hx).add ((c.first x hx).const_mul k)) using 1
    simp only [id_eq, Pi.add_apply]
    ring
  have hm : MonotoneOn g (Ico C.τ C.t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun x hx => (hg _ (hi hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hg _ (hi (interior_subset hx))).differentiableAt.differentiableWithinAt)
    rw [interior_Ico]
    intro x hx
    have hv := hi (Ioo_subset_Ico_self hx)
    rw [(hg x hv).deriv]
    exact mul_nonneg (mul_pos (Real.exp_pos _) (hp _ hv)).le (sub_nonneg.mpr (hs _ hx))
  have hc : ContinuousOn f (Icc C.τ C.t) :=
    (continuousOn_const.mul continuousOn_id).rexp.mul (c.cont.mono (Icc_subset_Icc_left C.turn.1.le))
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope _ _ C.turn.2 hc
    (fun x hx => hf x (hi (Ioo_subset_Ico_self hx)))
  have hneg : c.D x + k*c.X x < 0 := by
    apply neg_of_mul_neg_right _ (Real.exp_pos (k*x)).le
    rw [he]
    apply div_neg_of_neg_of_pos _ (sub_pos.mpr C.turn.2)
    simp only [f, hend, mul_zero, zero_sub, neg_neg_iff_pos]
    exact mul_pos (Real.exp_pos _) (hp _ C.turn)
  have h₀ : g C.τ < 0 :=
    (hm ⟨le_rfl, C.turn.2⟩ (Ioo_subset_Ico_self hx) hx.1.le).trans_lt
      (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
  exact neg_of_mul_neg_right h₀ (Real.exp_pos _).le

end Conjugate

/-- Exterior turning margin from the projected slope cap. -/
theorem Visits.incoming_bound {i : SingularFlight tE tiEE} (a : Visits i T)
    (h : ∀ s ∈ Ioo i.C.τ i.C.t, i.C.a s ≤ 31/128) : Real.sqrt (1/128) < i.hTurn := by
  have hs : ∀ s ∈ Ioo i.C.τ i.C.t, Real.sqrt (1/128)^2 ≤ 1/4-i.C.a s := by
    intro s ht
    rw [Real.sq_sqrt (by norm_num)]
    linarith only [h s ht]
  have hh := (Conjugate.U i.C).comparison (fun _ hx => Conjugate.posU hx)
    (Conjugate.endpoint_values (C := i.C)).1 hs
  rw [a.turn_derivs.1, (Conjugate.turn_values (C := i.C)).1] at hh
  exact lt_of_mul_lt_mul_right (by linarith only [hh]) (i.C.columns_pos i.C.turn).1.le


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)
  (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r)

theorem slope_equal {t : ℝ} (ht : t ∈ Ioo 0 T) : i.C.a (a.s t) = i.C.a (a.r t) := by
  have he : (a.W ∘ a.Y) ∘ a.s =ᶠ[𝓝 t] (a.W ∘ a.Y) ∘ a.r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact congrArg a.W (a.meet x hx)
  have h := ((a.force_deriv (a.out_mem ht)).comp t (a.times ht).1).unique
    (((a.force_deriv (a.back_mem ht)).comp t (a.times ht).2).congr_of_eventuallyEq he)
  rw [show i.vel (a.s t) = a.p t from rfl, show i.vel (a.r t) = -a.n t by simp [n]] at h
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  field_simp at h
  linarith only [h]

include ext in
theorem curvature_sign {s : ℝ} (hs : s ∈ Ioo 0 i.C.t) : 0 ≤ i.b s := by
  have hm : i.C.r s ∈ Ioo (0:ℝ) 1 := by rw [← i.C.r_image_open]; exact ⟨_, hs, rfl⟩
  have hi := ext _ hm
  rw [i.rate.eqCurvature _ hs] at hi
  rw [le_div_iff₀ (sq_pos_of_pos (i.rate.pos (Ioo_subset_Icc_self hm))), zero_mul] at hi
  linarith only [nonneg_of_mul_nonneg_left hi (i.C.y_pos (Ioo_subset_Icc_self hs))]

include ext in
theorem slope_order : MonotoneOn i.C.a (Ioc 0 i.C.τ) ∧ AntitoneOn i.C.a (Ico i.C.τ i.C.t) := by
  have hc : ContinuousOn i.C.a (Ioo 0 i.C.t) := fun _ hx => (i.rate.chain _ hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ i.C.a (Ioo 0 i.C.t) :=
    fun _ hx => (i.rate.chain _ hx).differentiableAt.differentiableWithinAt
  constructor
  · have h : Ioc (0:ℝ) i.C.τ ⊆ Ioo 0 i.C.t := fun _ hx => ⟨hx.1, hx.2.trans_lt i.C.turn.2⟩
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (hc.mono h) (hd.mono (interior_subset.trans h))
    rw [interior_Ioc]
    intro x hx
    have hi := h (Ioo_subset_Ioc_self hx)
    rw [(i.rate.chain _ hi).deriv]
    exact mul_nonneg (curvature_sign ext hi) (sub_nonneg.mpr (i.C.outgoing _ ⟨hx.1.le, hx.2⟩).le)
  · have h : Ico i.C.τ i.C.t ⊆ Ioo 0 i.C.t := fun _ hx => ⟨i.C.turn.1.trans_le hx.1, hx.2⟩
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) (hc.mono h) (hd.mono (interior_subset.trans h))
    rw [interior_Ico]
    intro x hx
    have hi := h (Ioo_subset_Ico_self hx)
    rw [(i.rate.chain _ hi).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (curvature_sign ext hi)
      (sub_nonpos.mpr (i.C.returning _ ⟨hx.1, hx.2.le⟩).le)

include ext in
theorem slope_max {s : ℝ} (hs : s ∈ Ioo 0 i.C.t) : i.C.a s ≤ i.C.a i.C.τ := by
  rcases le_total s i.C.τ with hh | hh
  · exact (slope_order ext).1 ⟨hs.1, hh⟩ ⟨i.C.turn.1, le_rfl⟩ hh
  · exact (slope_order ext).2 ⟨le_rfl, i.C.turn.2⟩ ⟨hh, hs.2⟩ hh

include a in
theorem short : 2*i.C.τ < i.C.t := by
  simpa only [a.launch, sub_zero, a.r_end] using a.shorter ⟨a.duration_pos, le_rfl⟩

include a ext in
/-- At equal outward time, the potential on the shorter leg
dominates that on the longer leg. -/
theorem reflected_slope {x : ℝ} (hx : x ∈ Ioo 0 i.C.τ) : i.C.a x ≤ i.C.a (2*i.C.τ-x) := by
  have h : x ∈ Icc (a.s T) (a.s 0) := by rw [a.launch, a.turn]; exact Ioo_subset_Icc_self hx
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' a.duration_pos.le a.cont h
  have ht' : t ∈ Ioo 0 T := by
    refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
    · rintro rfl; rw [a.turn] at he; exact hx.2.ne' he
    · rintro rfl; rw [a.launch] at he; exact hx.1.ne he
  have hi := a.shorter (Ioo_subset_Ioc_self ht')
  have hb : a.r t ∈ Ico i.C.τ i.C.t := ⟨(a.back _ ht').1.le, (a.back_mem ht').2⟩
  rw [he] at hi
  have hm := (slope_order ext).2 (show 2*i.C.τ-x ∈ Ico i.C.τ i.C.t from
    ⟨by linarith only [hx.2], hi.trans hb.2⟩) hb hi.le
  rwa [← a.slope_equal ht', he] at hm

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)
  (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r)

include a ext in
/-- Reflect the incoming Jacobi column at the turn and compare
Wronskians. The reflected column remains positive all the way
to the launch because the incoming leg lasts strictly longer. -/
theorem N_positive : 0 < -deriv i.J (1/2) := by
  let u := Conjugate.U i.C
  let v := Conjugate.V i.C
  let q := fun x : ℝ => 2*i.C.τ-x
  have hq : ∀ x, HasDerivAt q (-1) x := fun x => (hasDerivAt_id x).const_sub _
  have h₀ : ∀ x ∈ Icc 0 i.C.τ, q x ∈ Ioo 0 i.C.t := by
    intro x hx
    unfold q
    constructor <;> linarith only [hx.1, hx.2, a.short, i.C.turn.1]
  have hi : Ioc (0:ℝ) i.C.τ ⊆ Ioo 0 i.C.t := fun _ hx => ⟨hx.1, hx.2.trans_lt i.C.turn.2⟩
  let f := fun x => v.X x / u.X (q x)
  let g := fun x => v.D x*u.X (q x) + v.X x*u.D (q x)
  have hu : ∀ x ∈ Icc 0 i.C.τ, 0 < u.X (q x) := fun _ hx => Conjugate.posU (h₀ _ hx)
  have hf : ContinuousOn f (Icc 0 i.C.τ) := (v.cont.mono (Icc_subset_Icc_right i.C.turn.2.le)).div
    (fun x hx => ((u.first _ (h₀ x hx)).comp x (hq x)).continuousAt.continuousWithinAt)
      (fun _ hx => (hu _ hx).ne')
  have hd : ∀ x ∈ Ioo 0 i.C.τ, HasDerivAt f (g x / (u.X (q x))^2) x := by
    intro x hx
    have h := Ioo_subset_Icc_self hx
    convert! (v.first _ (hi (Ioo_subset_Ioc_self hx))).div ((u.first _ (h₀ _ h)).comp x (hq x))
      (hu _ h).ne' using 1
    simp only [Function.comp_apply, g]
    ring
  have hg : ∀ x ∈ Ioc 0 i.C.τ, HasDerivAt g ((i.C.a (q x)-i.C.a x)*v.X x*u.X (q x)) x := by
    intro x hx
    have h := h₀ _ (Ioc_subset_Icc_self hx)
    convert! ((v.second _ (hi hx)).mul ((u.first _ h).comp x (hq x))).add
      ((v.first _ (hi hx)).mul ((u.second _ h).comp x (hq x))) using 1
    simp only [Function.comp_apply]
    ring
  have hm : MonotoneOn g (Ioc 0 i.C.τ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun _ hx => (hg _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => (hg _ (interior_subset hx)).differentiableAt.differentiableWithinAt)
    rw [interior_Ioc]
    intro x hx
    rw [(hg _ (Ioo_subset_Ioc_self hx)).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (a.reflected_slope ext hx))
      (Conjugate.posV (hi (Ioo_subset_Ioc_self hx))).le) (hu _ (Ioo_subset_Icc_self hx)).le
  have hl : f 0 < f i.C.τ := by
    unfold f v
    rw [(Conjugate.endpoint_values (C := i.C)).2, zero_div]
    exact div_pos (Conjugate.posV i.C.turn) (hu _ ⟨i.C.turn.1.le, le_rfl⟩)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope _ _ i.C.turn.1 hf hd
  have hp : 0 < g z := by
    apply (div_pos_iff_of_pos_right (sq_pos_of_pos (hu _ (Ioo_subset_Icc_self hz)))).mp
    rw [he]
    exact div_pos (sub_pos.mpr hl) (sub_pos.mpr i.C.turn.1)
  have hh := hp.trans_le (hm (Ioo_subset_Ioc_self hz) ⟨i.C.turn.1, le_rfl⟩ hz.2.le)
  unfold g u v at hh
  rw [show q i.C.τ = i.C.τ by unfold q; ring, a.turn_derivs.1, a.turn_derivs.2.1,
    (Conjugate.turn_values (C := i.C)).1, (Conjugate.turn_values (C := i.C)).2.1] at hh
  apply pos_of_mul_pos_left _ (sq_nonneg (i.C.U i.C.τ))
  unfold SingularFlight.aTurn SingularFlight.hTurn at hh
  nlinarith only [hh]

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

def σ (t : ℝ) := a.W (a.Y (a.s t))*a.L t/(4*a.p t*a.n t)

def input (t : ℝ) := i.C.a (a.s t)

theorem zd {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.z ((1-a.z t^2)*(1/2-2*a.z t*a.σ t)) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  convert! a.z_deriv ht using 1
  simp only [m, σ, z, L, Pi.add_apply]
  field_simp
  ring

theorem σd {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt a.σ (-(1+3*a.z t^2)*a.σ t^2 + a.z t*a.σ t - a.input t/4) t := by
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  obtain ⟨hp', hn'⟩ := a.speeds ht
  have hw := (a.force_deriv (a.out_mem ht)).comp t (a.times ht).1
  have hne : 4*a.p t*a.n t ≠ 0 := by positivity
  convert! (hw.mul (a.total_deriv ht)).div ((hp'.const_mul 4).mul hn') hne using 1
  simp only [σ, z, L, input, Function.comp_apply, Pi.mul_apply, Pi.add_apply,
    show i.vel (a.s t) = a.p t from rfl]
  field_simp
  ring

theorem zlim : Tendsto (fun t => a.z t/t) (𝓝[>] 0) (𝓝 (1/6)) := by
  have hw := a.force_pos
  have h := a.speed_gap.div a.total_limit hw.ne'
  rw [show a.W₀/6/a.W₀ = 1/6 by field_simp] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  obtain ⟨hp, hn⟩ := a.positive (Ioo_subset_Ioc_self ht)
  simp only [L, z, Pi.div_apply, Pi.add_apply]
  field_simp

theorem σlim : Tendsto (fun t => a.σ t - 1/t) (𝓝[>] 0) (𝓝 0) := by
  have hd := a.out_slope (a.force_deriv i.C.turn)
  rw [turn_speed, mul_zero, neg_zero, zero_div] at hd
  have h := ((((hd.sub a.total₂).div a.total_limit a.force_pos.ne').add
    (a.zlim.mul a.z_limit)).div ((a.z_limit.pow 2).const_sub 1) (by norm_num))
  simp only [sub_self, zero_div, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT a.duration_pos] with t ht
  have := ht.1
  have hv := Ioo_subset_Ioc_self ht
  obtain ⟨hp, hn⟩ := a.positive hv
  have hz : 0 < 1-a.z t^2 := sub_pos.mpr (pow_lt_one₀ (a.z_mem hv).1.le (a.z_mem hv).2 (by norm_num))
  have hs : a.σ t = a.W (a.Y (a.s t))/a.L t/(1-a.z t^2) := by
    rw [eq_div_iff hz.ne']
    simp only [σ, L, z, Pi.add_apply]
    field_simp
    ring
  have hl : 0 < a.L t := add_pos hp hn
  simp only [Function.comp_apply, Pi.div_apply, W₀, hs]
  field_simp
  ring

end Visits


namespace Visits

variable {i : SingularFlight tE tiEE} (a : Visits i T)

/-- The equal-height visits give the regular response variables.
No derivative at the singular section is used. -/
def response : Response.Order.Curve T where
  z := a.z
  σ := a.σ
  input := a.input
  zmem := fun _ ht => a.z_mem ht
  zcont := a.z_cont.mono Ioc_subset_Icc_self
  zd := fun _ ht => a.zd ht
  σd := fun _ ht => a.σd ht
  zlim := a.zlim
  σlim := a.σlim

theorem s_anti : StrictAntiOn a.s (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) a.cont
  rw [interior_Icc]
  intro t ht
  rw [(a.times_z ht).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (a.z_mem (Ioo_subset_Ioc_self ht)).2) (by norm_num)

theorem input_anti (ext : ∀ r ∈ Ioo (0:ℝ) 1, 0 ≤ i.Z r) : AntitoneOn a.input (Ioo 0 T) := by
  intro x hx y hy hxy
  exact (slope_order ext).1 (Ioo_subset_Ioc_self (a.out _ hy)) (Ioo_subset_Ioc_self (a.out _ hx))
    (a.s_anti.antitoneOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy)

end Visits

end FourCycles.Jacobi
