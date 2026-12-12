module

public import FourCycles.Traversal
public import FourCycles.Ordinary

@[expose] public section

/-!
# Duration variation at a damping zero

At a moving section subtract a rational term from the logarithmic
energy variation. The corrected expression extends analytically to
the turn. Its derivative has the sign of the force-slope comparison
with one quarter. This argument works also with negative damping.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles.Response
noncomputable section
open Flight

variable {Y V : Family} {a b t : ℝ → ℝ} {E x ε : ℝ}

/-- The moving-time correction in the second variation. -/
theorem Kinetic.logarithmic (h : Kinetic Y V a b (E,t x))
    (hy : Y (E,t x) = x) (hd : DX Y (E,t x) ≠ 0) (ht : ContinuousAt t x)
    (ha : ContDiffAt ℝ ω a x) (hb : ContDiffAt ℝ ω b x)
    (he : ε^2 = 1) (hv : 0 < ε*V (E,t x)) (hu : D (atRow Y V t) (E,x) ≠ 0) :
    A (atRow Y V t) (E,x) = D (column Y V a b) (E,t x) / D (atRow Y V t) (E,x) +
      a x * D Y (E,t x) / V (E,t x) := by
  let f := atRow Y V t
  let C := column Y V a b
  let τ := crossing Y t
  let d := DX C (E,t x) / DX Y (E,t x)
  have hC : ContDiffAt ℝ ω C (E,t x) := Traversal.smooth_column h (by rwa [hy]) (by rwa [hy])
  have hτ : τ (E,x) = t x := crossing_eq hy
  obtain ⟨hc, hh, _⟩ := crossing_smooth h.position hy hd ht
  have heq := row_rates (q := (E,x)) (τ := τ) (Y := Y) (U := C) (c := d)
    (by rw [hτ]; exact h.position) (by rwa [hτ]) hc hh (by rw [hτ]; exact (div_mul_cancel₀ _ hd).symm)
  obtain ⟨hf,he'⟩ := h.germ hy hd ht he hv
  have hD : fderiv ℝ (D f) (E,x) = fderiv ℝ (fun w : Plane => C (w.1,τ w)) (E,x) :=
    he'.fderiv_eq
  have h₁ : DX (D f) (E,x) = d := (congrArg (fun l : Plane →L[ℝ] ℝ => l (0,1)) hD).trans heq.1
  have h₂ : D (D f) (E,x) = D C (E,t x) - d * D Y (E,t x) := by
    rw [← hτ]
    exact (congrArg (fun l : Plane →L[ℝ] ℝ => l (1,0)) hD).trans heq.2
  have hspeed : speed f (E,x) = ε * V (E,t x) := by
    unfold speed f
    rw [atRow_eq hy,energy,show 2*(V (E,t x)^2/2) = (ε*V (E,t x))^2 by rw [mul_pow,he];ring,
      Real.sqrt_sq hv.le]
  have hd' : d = -(a x * D f (E,x) / V (E,t x)) := by
    have heps := left_ne_zero_of_mul hv.ne'
    have hv' := right_ne_zero_of_mul hv.ne'
    change Law f _ _ _ at hf
    rw [← h₁,hf.first,hspeed]
    field_simp
  change A f (E,x) = D C (E,t x) / D f (E,x) + _
  change D f (E,x) ≠ 0 at hu
  have hv' := right_ne_zero_of_mul hv.ne'
  rw [A,h₂,hd']
  field_simp
  ring

/-- Regular denominator and force-slope discriminant. -/
def denominator (a b v : ℝ → ℝ) (x : ℝ) := a x * v x / 2 - b x

def discriminant (a b : ℝ → ℝ) (x : ℝ) :=
  a x ^ 3 / 4 + a x * deriv b x - b x * deriv a x

/-- The expression that extends to the turn. -/
def corrected (Y V : Family) (a b : ℝ → ℝ) (q : Plane) :=
  D (column Y V a b) q / column Y V a b q -
    a (Y q) * (a (Y q)/2 * D Y q + D V q) / (a (Y q)*V q/2-b (Y q))

theorem Kinetic.corrected (h : Kinetic Y V a b (E,t x))
    (hy : Y (E,t x) = x) (hd : DX Y (E,t x) ≠ 0) (ht : ContinuousAt t x)
    (ha : ContDiffAt ℝ ω a x) (hb : ContDiffAt ℝ ω b x)
    (he : ε^2 = 1) (hv : 0 < ε*V (E,t x)) (hu : D (atRow Y V t) (E,x) ≠ 0)
    (hn : a x * V (E,t x)/2 - b x ≠ 0) :
    corrected Y V a b (E,t x) = A (atRow Y V t) (E,x) -
      a x * D (atRow Y V t) (E,x) / (V (E,t x) * (a x * V (E,t x)/2-b x)) := by
  have hD : D (energy V) (E,t x) = V (E,t x) * D V (E,t x) := by
    have hh := (derivative_D ((h.velocity.pow 2).div_const 2)).unique
      (((derivative_D h.velocity).pow 2).div_const 2)
    change D (energy V) (E,t x) = _ at hh
    rw [hh]
    norm_num
    ring
  have he' := (h.row hy hd ht he hv).2
  have hcoef : D (atRow Y V t) (E,x) = V (E,t x) * D V (E,t x) -
      (b x - a x * V (E,t x)) * D Y (E,t x) := by rw [he',column,hD,hy]
  have hv' := right_ne_zero_of_mul hv.ne'
  rw [h.logarithmic hy hd ht ha hb he hv hu,Response.corrected,hy,← he']
  generalize hM : a x * V (E,t x)/2 - b x = M at hn ⊢
  field_simp
  rw [hcoef,← hM]
  ring

/-- Algebraic cancellation underlying the comparison with slope 1/4. -/
theorem corrected_deriv {v u L : ℝ → ℝ} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hv : HasDerivAt v (b x / v x - a x) x)
    (hu : HasDerivAt u (-a x * u x / v x) x) (hl : HasDerivAt L (a x*u x/v x^3) x)
    (hn : denominator a b v x ≠ 0) (hnv : v x ≠ 0) :
    HasDerivAt (fun x => L x - a x * u x / (v x * denominator a b v x))
      (-discriminant a b x * u x / (v x * denominator a b v x ^ 2)) x := by
  have hd : HasDerivAt (denominator a b v)
      ((deriv a x * v x + a x * (b x / v x - a x)) / 2 - deriv b x) x :=
    ((ha.hasDerivAt.mul hv).div_const 2).sub hb.hasDerivAt
  apply (hl.sub ((ha.hasDerivAt.mul hu).fun_div (hv.mul hd) (mul_ne_zero hnv hn))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp
  unfold denominator discriminant
  ring

/-- Each possible zero of the denominator has strictly negative
derivative under the slope test. -/
theorem denominator_zero {v : ℝ → ℝ} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (hv : HasDerivAt v (b x / v x - a x) x)
    (hn : v x ≠ 0) (hs : 0 < a x * discriminant a b x)
    (he : denominator a b v x = 0) : deriv (denominator a b v) x < 0 := by
  have hd : HasDerivAt (denominator a b v)
      ((deriv a x * v x + a x * (b x / v x - a x)) / 2 - deriv b x) x :=
    ((ha.hasDerivAt.mul hv).div_const 2).sub hb.hasDerivAt
  have he' : b x = a x * v x / 2 := (sub_eq_zero.mp he).symm
  have hi : a x ^ 2 * deriv (denominator a b v) x = - (a x * discriminant a b x) := by
    rw [hd.deriv, discriminant, he']
    field_simp
    ring
  exact neg_of_mul_neg_right (by rw [hi]; exact neg_neg_of_pos hs) (sq_nonneg _)

/-- A continuous function positive at the right endpoint is positive
throughout if all its interior zeros are strict downward crossings. -/
theorem positive_to_left {f : ℝ → ℝ} {l h : ℝ} (hc : ContinuousOn f (Icc l h))
    (hp : 0 < f h) (hd : ∀ x ∈ Ioo l h, f x = 0 → deriv f x < 0) :
    ∀ x ∈ Ioo l h, 0 < f x := by
  intro x hx
  by_contra! he
  let K := Icc x h ∩ f ⁻¹' Iic 0
  have hK : IsCompact K := by
    obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp
      (hc.mono (Icc_subset_Icc_left hx.1.le)) _ isClosed_Iic
    unfold K
    rw [inter_comm,he,inter_comm]
    exact isCompact_Icc.inter_right hu
  obtain ⟨t,ht,hm⟩ := hK.exists_isMaxOn ⟨x,⟨⟨le_rfl,hx.2.le⟩,he⟩⟩ continuous_id.continuousOn
  have ht₁ : l < t := hx.1.trans_le ht.1.1
  have ht₂ : t < h := lt_of_le_of_ne ht.1.2 (fun he => hp.not_ge (he ▸ ht.2))
  have hneg : ∀ᶠ y in 𝓝[>] t, f y < 0 := by
    rcases lt_or_eq_of_le (show f t ≤ 0 from ht.2) with hn | hn
    · exact ((hc.continuousAt (Icc_mem_nhds ht₁ ht₂)).eventually_lt_const hn).filter_mono nhdsWithin_le_nhds
    have hg := hd _ ⟨ht₁,ht₂⟩ hn
    have hz : (-f) t = 0 := by simp [hn]
    have hsgn := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := -f)
      (by rw [deriv.neg]; exact neg_pos.mpr hg) hz
    filter_upwards [self_mem_nhdsWithin,hsgn.filter_mono nhdsWithin_le_nhds] with y hy ht
    rw [sign_pos (sub_pos.mpr hy), sign_eq_one_iff, Pi.neg_apply, neg_pos] at ht
    exact ht
  obtain ⟨y,hy,hn⟩ := ((show ∀ᶠ y in 𝓝[>] t, y ∈ Ioo t h from Ioo_mem_nhdsGT ht₂).and hneg).exists
  exact hy.1.not_ge (hm ⟨⟨ht.1.1.trans hy.1.le,hy.2.le⟩,hn.le⟩)

/-- Smooth signed speed and its variation on one monotone branch. -/
structure Leg (Y V : Family) (a b t : ℝ → ℝ) (E h ε : ℝ) : Prop where
  unit : ε^2 = 1
  ct : ∀ x ∈ Icc 0 h, ContinuousAt t x
  ca : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω a x
  cb : ∀ x ∈ Icc 0 h, ContDiffAt ℝ ω b x
  flow : ∀ x ∈ Icc 0 h, Kinetic Y V a b (E,t x)
  row : ∀ x ∈ Icc 0 h, Y (E,t x) = x
  regular : ∀ x ∈ Ico 0 h, 0 < ε*V (E,t x) ∧ DX Y (E,t x) ≠ 0
  variation : ∀ x ∈ Ico 0 h, 0 < D (atRow Y V t) (E,x)
  rest : V (E,t h) = 0

namespace Leg
variable {h : ℝ} (s : Leg Y V a b t E h ε)

def v (_ : Leg Y V a b t E h ε) (x : ℝ) := V (E,t x)
def u (_ : Leg Y V a b t E h ε) (x : ℝ) := column Y V a b (E,t x)
def L (_ : Leg Y V a b t E h ε) (x : ℝ) := A (atRow Y V t) (E,x)
def W (_ : Leg Y V a b t E h ε) (x : ℝ) := corrected Y V a b (E,t x)
def N (x : ℝ) := denominator a b s.v x

include s

theorem point (hx : x ∈ Icc 0 h) : ContinuousAt (fun y => (E,t y)) x :=
  continuousAt_const.prodMk (s.ct _ hx)

theorem vc (hx : x ∈ Icc 0 h) : ContinuousAt s.v x :=
  (s.flow x hx).velocity.continuousAt.comp_of_eq (s.point hx) rfl

theorem cm (hx : x ∈ Icc 0 h) : ContDiffAt ℝ ω (column Y V a b) (E,t x) :=
  Traversal.smooth_column (s.flow x hx) (by rw [s.row x hx]; exact s.ca x hx)
    (by rw [s.row x hx]; exact s.cb x hx)

theorem uc (hx : x ∈ Icc 0 h) : ContinuousAt s.u x :=
  (s.cm hx).continuousAt.comp_of_eq (s.point hx) rfl

theorem nc (hx : x ∈ Icc 0 h) : ContinuousAt s.N x :=
  (((s.ca x hx).continuousAt.mul (s.vc hx)).div_const 2).sub (s.cb x hx).continuousAt

theorem law (hx : x ∈ Ico 0 h) :
    Law (atRow Y V t) (fun x => -ε * a x) b (E,x) ∧ D (atRow Y V t) (E,x) = s.u x :=
  (s.flow _ (Ico_subset_Icc_self hx)).row (s.row _ (Ico_subset_Icc_self hx)) (s.regular _ hx).2
    (s.ct _ (Ico_subset_Icc_self hx)) s.unit (s.regular _ hx).1

theorem speed_eq (hx : x ∈ Ico 0 h) : speed (atRow Y V t) (E,x) = ε * s.v x := by
  rw [speed, atRow_eq (s.row _ (Ico_subset_Icc_self hx)),energy]
  rw [show 2*(V (E,t x)^2 / 2) = (ε * s.v x)^2 by rw [mul_pow,s.unit,v]; ring]
  exact Real.sqrt_sq (s.regular _ hx).1.le

theorem positive (hx : x ∈ Ico 0 h) : 0 < s.u x :=
  (s.law hx).2 ▸ s.variation x hx

theorem nonzero (hx : x ∈ Ico 0 h) : s.v x ≠ 0 :=
  right_ne_zero_of_mul (s.regular _ hx).1.ne'

theorem derivatives (hx : x ∈ Ioo 0 h) :
    HasDerivAt s.v (b x / s.v x - a x) x ∧
    HasDerivAt s.u (-a x * s.u x / s.v x) x ∧
    HasDerivAt s.L (a x * s.u x / s.v x^3) x := by
  let f := atRow Y V t
  have hxc := Ioo_subset_Ico_self hx
  obtain ⟨hf,hu⟩ := s.law hxc
  have h₁ := s.speed_eq hxc
  have he := left_ne_zero_of_mul (s.regular x hxc).1.ne'
  have hv := s.nonzero hxc
  have hD := (s.variation x hxc).ne'
  have hns : 2 * (atRow Y V t) (E,x) ≠ 0 := mul_ne_zero two_ne_zero hf.pos.ne'
  have hsp := (((hf.kinetic.const_mul 2).sqrt hns).const_mul ε)
  have heq : s.v =ᶠ[𝓝 x] fun y => ε * speed (atRow Y V t) (E,y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [s.speed_eq (Ioo_subset_Ico_self hy), ← mul_assoc, ← pow_two, s.unit, one_mul]
  have huq : s.u =ᶠ[𝓝 x] fun y => D (atRow Y V t) (E,y) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (s.law (Ioo_subset_Ico_self hy)).2.symm
  refine ⟨(hsp.congr_of_eventuallyEq heq).congr_deriv ?_,
    (hf.label.congr_of_eventuallyEq huq).congr_deriv ?_, (hf.logarithmic hD).congr_deriv ?_⟩
  · change ε*(2*(-ε*a x*speed (atRow Y V t) (E,x)+b x)/(2*speed (atRow Y V t) (E,x))) = _
    rw [h₁]
    field_simp
    rw [s.unit]
    ring
  · rw [h₁,hu]; field_simp
  · rw [h₁,hu]
    field_simp
    rw [s.unit]
    ring

end Leg

namespace Leg
variable {h : ℝ} (s : Leg Y V a b t E h ε)

theorem lc (hx : x ∈ Ico 0 h) : ContinuousAt s.L x :=
  ((s.law hx).1.logarithmic (s.variation x hx).ne').continuousAt

theorem corrected_eq (hx : x ∈ Ico 0 h) (hn : s.N x ≠ 0) :
    s.W x = s.L x - a x * s.u x / (s.v x * s.N x) := by
  have hc := Ico_subset_Icc_self hx
  have he := (s.flow _ hc).corrected (s.row _ hc) (s.regular _ hx).2 (s.ct _ hc)
    (s.ca _ hc) (s.cb _ hc) s.unit (s.regular _ hx).1 (s.variation _ hx).ne' hn
  rw [(s.law hx).2] at he
  exact he

theorem wc (hx : x ∈ Icc 0 h) (hu : s.u x ≠ 0) (hn : s.N x ≠ 0) : ContinuousAt s.W x := by
  let q := (E,t x)
  have hm := s.cm hx
  have hs := s.flow x hx
  have ha : ContinuousAt (a ∘ Y) q :=
    (s.ca _ hx).continuousAt.comp_of_eq hs.position.continuousAt (s.row _ hx)
  have hb : ContinuousAt (b ∘ Y) q :=
    (s.cb _ hx).continuousAt.comp_of_eq hs.position.continuousAt (s.row _ hx)
  have hn' : a (Y q) * V q / 2 - b (Y q) ≠ 0 := by rw [show Y q = x from s.row _ hx]; exact hn
  have he : ContinuousAt (corrected Y V a b) q :=
    ((smooth_D hm).continuousAt.div hm.continuousAt hu).sub
      ((ha.mul (((ha.div_const 2).mul (smooth_D hs.position).continuousAt).add
        (smooth_D hs.velocity).continuousAt)).div
        (((ha.mul hs.velocity.continuousAt).div_const 2).sub hb) hn')
  exact he.comp_of_eq (s.point hx) rfl

theorem comparison (hx : x ∈ Ioo 0 h) (hn : s.N x ≠ 0) :
    HasDerivAt s.W (-discriminant a b x * s.u x / (s.v x * s.N x^2)) x := by
  obtain ⟨h₁,h₂,h₃⟩ := s.derivatives hx
  have hi := Ioo_subset_Icc_self hx
  apply (corrected_deriv ((s.ca _ hi).differentiableAt (by simp))
    ((s.cb _ hi).differentiableAt (by simp)) h₁ h₂ h₃ hn (s.nonzero (Ioo_subset_Ico_self hx))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx, (s.nc hi).eventually_ne hn] with y hy hy'
  exact s.corrected_eq (Ioo_subset_Ico_self hy) hy'

theorem barrier {l : ℝ} (hl : 0 ≤ l) (hb : b h < 0) (hstart : a l = 0) (hs : b l < 0)
    (hd : ∀ x ∈ Ioo l h, 0 < a x * discriminant a b x) : ∀ x ∈ Icc l h, 0 < s.N x := by
  have hp : 0 < s.N h := by simpa [N,denominator,v,s.rest] using hb
  have hq : 0 < s.N l := by simpa [N,denominator,hstart] using hs
  have hi : ContinuousOn s.N (Icc l h) :=
    fun x hx => (s.nc ⟨hl.trans hx.1,hx.2⟩).continuousWithinAt
  have he : ∀ x ∈ Ioo l h, 0 < s.N x := by
    apply positive_to_left hi hp
    intro x hx hh
    have hj : x ∈ Ioo 0 h := ⟨hl.trans_lt hx.1,hx.2⟩
    have hk := Ioo_subset_Icc_self hj
    exact denominator_zero ((s.ca _ hk).differentiableAt (by simp))
      ((s.cb _ hk).differentiableAt (by simp)) (s.derivatives hj).1
      (s.nonzero (Ioo_subset_Ico_self hj)) (hd x hx) hh
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hl'
  · exact hq
  rcases hx.2.lt_or_eq with hh | rfl
  · exact he x ⟨hl',hh⟩
  · exact hp

end Leg

end
end FourCycles.Response
