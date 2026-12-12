module

public import FourCycles.Orbits
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Return displacement and the two passage maps

The inverse is used only inside the image of
the open interval of launches. The formula for the leading derivative
requires exactly as many derivatives as the order being examined.
-/

open Filter Set Function
open scoped Topology

namespace FourCycles

/-- The contact in (16.1) is the second-order vanishing in (16.4). -/
theorem contact_iff_displacement {P : ℝ → ℝ} {r : ℝ} (h : ContDiffAt ℝ 2 P r) :
    Contact P r ↔ (P - (id : ℝ → ℝ)) r = 0 ∧ deriv (P - id) r = 0 ∧ iteratedDeriv 2 (P - id) r = 0 := by
  rw [deriv_sub (h.differentiableAt (by norm_num)) differentiableAt_id,
    deriv_id, iteratedDeriv_sub (n := 2) h contDiffAt_id, iteratedDeriv_id]
  simp only [Pi.sub_apply, id_eq, sub_eq_zero, Nat.reduceEqDiff, ↓reduceIte]
  exact ⟨fun c => ⟨c.fixed, c.tangent, c.flat⟩, fun c => ⟨c.1, c.2.1, c.2.2⟩⟩

/-- At orders above one the return and its displacement have identical derivatives. -/
theorem displacement_higher {P : ℝ → ℝ} {r : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (h : ContDiffAt ℝ n P r) : iteratedDeriv n (P - id) r = iteratedDeriv n P r := by
  rw [iteratedDeriv_sub h contDiffAt_id, iteratedDeriv_id,
    ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- `M₂⁻¹ ∘ M₁` on the launches for which `M₁ w ∈ M₂ '' J`. The values
off this domain are immaterial. -/
noncomputable def passageReturn (J : Set ℝ) (M₁ M₂ : ℝ → ℝ) : ℝ → ℝ :=
  invFunOn M₂ J ∘ M₁

/-- The return germ exists and is as smooth as the two passages at any match.
Only the derivative of the second passage is required to be nonzero. -/
theorem passageReturn_at_match {J : Set ℝ} {M₁ M₂ : ℝ → ℝ} {w : ℝ} {k : ℕ}
    (hJ : IsOpen J) (hw : w ∈ J) (hinj : InjOn M₂ J)
    (hk : 0 < k) (h₁ : ContDiffAt ℝ k M₁ w) (h₂ : ContDiffAt ℝ k M₂ w)
    (hd : deriv M₂ w ≠ 0) (hm : M₁ w = M₂ w) :
    passageReturn J M₁ M₂ w = w ∧ ContDiffAt ℝ k (passageReturn J M₁ M₂) w ∧
      (∀ᶠ z in 𝓝 w, M₁ z ∈ M₂ '' J) ∧ M₁ =ᶠ[𝓝 w] M₂ ∘ passageReturn J M₁ M₂ := by
  have hk' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hk.ne'
  have h₂' := (h₂.differentiableAt hk').hasDerivAt.hasFDerivAt_equiv hd
  let H := h₂.localInverse h₂' hk'
  have hc : ContDiffAt ℝ k H (M₁ w) := by
    rw [hm]
    exact h₂.to_localInverse h₂' hk'
  have hs := h₂.hasStrictFDerivAt' h₂' hk'
  have hi : ∀ᶠ u in 𝓝 (M₁ w), H u ∈ J ∧ M₂ (H u) = u := by
    rw [hm]
    exact (hs.localInverse_tendsto.eventually (hJ.mem_nhds hw)).and hs.eventually_right_inverse
  have hnear := h₁.continuousAt.tendsto.eventually hi
  have heq : passageReturn J M₁ M₂ =ᶠ[𝓝 w] H ∘ M₁ := by
    filter_upwards [hnear] with z hz
    change invFunOn M₂ J (M₁ z) = H (M₁ z)
    exact (congrArg (invFunOn M₂ J) hz.2.symm).trans (hinj.leftInvOn_invFunOn hz.1)
  have him : ∀ᶠ z in 𝓝 w, M₁ z ∈ M₂ '' J := hnear.mono fun _ hz => ⟨_, hz⟩
  refine ⟨?_, (hc.comp w h₁).congr_of_eventuallyEq heq, him, ?_⟩
  · change invFunOn M₂ J (M₁ w) = w
    rw [hm]
    exact hinj.leftInvOn_invFunOn hw
  · exact him.mono fun _ hz => (invFunOn_eq hz).symm

/-- The positive integral factor in the passage identity. -/
noncomputable def passageFactor (M : ℝ → ℝ) (w p : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, deriv M (w + (p - w) * u)

/-- The segment between the launch and the return is contained in the open
interval. The range premise is essential even for strictly increasing passages. -/
theorem passage_integral {J : Set ℝ} {M₁ M₂ : ℝ → ℝ} {w : ℝ}
    (hJ : IsOpen J) (hc : Convex ℝ J) (h₂ : ContDiffOn ℝ 1 M₂ J)
    (hd : ∀ z ∈ J, 0 < deriv M₂ z) (hw : w ∈ J) (hr : M₁ w ∈ M₂ '' J) :
    let p := passageReturn J M₁ M₂ w
    0 < passageFactor M₂ w p ∧ M₁ w - M₂ w = (p - w) * passageFactor M₂ w p := by
  let p := passageReturn J M₁ M₂ w
  have hp : p ∈ J ∧ M₂ p = M₁ w := invFunOn_pos hr
  have hseg := hc.ordConnected.uIcc_subset hw hp.1
  have hmon : StrictMonoOn M₂ J :=
    strictMonoOn_of_deriv_pos hc h₂.continuousOn (fun z hz => hd z (interior_subset hz))
  have heq : (p - w) * passageFactor M₂ w p = M₂ p - M₂ w := by
    unfold passageFactor
    rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one,
      show w + (p - w) = p by ring]
    apply intervalIntegral.integral_deriv_eq_sub
    · exact fun z hz => (h₂.contDiffAt (hJ.mem_nhds (hseg hz))).differentiableAt one_ne_zero
    · exact ((h₂.continuousOn_deriv_of_isOpen hJ le_rfl).mono hseg).intervalIntegrable
  have hf : 0 < passageFactor M₂ w p := by
    rcases lt_trichotomy p w with h | h | h
    · have hlt := hmon hp.1 hw h
      by_contra! hneg
      exact (sub_neg.mpr hlt).not_ge (heq ▸ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) hneg)
    · simpa [passageFactor, h] using hd w hw
    · have hlt := hmon hw hp.1 h
      exact pos_of_mul_pos_right (heq.symm ▸ sub_pos.mpr hlt) (sub_nonneg.mpr h.le)
  exact ⟨hf, hp.2 ▸ heq.symm⟩

private theorem partSize_lt {n : ℕ} (c : OrderedFinpartition n) (hc : c.length ≠ 1)
    (i : Fin c.length) : c.partSize i < n := by
  have hlen : 1 < c.length := by have := i.isLt; omega
  have hsum : ∑ j, c.partSize j = n := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
  let j : Fin c.length := if i.val = 0 then ⟨1, hlen⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    intro h
    have hh := congrArg Fin.val h
    unfold j at hh
    split at hh <;> simp_all
  exact lt_of_lt_of_eq (Finset.single_lt_sum hji (Finset.mem_univ _) (Finset.mem_univ _)
    (c.partSize_pos j) (by intros; exact Nat.zero_le _)) hsum

/-- If two germs agree below order `n`, postcomposition multiplies their
order-`n` difference by the outer derivative. In Faà di Bruno's formula
all partitions of length other than one cancel. Compare the remaining terms
with postcomposition by the identity to avoid counting partitions. -/
theorem postcomp_contact {n : ℕ} {M f g : ℝ → ℝ} {x : ℝ} (hn : 0 < n)
    (hM : ContDiffAt ℝ n M (g x)) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (h : ∀ i < n, iteratedDeriv i f x = iteratedDeriv i g x) :
    iteratedDeriv n (M ∘ f) x - iteratedDeriv n (M ∘ g) x =
      deriv M (g x) * (iteratedDeriv n f x - iteratedDeriv n g x) := by
  have h0 : f x = g x := by simpa using h 0 hn
  have hMf : ContDiffAt ℝ n M (f x) := h0.symm ▸ hM
  change iteratedDeriv n (M ∘ f) x - iteratedDeriv n (M ∘ g) x =
    deriv M (g x) * (iteratedDeriv n (id ∘ f) x - iteratedDeriv n (id ∘ g) x)
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hMf hf le_rfl,
    iteratedDeriv_comp_eq_sum_orderedFinpartition hM hg le_rfl,
    iteratedDeriv_comp_eq_sum_orderedFinpartition contDiffAt_id hf le_rfl,
    iteratedDeriv_comp_eq_sum_orderedFinpartition contDiffAt_id hg le_rfl,
    h0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : c.length = 1
  · simp only [hc, iteratedDeriv_one, deriv_id, one_mul, mul_sub]
  · have hprod : ∏ j, iteratedDeriv (c.partSize j) f x =
        ∏ j, iteratedDeriv (c.partSize j) g x :=
      Finset.prod_congr rfl fun j _ => h _ (partSize_lt c hc j)
    rw [hprod, sub_self, sub_self, mul_zero]

/-- The order-`n` derivative in Convention 2.8(c). This uses
only `Cⁿ` regularity, even if the passage difference vanishes to higher order. -/
theorem passage_leading {M₁ M₂ P : ℝ → ℝ} {x : ℝ} {n : ℕ} (hn : 0 < n)
    (h₁ : ContDiffAt ℝ n M₁ x) (h₂ : ContDiffAt ℝ n M₂ x) (hp : ContDiffAt ℝ n P x)
    (h : M₁ =ᶠ[𝓝 x] M₂ ∘ P) (hzero : ∀ i < n, iteratedDeriv i (P - id) x = 0) :
    iteratedDeriv n (M₁ - M₂) x = deriv M₂ x * iteratedDeriv n (P - id) x := by
  have hj : ∀ i < n, iteratedDeriv i P x = iteratedDeriv i id x := by
    intro i hi
    have hi' : ContDiffAt ℝ i P x := hp.of_le (by exact_mod_cast hi.le)
    simpa only [iteratedDeriv_sub hi' contDiffAt_id, sub_eq_zero] using hzero i hi
  rw [iteratedDeriv_sub h₁ h₂, h.iteratedDeriv_eq n, iteratedDeriv_sub hp contDiffAt_id]
  exact postcomp_contact (g := id) hn h₂ hp contDiffAt_id hj

/-- Equivalence of vanishing jets through the differentiability order of the
passages. This takes the actual restricted inverse. -/
theorem passage_order {J : Set ℝ} {M₁ M₂ : ℝ → ℝ} {w : ℝ} {k j : ℕ}
    (hJ : IsOpen J) (hw : w ∈ J) (hinj : InjOn M₂ J)
    (hk : 0 < k) (h₁ : ContDiffAt ℝ k M₁ w) (h₂ : ContDiffAt ℝ k M₂ w)
    (hd : 0 < deriv M₂ w) (hm : M₁ w = M₂ w) (hj : j ≤ k + 1) :
    (∀ i < j, iteratedDeriv i (M₁ - M₂) w = 0) ↔
      ∀ i < j, iteratedDeriv i (passageReturn J M₁ M₂ - id) w = 0 := by
  obtain ⟨hp0, hp, _, heq⟩ := passageReturn_at_match hJ hw hinj hk h₁ h₂ hd.ne' hm
  have hlead (i : ℕ) (hi : i < j) (hi' : 0 < i)
      (hflat : ∀ a < i, iteratedDeriv a (passageReturn J M₁ M₂ - id) w = 0) :
      iteratedDeriv i (M₁ - M₂) w =
        deriv M₂ w * iteratedDeriv i (passageReturn J M₁ M₂ - id) w := by
    have hik : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast (show i ≤ k by omega)
    exact passage_leading hi' (h₁.of_le hik) (h₂.of_le hik) (hp.of_le hik) heq hflat
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · simpa using sub_eq_zero.mpr hp0
      have hh := hlead i hi hi' (fun a ha => ih a ha (ha.trans hi))
      exact (mul_eq_zero.mp (hh.symm.trans (h i hi))).resolve_left hd.ne'
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simpa using sub_eq_zero.mpr hm
    rw [hlead i hi hi' (fun a ha => h a (ha.trans hi)), h i hi, mul_zero]

/-- Exchanging the two passages inverts a defined return. -/
theorem passage_inverse {J : Set ℝ} {M₁ M₂ : ℝ → ℝ} {w : ℝ}
    (hw : w ∈ J) (hr : M₁ w ∈ M₂ '' J) (hinj : InjOn M₁ J) :
    passageReturn J M₂ M₁ (passageReturn J M₁ M₂ w) = w := by
  unfold passageReturn
  simp only [comp_apply, invFunOn_eq hr]
  exact hinj.leftInvOn_invFunOn hw

/-- Reversing time reverses the displacement sign wherever both returns exist. -/
theorem passage_reverse_sign {J : Set ℝ} {M₁ M₂ : ℝ → ℝ} {w : ℝ}
    (h₁ : StrictMonoOn M₁ J) (h₂ : StrictMonoOn M₂ J) (hw : w ∈ J)
    (hr₁ : M₁ w ∈ M₂ '' J) (hr₂ : M₂ w ∈ M₁ '' J) :
    w < passageReturn J M₁ M₂ w ↔ passageReturn J M₂ M₁ w < w := by
  obtain ⟨hp₁, he₁⟩ := invFunOn_pos hr₁
  obtain ⟨hp₂, he₂⟩ := invFunOn_pos hr₂
  unfold passageReturn
  simp only [comp_apply]
  rw [← h₂.lt_iff_lt hw hp₁, ← h₁.lt_iff_lt hp₂ hw, he₁, he₂]

private theorem partSize_one {n : ℕ} (c : OrderedFinpartition n) (hc : c.length = n)
    (i : Fin c.length) : c.partSize i = 1 := by
  have hsum : ∑ j, c.partSize j = n := by
    simpa using c.sum_sigma_eq_sum (fun _ => (1 : ℕ))
  by_contra h
  have hi := c.partSize_pos i
  have hh : ∑ _ : Fin c.length, 1 < ∑ j, c.partSize j := Finset.sum_lt_sum
    (fun j _ => c.partSize_pos j) ⟨i, Finset.mem_univ _, by omega⟩
  simp [hsum, hc] at hh

/-- A function vanishing below order `n` acquires the `n`th power
of the coordinate derivative under precomposition. -/
theorem precomp_leading {n : ℕ} {f χ : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f (χ x)) (hc : ContDiffAt ℝ n χ x)
    (h : ∀ i < n, iteratedDeriv i f (χ x) = 0) :
    iteratedDeriv n (f ∘ χ) x = (deriv χ x)^n * iteratedDeriv n f (χ x) := by
  have hid : ContDiffAt ℝ n id (χ x) := contDiffAt_id
  have hfid : ContDiffAt ℝ n f (id (χ x)) := hf
  change iteratedDeriv n (f ∘ χ) x = (deriv χ x)^n * iteratedDeriv n (f ∘ id) (χ x)
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hf hc le_rfl,
    iteratedDeriv_comp_eq_sum_orderedFinpartition hfid hid le_rfl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rcases c.length_le.lt_or_eq with hl | hl
  · simp [h _ hl]
  · simp only [partSize_one c hl, iteratedDeriv_one, deriv_id, id_eq, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hl, one_pow, mul_one, mul_comm]

/-- General-order version of the transfer in §16. For a coordinate change
alone set `M₂ = id`. A positive coordinate derivative preserves every leading
sign. Odd orders need only a nonzero coordinate derivative. -/
theorem return_leading {n : ℕ} {M₁ M₂ χ P : ℝ → ℝ} {r : ℝ} (hn : 0 < n)
    (h₁ : ContDiffAt ℝ n M₁ (χ r)) (h₂ : ContDiffAt ℝ n M₂ (χ r))
    (hc : ContDiffAt ℝ n χ r) (hp : ContDiffAt ℝ n P r)
    (hχ : deriv χ r ≠ 0) (h : M₁ ∘ χ =ᶠ[𝓝 r] (M₂ ∘ χ) ∘ P)
    (hzero : ∀ i < n, iteratedDeriv i (P - id) r = 0) :
    (∀ i < n, iteratedDeriv i (M₁ - M₂) (χ r) = 0) ∧
      deriv M₂ (χ r) * iteratedDeriv n (P - id) r =
        (deriv χ r)^(n-1) * iteratedDeriv n (M₁ - M₂) (χ r) := by
  have hstep (i : ℕ) (hi : 0 < i) (hin : i ≤ n)
      (hg : ∀ j < i, iteratedDeriv j (M₁ - M₂) (χ r) = 0) :
      (deriv χ r)^i * iteratedDeriv i (M₁ - M₂) (χ r) =
        deriv (M₂ ∘ χ) r * iteratedDeriv i (P - id) r := by
    have hin' : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast hin
    have hs : ContDiffAt ℝ i (M₁ - M₂) (χ r) := (h₁.sub h₂).of_le hin'
    rw [← precomp_leading hs (hc.of_le hin') hg]
    exact passage_leading hi ((h₁.comp r hc).of_le hin') ((h₂.comp r hc).of_le hin')
      (hp.of_le hin') h (fun j hj => hzero j (hj.trans_le hin))
  have hflat : ∀ i < n, iteratedDeriv i (M₁ - M₂) (χ r) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hin
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hP : P r = r := by simpa [sub_eq_zero] using hzero 0 hn
        simpa [sub_eq_zero, hP] using h.eq_of_nhds
      have hh := hstep i hi hin.le (fun j hj => ih j hj (hj.trans hin))
      rw [hzero i hin, mul_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hχ)
  refine ⟨hflat, ?_⟩
  have hh := hstep n hn le_rfl hflat
  have hn' : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (deriv χ r)^n = (deriv χ r)^(n-1) * deriv χ r := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, deriv_comp r (h₂.differentiableAt hn') (hc.differentiableAt hn')] at hh
  apply mul_right_cancel₀ hχ
  linear_combination -hh

end FourCycles
