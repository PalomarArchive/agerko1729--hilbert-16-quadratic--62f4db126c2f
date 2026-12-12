module

public import FourCycles.NormalSector

@[expose] public section

/-! # Pointwise coercivity off the common ball in Lemma 5.10 -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

/-- A continuous nonnegative correction can be used with one constant
on the entire compact set, uniformly under perturbation. -/
theorem perturb_positive {V Z : Type*} [TopologicalSpace V] [TopologicalSpace Z]
    {K : Set Z} (hK : IsCompact K) (v₀ : V) {P E : V × Z → ℝ}
    (hp : Continuous P) (he : Continuous E)
    (he' : ∀ z, 0 ≤ E (v₀,z)) (hpe : ∀ z ∈ K, E (v₀,z) = 0 → 0 < P (v₀,z)) :
    ∃ L ≥ (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ v in 𝓝 v₀, ∀ z ∈ K, d < P (v,z) + L*E (v,z) := by
  let I := {i : ℝ × ℝ // 0 ≤ i.1 ∧ 0 < i.2}
  let U (i : I) := {z | i.val.2 < P (v₀,z)+i.val.1*E (v₀,z)}
  have hc (i : I) : Continuous (fun x => P x+i.val.1*E x) := hp.add (continuous_const.mul he)
  have hU (i : I) : IsOpen (U i) :=
    isOpen_lt continuous_const ((hc i).comp (continuous_const.prodMk continuous_id))
  have hmon (i j : I) (ha : i.val.1 ≤ j.val.1) (hb : j.val.2 ≤ i.val.2) : U i ⊆ U j := by
    intro z hz
    exact lt_of_lt_of_le (hb.trans_lt hz) (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha (he' z)))
  have hdir : Directed (· ⊆ ·) U := by
    intro i j
    let k : I := ⟨(max i.val.1 j.val.1,min i.val.2 j.val.2),
      i.property.1.trans (le_max_left _ _),lt_min i.property.2 j.property.2⟩
    exact ⟨k,hmon i k (le_max_left _ _) (min_le_left _ _),
      hmon j k (le_max_right _ _) (min_le_right _ _)⟩
  have hsub : K ⊆ ⋃ i, U i := by
    intro z hz
    rcases (he' z).eq_or_lt with heq|hpos
    · have h := hpe z hz heq.symm
      refine mem_iUnion.mpr ⟨⟨(0,P (v₀,z)/2),le_rfl,half_pos h⟩,?_⟩
      change P (v₀,z)/2 < P (v₀,z)+0*_
      linarith
    · let t := (|P (v₀,z)|+2)/E (v₀,z)
      refine mem_iUnion.mpr ⟨⟨(t,1),by unfold t; positivity,zero_lt_one⟩,?_⟩
      change 1 < P (v₀,z) + t*_
      rw [show t*E (v₀,z) = |P (v₀,z)|+2 from div_mul_cancel₀ _ hpos.ne']
      linarith [neg_le_abs (P (v₀,z))]
  letI : Nonempty I := ⟨⟨(0,1),le_rfl,zero_lt_one⟩⟩
  obtain ⟨i,hi⟩ := hK.elim_directed_cover U hU hsub hdir
  refine ⟨i.val.1,i.property.1,i.val.2,i.property.2,hK.eventually_forall_of_forall_eventually ?_⟩
  intro x hx
  exact continuousAt_const.eventually_lt (hc i).continuousAt (hi hx)

def speed (p : Params) (z : Plane) :=
  (p.field.eval z).1^2 / ((1+z.1^2)^2*(1+z.2^2)) + |(p.field.eval z).2| / (1+z.2^2)

theorem speed_nonneg (p : Params) (z : Plane) : 0 ≤ speed p z := by unfold speed; positivity

theorem speed_zero (p : Params) (z : Plane) (hz : speed p z = 0) : p.field.eval z = 0 := by
  unfold speed at hz
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp hz
  exact Prod.ext (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right (by positivity)))
    (abs_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right (by positivity)))

/-- Strict positivity of the trace at every remaining equilibrium in y ≥ 0. -/
def OtherTraces (p : Params) (b : Plane) : Prop :=
  ∀ z : Plane, 0 ≤ z.2 → z ≠ b → p.field.eval z = 0 → 0 < p.field.trace z

theorem estimate_compact (p : Params) {b : Plane} (hb : OtherTraces p b)
    {r : ℝ} (hr : 0 < r) (s l M R : ℝ) :
    ∃ L ≥ (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ z,
      mass z ≤ R → 0 ≤ z.2 → 1 ≤ W s M z → r ≤ dist z b →
      d ≤ P (slice p v) s l M z + L * speed (slice p v) z := by
  let K : Set Plane := {z | mass z ≤ R ∧ 0 ≤ z.2 ∧ 1 ≤ W s M z ∧ r ≤ dist z b}
  have hc : IsClosed K := by
    have hmass : Continuous mass := by unfold mass; fun_prop
    have hw : Continuous (W s M) := by unfold W; fun_prop
    exact (isClosed_le hmass continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_const hw).inter
          (isClosed_le continuous_const (continuous_id.dist continuous_const))))
  have hk : IsCompact K := by
    apply ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).of_isClosed_subset hc
    intro z hz
    have hh := hz.1
    unfold mass at hh
    exact ⟨abs_le.mp (by linarith [abs_nonneg z.2]), abs_le.mp (by linarith [abs_nonneg z.1])⟩
  have hp : Continuous (fun x : AffineCoeffs × Plane => P (slice p x.1) s l M x.2) := by
    simp only [P,W,W',Field.trace,Field.eval,Poly.eval,Poly.dx,Poly.dy,Params.field,slice,sliceParams]
    fun_prop
  have he : Continuous (fun x : AffineCoeffs × Plane => speed (slice p x.1) x.2) := by
    simp only [speed,Field.eval,Poly.eval,Params.field,slice,sliceParams]
    fun_prop (disch := (intros; positivity))
  have H (z : Plane) (hz : z ∈ K) (heq : speed p z = 0) : 0 < P p s l M z := by
    have h0 := speed_zero p z heq
    have ht := hb z hz.2.1 (dist_pos.mp (hr.trans_le hz.2.2.2)) h0
    simp only [P,W',h0,Prod.fst_zero,Prod.snd_zero,mul_zero,sub_zero]
    exact mul_pos ht (zero_lt_one.trans_le hz.2.2.1)
  obtain ⟨L,hL,d,hd,hh⟩ := perturb_positive hk p.affine hp he (speed_nonneg p) H
  exact ⟨L,hL,d,hd,hh.mono fun v hv z h1 h2 h3 h4 => (hv z ⟨h1,h2,h3,h4⟩).le⟩

theorem uniform_coercivity (p : Params) {b : Plane} (hb : OtherTraces p b)
    {r : ℝ} (hr : 0 < r) {s l M : ℝ}
    (hx : 0 < l*p.q-(1+2*p.q)) (hy : 0 < s+l*p.C) (hm : (1+2*p.q)*s-1-l*(s-1)=0) :
    ∃ L ≥ (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ v in 𝓝 p.affine, ∀ z,
      0 ≤ z.2 → 1 ≤ W s M z → r ≤ dist z b →
      d*(1+|W' (slice p v) s z / W s M z|) ≤
        (slice p v).field.trace z - l * (W' (slice p v) s z / W s M z) + L*speed (slice p v) z := by
  obtain ⟨e,he,R,hR,hevt⟩ := coercive (M := M) p hx hy hm
  obtain ⟨B,hB,hbevt⟩ := growth p s M
  obtain ⟨L,hL,t,ht,htevt⟩ := estimate_compact p hb hr s l M R
  let d := min (e/B) (t/(B*R^2))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have h1 : d*B ≤ e := (le_div_iff₀ hB).mp (min_le_left _ _)
  have h2 : d*(B*R^2) ≤ t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨L,hL,d,hd,?_⟩
  filter_upwards [hevt,hbevt,htevt] with v hv hvb hvt z hz hw hdist
  have hp := mul_nonneg hL (speed_nonneg (slice p v) z)
  have hu : d*Q (slice p v) s M z ≤ P (slice p v) s l M z + L*speed (slice p v) z := by
    have hg := mul_le_mul_of_nonneg_left (hvb z) hd.le
    rcases le_total R (mass z) with h|h
    · linarith only [hg,hp,hv z h,mul_le_mul_of_nonneg_right h1 (sq_nonneg (mass z))]
    · have ht' := pow_le_pow_left₀ (zero_le_one.trans (mass_ge z)) h 2
      linarith only [hg,h2,hvt z h hz hw hdist,mul_le_mul_of_nonneg_left ht' (mul_pos hd hB).le]
  have hw' := zero_lt_one.trans_le hw
  have ht := mul_le_mul_of_nonneg_left hw hp
  unfold P Q at hu
  rw [abs_div,abs_of_pos hw']
  apply (mul_le_mul_iff_left₀ hw').mp
  field_simp
  linarith only [ht,hu]

end
end FourCycles.Confinement
