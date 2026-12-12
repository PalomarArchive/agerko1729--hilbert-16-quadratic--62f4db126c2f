module

public import FourCycles.InverseStrip

@[expose] public section

/-! # The inverse return in the large-force limit (§6.3) -/
namespace FourCycles.Shooting
open Set Filter
open scoped Topology ContDiff
noncomputable section
variable {a b E H : ℝ → ℝ} {l r R A s x : ℝ}

theorem boost_dir : φ (boost a b) s x = a x := by
  have hh := (((hasDerivAt_id' s).mul_const (a x)).const_sub (b x)).deriv
  unfold φ boost
  rw [hh,one_mul,neg_neg]

def boostedGap (a b E H : ℝ → ℝ) := inverseGap a (boost a b) (fun _ => E) (fun _ => H)

theorem boosted_strip (hR : 0≤R)
    (ha : ∀ x∈Ioc 0 A, 0<a x) (hs : Strip a (boost a b) R A)
    (hm : ∀ x∈Icc l r, ∃ X, ∃ v : Swing a b X (H x), v.h≤A)
    (he : ∀ x∈Icc l r, ContDiffAt ℝ ω E x) (hh : ∀ x∈Icc l r, ContDiffAt ℝ ω H x)
    (hk : ∀ s∈Icc 0 R, ∀ x∈Icc l r, ∀ v : Swing a (boost a b s) (E x) (H x), v.h≤A →
      deriv (boostedGap a b E H s) x=0 → 0 < deriv (deriv (boostedGap a b E H s)) x) :
    InverseStrip a (boost a b) (fun _=>E) (fun _=>H) R A l r := by
  refine ⟨hs,hR,ha,fun s _ x hx => (he x hx).comp (s,x) contDiffAt_snd,
    fun s _ x hx => (hh x hx).comp (s,x) contDiffAt_snd,
    fun _ _ x hx => (hm x hx).choose_spec.choose.positive.2,?_,?_,?_,hk⟩
  · rw [boost_zero]
    exact hm
  · intro s hs' x hx X z hz u
    rw [deriv_const]
    apply mul_pos (u.d.v.labels (left_mem_Icc.mpr u.d.v.pos.le)).2
    let v := u.d.v
    have hd : ContinuousOn (fun y => φ (boost a b) s y / v.R y) (Icc 0 v.h) :=
      (show ContinuousOn (φ (boost a b) s) (Icc 0 v.h) from
        fun _ h => (u.motion.cf _ h).continuousWithinAt).div v.continuous_R
        (fun _ h => (v.labels h).2.ne')
    have hp (y : ℝ) (hy : y ∈ Ioc 0 v.h) : 0 < φ (boost a b) s y / v.R y := by
      rw [boost_dir]
      exact div_pos (ha _ ⟨hy.1,hy.2.trans (u.d.height.le.trans hz)⟩) (v.labels (Ioc_subset_Icc_self hy)).2
    exact intervalIntegral.integral_pos v.pos hd (fun y hy => (hp y hy).le)
      ⟨v.h,right_mem_Icc.mpr v.pos.le,hp _ ⟨v.pos,le_rfl⟩⟩
  intro s hs' x hx z hz u
  rw [deriv_const,deriv_const,mul_zero,sub_zero,←u.integral]
  apply z.variation_pos ((hs.smooth s (Ico_subset_Icc_self hs')).of_le hz) (fun _ hy => ha _ ⟨hy.1,hy.2.trans hz⟩)
  exact fun y hy => (boost_dir (s := s) (a := a) (b := b) (x := y)).symm ▸ ha _ ⟨hy.1,hy.2.le.trans hz⟩

theorem inverse_loss (he : ∀ x∈Icc l r, ContDiffAt ℝ ω E x) (hh : ∀ x∈Icc l r, ContDiffAt ℝ ω H x)
    (ht : ∀ x∈Icc l r,H x=E x → deriv E x<deriv H x) :
    ∃ ε > (0:ℝ), ∀ x ∈ Icc l r, H x ≤ E x → deriv H x ≤ deriv E x → ε ≤ E x-H x := by
  let i := fun x => x+H x-E x
  have hi (x : ℝ) (hx : x∈Icc l r) : ContDiffAt ℝ ω i x := (contDiffAt_id.add (hh x hx)).sub (he x hx)
  have hd (x : ℝ) (hx : x∈Icc l r) : deriv i x=1+deriv H x-deriv E x :=
    (((hasDerivAt_id' x).add ((hh x hx).differentiableAt (by simp)).hasDerivAt).sub
      ((he x hx).differentiableAt (by simp)).hasDerivAt).deriv
  obtain ⟨ε,hε,hu⟩ := uniform_loss hi (by
    intro x hx he
    dsimp [i] at he
    rw [hd x hx]
    linarith only [ht x hx (by linarith only [he])])
  refine ⟨ε,hε,?_⟩
  intro x hx hv hw
  have h := hu x hx (show x+H x-E x ≤ x by linarith) (by rw [hd x hx];linarith)
  dsimp [i] at h
  linarith only [h]

theorem Swing.inverse_down (v : Swing a b (E x) (H x))
    (ha : ∀ t∈Icc 0 v.h, ContDiffAt ℝ ω a t) (hb : ∀ t∈Icc 0 v.h, ContDiffAt ℝ ω b t)
    (hc : ∀ t∈Ioc 0 v.h,0<a t) (he : DifferentiableAt ℝ E x) (hh : DifferentiableAt ℝ H x)
    (hv : 0 < deriv E x) (hd : deriv (fun t => Shooting.output (-a) b (H t)-E t) x ≤ 0) :
    H x ≤ E x ∧ deriv H x ≤ deriv E x := by
  have hs : Smooth a (fun _ => b) x v.h := Smooth.const ha hb
  have hk := (v.inverse_laws (f := fun _ => b) hs hh).1
  have hr := (v.inverse_near (f := fun _ => b) hs hh).1
  rw [deriv_fun_sub hr he] at hd
  simp only [varOutput,deriv_const,zero_add] at hk
  obtain ⟨d⟩ := v.measured (test := fun x => 0 < x) ha hb hc
  have hu := d.v.energy_bounds.2
  rw [v.output] at hu
  have hh' : deriv (Shooting.output a b) (E x) < 1 := by
    rw [d.v.multiplier.eq_of_nhds]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos d.v.duration_pos)
  refine ⟨hu.le,?_⟩
  rw [hk]
  exact (mul_le_mul_of_nonneg_right (sub_nonpos.mp hd) (v.slope ha hb).le).trans
    (mul_le_of_le_one_right hv.le hh'.le)

theorem inverse_no_gap (ha : ∀ x∈Ioc 0 A, 0<a x) (hs : ∀ R,0≤R → Strip a (boost a b) R A)
    (hm : ∀ x∈Icc l r, ∃ X, ∃ v : Swing a b X (H x), v.h≤A)
    (he : ∀ x∈Icc l r, ContDiffAt ℝ ω E x) (hh : ∀ x∈Icc l r, ContDiffAt ℝ ω H x)
    (hv : ∀ x∈Icc l r,0 < deriv E x) (ht : ∀ x∈Icc l r,H x=E x → deriv E x<deriv H x)
    (hk : ∀ s,0≤s → ∀ x∈Icc l r, ∀ v : Swing a (boost a b s) (E x) (H x),v.h≤A →
      deriv (boostedGap a b E H s) x=0 → 0 < deriv (deriv (boostedGap a b E H s)) x) :
    ¬FourCycles.Strip.gap (boostedGap a b E H) l r 0 := by
  intro hg
  obtain ⟨ε,hε,hi⟩ := inverse_loss he hh ht
  have hE : ContinuousOn E (Icc l r) := fun x hx => (he x hx).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hE).bddAbove
  have hB : ContinuousOn b (Icc 0 A) := by
    intro y hy
    have hu := ((hs 0 le_rfl).smooth 0 ⟨le_rfl,le_rfl⟩ y hy).2
    have hd : ContDiffAt ℝ ω (boost a b 0) y := hu.comp y (contDiffAt_const.prodMk contDiffAt_id)
    rw [boost_zero] at hd
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hB).bddAbove
  let k := max K 0
  have hsup : ∀ x ∈ Ioo 0 A, b x ≤ k :=
    fun x hx => (hK ⟨x,Ioo_subset_Icc_self hx,rfl⟩).trans (le_max_left _ _)
  obtain ⟨R,hR⟩ := exists_gt (max 0 (bound D A k/ε))
  have hp := (le_max_left _ _).trans_lt hR
  have v := boosted_strip hp.le ha (hs R hp.le) hm he hh (fun s hs => hk s hs.1)
  have hr := right_mem_Icc.mpr hp.le
  obtain ⟨x,hx,hg,hd⟩ := gap_down (v.persist hg) (fun x hx => (Response.derivative_DX (v.smooth hr hx)).differentiableAt)
  obtain ⟨z,hz⟩ := v.matched hr hx hg
  have hsm := (v.base.smooth R hr).of_le hz
  obtain ⟨h₁,h₂⟩ := z.inverse_down (fun y hy => (hsm y hy).1)
    (fun y hy => (hsm y hy).2.comp y (contDiffAt_const.prodMk contDiffAt_id))
    (fun _ hy => ha _ ⟨hy.1,hy.2.trans hz⟩)
    ((he _ hx).differentiableAt (by simp)) ((hh _ hx).differentiableAt (by simp)) (hv _ hx) hd
  have hu := z.boost_limit hp.le (hD ⟨x,hx,rfl⟩) hz (fun _ hx => ha _ (Ioo_subset_Ioc_self hx))
    (le_max_right K 0) hsup
  exact ((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)).not_ge
    ((mul_le_mul_of_nonneg_left (hi _ hx h₁ h₂) hp.le).trans hu)

end
end FourCycles.Shooting
