module

public import FourCycles.SwingFill
public import FourCycles.StripPersistence

@[expose] public section

/-!
# The large-force limit of an exterior swing

Adding a constant to the divided force subtracts a multiple
of the damping from the undivided force. Uniformly on the
launch strip the lost energy tends to zero.
-/

open Set Filter
open scoped Topology ContDiff
namespace FourCycles.Response.Trial.Fold
noncomputable section
variable {M τ : ℝ → ℝ} {E l : ℝ} {v : Trial M τ E} (w : Fold v l)
include w

theorem equal_speeds (he : M E = E) : τ E < 0 := by
  by_contra! hn
  rcases hn.eq_or_lt with hz | hp
  swap
  · obtain ⟨u⟩ := w.segment hp
    exact u.energy_bounds.2.ne he
  have hc : ContinuousOn (weighted v) (Icc 0 v.h) :=
    (v.energies.1.div (v.continuous_U.pow 2) (fun _ hx => pow_ne_zero _ (w.labels hx).1.ne')).sub
      (v.energies.2.div (v.continuous_R.pow 2) (fun _ hx => pow_ne_zero _ (w.labels hx).2.ne'))
  have h₀ : v.t 0 = 0 := (start v).trans hz.symm
  have hd : StrictAntiOn (weighted v) (Icc 0 v.h) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    intro t ht
    obtain ⟨hp,hn⟩ := w.labels (Ioo_subset_Icc_self ht)
    have hneg : v.t t < 0 := by
      rcases le_total t l with h | h
      · exact (w.falling (left_mem_Icc.mpr w.pos.le) ⟨ht.1.le,h⟩ ht.1).trans_eq h₀
      exact (w.rising ⟨h,ht.2.le⟩ (right_mem_Icc.mpr w.end_le) ht.2).trans_eq (finish v)
    have hlt := Real.exp_lt_exp.mpr hneg
    rw [Traversal.t,Real.exp_log (div_pos hp hn),Real.exp_zero,div_lt_one hn] at hlt
    rw [(weighted_eq v ht).deriv]
    exact mul_neg_of_neg_of_pos (w.force _ (Ioo_subset_Icc_self ht)) (sub_pos.mpr
      (one_div_lt_one_div_of_lt (sq_pos_of_pos hp) (by nlinarith only [hp,hn,hlt])))
  obtain ⟨hp,hn⟩ := w.labels (left_mem_Icc.mpr v.pos.le)
  have hi := congrArg Real.exp h₀
  rw [Traversal.t,Real.exp_log (div_pos hp hn),Real.exp_zero,div_eq_one_iff_eq hn.ne'] at hi
  have hg : v.f (E,0) = v.g (E,0) := v.initial.eq_of_nhds.trans (he.symm.trans v.final.eq_of_nhds.symm)
  have hy := hd (left_mem_Icc.mpr v.pos.le) (right_mem_Icc.mpr v.pos.le) v.pos
  rw [weighted,weighted,rest_f,rest_g,zero_div,zero_div,sub_self,hi,hg,sub_self] at hy
  exact hy.false

end
end FourCycles.Response.Trial.Fold

namespace FourCycles.Shooting
noncomputable section
variable {a b : ℝ → ℝ} {R A l r s x E H : ℝ}

def boost (a b : ℝ → ℝ) (s x : ℝ) := b x-s*a x

@[simp] theorem boost_zero : boost a b 0 = b := by ext; simp [boost]

theorem boost_lt (ha : 0 < a x) (hr : r < s) : boost a b s x < boost a b r x :=
  sub_lt_sub_left (mul_lt_mul_of_pos_right hr ha) _

def bound (r A K : ℝ) := 2*speed (r+K*A)*(r+K*A)

theorem Swing.boost_limit (v : Swing a (boost a b s) E H) (hs : 0 ≤ s) (hr : E ≤ r) (hh : v.h ≤ A)
    (ha : ∀ x ∈ Ioo 0 A, 0 < a x) {K : ℝ} (hk : 0 ≤ K) (hK : ∀ x ∈ Ioo 0 A, b x ≤ K) :
    s*(E-H) ≤ Shooting.bound r A K := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 v.h) := ha x (Ioo_subset_Ioo_right hh hx)
  have hv (x : ℝ) (hx : x ∈ Ioo 0 v.h) : v.v.u x ≤ v.u.u x := by
    have he := v.loss_anti hd (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr v.pos.le) hx.2
    rw [v.loss_end] at he
    exact (sub_pos.mp he).le
  have hub (x : ℝ) (hx : x ∈ Ioo 0 v.h) : -a x*speed (v.u.u x)+boost a b s x ≤ K-s*a x := by
    unfold boost
    linarith only [hK x (Ioo_subset_Ioo_right hh hx),
      mul_nonneg (hd x hx).le (show 0 ≤ speed (v.u.u x) from Real.sqrt_nonneg _)]
  have hu (x : ℝ) (hx : x ∈ Ioo 0 v.h) : v.u.u x ≤ r+K*A := by
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope v.u.u
      (fun y => -a y*speed (v.u.u y)+boost a b s y) hx.1 (v.u.c.mono (Icc_subset_Icc_right hx.2.le))
      (fun y hy => v.u.rate _ ⟨hy.1,hy.2.trans hx.2⟩)
    rw [v.first,sub_zero,eq_div_iff hx.1.ne'] at he
    have ht := hub y ⟨hy.1,hy.2.trans hx.2⟩
    have hn := hd _ ⟨hy.1,hy.2.trans hx.2⟩
    linarith only [hr,he,mul_le_mul_of_nonneg_right ht hx.1.le,
      mul_nonneg (mul_nonneg hs hn.le) hx.1.le,mul_le_mul_of_nonneg_left (hx.2.le.trans hh) hk]
  let C := 2*speed (r+K*A)
  have hp : 0 ≤ C := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hspeed {x y : ℝ} (h : x ≤ y) : speed x ≤ speed y := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h zero_le_two)
  let g := fun x => s*v.loss x-C*v.u.u x
  have hc : ContinuousOn g (Icc 0 v.h) := (continuousOn_const.mul v.ldc).sub (continuousOn_const.mul v.u.c)
  have ge (x : ℝ) (hx : x ∈ Ioo 0 v.h) : HasDerivAt g
      (s*(-a x*(speed (v.u.u x)+speed (v.v.u x)))-C*(-a x*speed (v.u.u x)+boost a b s x)) x :=
    ((v.ldd hx).const_mul s).sub ((v.u.rate _ hx).const_mul C)
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope g v.pos hc (fun x hx => (ge x hx).differentiableAt.differentiableWithinAt)
  rw [(ge y hy).deriv,sub_zero,eq_div_iff v.pos.ne'] at he
  have hsup : speed (v.u.u y)+speed (v.v.u y) ≤ C := by
    unfold C
    linarith only [hspeed (hu y hy),hspeed (hv y hy)]
  unfold g at he
  rw [v.loss_start,v.loss_end,v.u.zero,v.first] at he
  change s*(E-H) ≤ C*(r+K*A)
  linarith only [he,mul_le_mul_of_nonneg_left hsup (mul_nonneg (mul_nonneg hs (hd y hy).le) v.pos.le),
    mul_le_mul_of_nonneg_left (hub y hy) (mul_nonneg hp v.pos.le),mul_le_mul_of_nonneg_left hr hp,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hp hk)]

def gap (a b i : ℝ → ℝ) (s x : ℝ) := i x - output a (boost a b s) x

theorem smooth_slice {f : ℝ → ℝ → ℝ} {q : Plane} (h : ContDiffAt ℝ ω (Function.uncurry f) q) :
    ContDiffAt ℝ ω (fun z : Plane => deriv (f z.1) z.2) q := by
  apply (Response.smooth_DX h).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with w hw
  exact (Response.derivative_DX hw).deriv

theorem regular {f : ℝ → ℝ → ℝ}
    (hf : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, ContDiffAt ℝ ω (Function.uncurry f) (s,x))
    (hk : ∀ s ∈ Icc 0 R, ∀ x ∈ Icc l r, f s x = 0 → deriv (f s) x = 0 → 0 < deriv (deriv (f s)) x) :
    FourCycles.Strip.Regular f 0 R l r :=
  ⟨fun s hs x hx => (hf s hs x hx).continuousAt,fun s hs x hx _ => (smooth_slice (hf s hs x hx)).continuousAt,
    fun s hs x hx he hd => ⟨(smooth_slice (f := fun s => deriv (f s))
      (smooth_slice (hf s hs x hx))).continuousAt,hk s hs x hx he hd⟩⟩

theorem three_gap {f : ℝ → ℝ → ℝ} {y : ℝ} (h : FourCycles.Strip.Regular f 0 R l r)
    (hs : s ∈ Icc 0 R) (hy : y ∈ Ioo l r) (hl : f s l ≤ 0) (hr : f s r ≤ 0) (he : f s y = 0) :
    FourCycles.Strip.gap f l r s := by
  have hpos : ∃ x ∈ Ioo l r, 0 < f s x := by
    by_contra! hn
    have hm : IsLocalMax (f s) y := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
      exact (hn t ht).trans_eq he.symm
    have hk := (h.curvature s hs y (Ioo_subset_Icc_self hy) he hm.deriv_eq_zero).2
    have hi := isLocalMin_of_deriv_deriv_pos hk hm.deriv_eq_zero (h.row hs (Ioo_subset_Icc_self hy))
    have he : f s =ᶠ[𝓝 y] fun _ => f s y := by
      filter_upwards [hm,hi] with t h₁ h₂
      exact le_antisymm h₁ h₂
    have h := he.deriv.deriv_eq
    simp at h
    exact hk.ne' h
  obtain ⟨x,hx,hp⟩ := hpos
  exact ⟨l,x,r,le_rfl,hx.1,hx.2,le_rfl,hl,hp,hr⟩

theorem gap_down {f : ℝ → ℝ → ℝ} (h : FourCycles.Strip.gap f l r s)
    (hd : ∀ x ∈ Icc l r, DifferentiableAt ℝ (f s) x) :
    ∃ x ∈ Icc l r, f s x = 0 ∧ deriv (f s) x ≤ 0 := by
  obtain ⟨u,v,w,hu,hv,hw,hr,_,hp,hn⟩ := h
  by_contra! hg
  have hs : Icc v w ⊆ Icc l r := Icc_subset_Icc (hu.trans hv.le) hr
  exact hn.not_gt (Excursion.upcross hw (fun x hx => hd x (hs hx)) (fun x hx he => hg x (hs hx) he) hp.le)

theorem uniform_loss {i : ℝ → ℝ} (hi : ∀ x ∈ Icc l r, ContDiffAt ℝ ω i x)
    (ht : ∀ x ∈ Icc l r, i x = x → 1 < deriv i x) :
    ∃ ε > (0:ℝ), ∀ x ∈ Icc l r, i x ≤ x → deriv i x ≤ 1 → ε ≤ x-i x := by
  let S := {x ∈ Icc l r | i x ≤ x}
  let K := {x ∈ S | deriv i x ≤ 1}
  have hc : ContinuousOn i (Icc l r) := fun x hx => (hi x hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv i) S :=
    fun x hx => ((hi x hx.1).derivWithin (m := 0) le_top).continuousAt.continuousWithinAt
  have hS : IsClosed S := isClosed_Icc.isClosed_le hc continuousOn_id
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (hS.isClosed_le hd continuousOn_const) (fun _ h => h.1.1)
  by_cases hn : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hn ((continuousOn_id.sub hc).mono (fun _ h => h.1.1))
    refine ⟨x-i x,sub_pos.mpr (hx.1.2.lt_of_ne ?_),fun _ hu hv hd => hm ⟨⟨hu,hv⟩,hd⟩⟩
    exact fun he => hx.2.not_gt (ht _ hx.1.1 he)
  exact ⟨1,zero_lt_one,fun y hy he hd => (hn ⟨y,⟨hy,he⟩,hd⟩).elim⟩

/-- A compact launch strip cannot contain two nonpositive components
of the reversed gap. -/
theorem no_gap {i : ℝ → ℝ}
    (ha : ∀ x ∈ Ioc 0 A, 0 < a x)
    (hs : ∀ R, 0 ≤ R → Strip a (boost a b) R A)
    (hm : ∀ E ∈ Icc l r, ∃ (H : ℝ) (v : Swing a (boost a b 0) E H), v.h ≤ A)
    (hi : ∀ E ∈ Icc l r, ContDiffAt ℝ ω i E)
    (ht : ∀ E ∈ Icc l r, i E = E → 1 < deriv i E)
    (hk : ∀ s, 0 ≤ s → ∀ E ∈ Icc l r, ∀ v : Swing a (boost a b s) E (i E), v.h ≤ A →
      deriv (gap a b i s) E = 0 → 0 < deriv (deriv (gap a b i s)) E) :
    ¬ FourCycles.Strip.gap (gap a b i) l r 0 := by
  intro hg
  obtain ⟨ε,hε,hmin⟩ := uniform_loss hi ht
  have hb : ContinuousOn b (Icc 0 A) := by
    intro x hx
    have hc := ((hs 0 le_rfl).smooth 0 ⟨le_rfl,le_rfl⟩ _ hx).2
    have hd : ContDiffAt ℝ ω (boost a b 0) x := hc.comp x (contDiffAt_const.prodMk contDiffAt_id)
    rw [boost_zero] at hd
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hb.abs).bddAbove
  let k := max K 0
  have hsup : ∀ x ∈ Ioo 0 A, b x ≤ k :=
    fun x hx => ((le_abs_self _).trans (hK ⟨x,Ioo_subset_Icc_self hx,rfl⟩)).trans (le_max_left _ _)
  obtain ⟨R,hR⟩ := exists_gt (max 0 (bound r A k/ε))
  have hp := (le_max_left _ _).trans_lt hR
  have hd := hs R hp.le
  have hw (s : ℝ) (hs : s ∈ Icc 0 R) (E : ℝ) (hE : E ∈ Icc l r) :
      ∃ v : Swing a (boost a b s) E (output a (boost a b s) E), v.h ≤ A := by
    obtain ⟨_,v,hv⟩ := hm E hE
    exact hd.strengthen hs v hv (fun _ hx => ha _ (Ioo_subset_Ioc_self hx))
      (fun _ hu _ hx => boost_lt (ha _ (Ioo_subset_Ioc_self hx)) hu.1)
  have ht (s : ℝ) (hs : s ∈ Icc 0 R) (E : ℝ) (hE : E ∈ Icc l r) :
      ContDiffAt ℝ ω (Function.uncurry (gap a b i)) (s,E) := by
    obtain ⟨v,hv⟩ := hw s hs E hE
    have hy := (v.smooth (p := (s,E)) ((hd.smooth _ hs).of_le hv)).1
    exact ((hi E hE).comp (s,E) contDiffAt_snd).sub hy
  have hreg := regular ht (by
    intro s hs E hE he hh
    have hv := hw s hs E hE
    rw [←sub_eq_zero.mp he] at hv
    exact hk s hs.1 E hE hv.choose hv.choose_spec hh)
  have ho : FourCycles.Strip.opens (gap a b i) 0 R l r := by
    intro s hs x hx he y z hy hz
    obtain ⟨v,hv⟩ := hw s (Ico_subset_Icc_self hs) x hx
    filter_upwards [Ioo_mem_nhdsGT hs.2] with t ht
    obtain ⟨u,hu⟩ := hw t ⟨hs.1.trans ht.1.le,ht.2.le⟩ x hx
    have hp (x : ℝ) (hx : x ∈ Ioo 0 v.h) := ha _ ⟨hx.1,hx.2.le.trans hv⟩
    exact ⟨x,hx,hy,hz,sub_neg.mpr ((sub_eq_zero.mp he).trans_lt
      (v.raises u hp (fun _ hx => boost_lt (hp _ hx) ht.1)).2)⟩
  have hh := right_mem_Icc.mpr hp.le
  obtain ⟨E,hE,he,hn⟩ := gap_down (hreg.persist ho hp.le hg)
    (fun x hx => (Response.derivative_DX (ht R hh x hx)).differentiableAt)
  obtain ⟨v,hv⟩ := hw R hh E hE
  have hsm := (hd.smooth R hh).of_le hv
  have h₁ (x : ℝ) (hx : x ∈ Icc 0 v.h) := (hsm x hx).1
  have h₂ (x : ℝ) (hx : x ∈ Icc 0 v.h) : ContDiffAt ℝ ω (boost a b R) x :=
    (hsm x hx).2.comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨q⟩ := v.measured (test := fun x => 0 < x) h₁ h₂ (fun _ hx => ha _ ⟨hx.1,hx.2.trans hv⟩)
  have hl : deriv i E ≤ 1 := by
    change deriv (i-output a (boost a b R)) E ≤ 0 at hn
    rw [deriv_sub ((hi _ hE).differentiableAt (by simp)) ((v.regular h₁ h₂).1.differentiableAt (by simp))] at hn
    have hl := Real.exp_lt_one_iff.mpr (neg_neg_of_pos q.v.duration_pos)
    rw [←q.v.multiplier.eq_of_nhds] at hl
    exact (sub_nonpos.mp hn).trans hl.le
  have he' : i E = output a (boost a b R) E := sub_eq_zero.mp he
  have hu := hmin E hE (he'.trans_le q.v.energy_bounds.2.le) hl
  have hv := v.boost_limit hp.le hE.2 hv (fun _ hx => ha _ (Ioo_subset_Ioc_self hx)) (le_max_right _ _) hsup
  rw [he'] at hu
  exact ((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)).not_ge
    ((mul_le_mul_of_nonneg_left hu hp.le).trans hv)

end
end FourCycles.Shooting
