module

public import FourCycles.JacobiTravel
public import FourCycles.ResponseForward

@[expose] public section

/-!
# The inner slope valley and extra stationary points

Below the common reference the slope has a unique minimum.
The ascending profile and its height derivative are both
strictly increasing. Any earlier rise forces the restrictions
of Lemma 14.9.
-/

noncomputable section
namespace FourCycles.Jacobi
open Set Filter Response Motion
open scoped Topology

namespace Angular
variable (a : Angular) {x y : ℝ}

def drift (z : ℝ) := 1+a.R₁ (z-a.j)
def U (z : ℝ) := z*a.drift z-2*a.depth z
def U₁ (z : ℝ) := 3*a.drift z+z*a.R₂ (z-a.j)

theorem lam₁_eq (z : ℝ) : a.lam₁ z = a.B*z*a.U z := rfl
theorem lam₂_eq (z : ℝ) : a.lam₂ z = a.B*(a.U z+z*a.U₁ z) := by unfold U U₁ drift lam₂; ring

theorem ddrift (hx : a.j < x) : HasDerivAt a.drift (a.R₂ (x-a.j)) x := by
  convert! (((a.dR₁ (sub_pos.mpr hx).ne').comp x ((hasDerivAt_id' x).sub_const a.j)).const_add 1) using 1
  ring

theorem dU (hx : a.j < x) : HasDerivAt a.U (a.U₁ x) x := by
  convert! ((hasDerivAt_id' x).mul (a.ddrift hx)).sub ((a.ddepth hx).const_mul 2) using 1
  unfold U₁ drift
  ring

namespace Regular
variable {a} (g : a.Regular)
include g

theorem drift : StrictMonoOn a.drift (Ioi a.j) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ hx => (a.ddrift hx).continuousAt.continuousWithinAt)
  rw [interior_Ioi]
  intro x hx
  rw [(a.ddrift hx).deriv]
  exact (g.pole_signs (sub_pos.mpr hx)).2.2.1

theorem U₁pos (hx : a.j < x) (hh : 0 ≤ a.drift x) : 0 < a.U₁ x :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hh) (mul_pos (a.jPos.trans hx) (g.pole_signs (sub_pos.mpr hx)).2.2.1)

theorem U_inc (hx : a.j < x) (hh : 0 ≤ a.drift x) : StrictMonoOn a.U (Ici x) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun _ hy => (a.dU (hx.trans_le hy)).continuousAt.continuousWithinAt)
  rw [interior_Ici]
  intro y hy
  rw [(a.dU (hx.trans hy)).deriv]
  exact g.U₁pos (hx.trans hy) (hh.trans (g.drift hx (hx.trans hy) hy).le)

theorem upper_U (hx : a.j < x) (hi : 2*(x-a.j) ≤ x) : a.U x ≤ 3*(x-a.j) := by
  obtain ⟨_,h,_,hr⟩ := g.pole_signs (sub_pos.mpr hx)
  unfold U Angular.drift depth
  linarith only [g.clip,hr,mul_le_mul_of_nonpos_right hi h.le]

theorem lower_U₁ (hx : a.j < x) (hi : 2*(x-a.j) ≤ x) : 3 ≤ a.U₁ x := by
  obtain ⟨hp,hq,hr⟩ := g.coeff_pos
  let s := x-a.j
  have hs : 0 < s := sub_pos.mpr hx
  have h : 0 ≤ 2*a.R₁ s+s*a.R₂ s := by
    unfold R₁ R₂
    field_simp
    linarith only [mul_pos hq hs,hr]
  change 3 ≤ 3*(1+a.R₁ s)+x*a.R₂ s
  have ht := g.pole_signs hs
  linarith only [h,ht.2.1,mul_le_mul_of_nonneg_right (show 2*s ≤ x from hi) ht.2.2.1.le]

end Regular
end Angular

namespace Bottom

variable {a : Angular} {p : DoubleParams} (b : Bottom a p) {x y : ℝ}

theorem depth : 0 < a.depth b.z := (b.reg.bounds b.high b.station b.below).1

theorem drift : 0 < a.drift b.z := by
  apply pos_of_mul_pos_right _ b.pos.le
  change 0 < b.z*(1+a.R₁ (b.z-a.j))
  rw [b.reg.stationary b.high b.station]
  exact mul_pos (by norm_num) b.depth

theorem U : a.U b.z = 0 := sub_eq_zero.mpr (b.reg.stationary b.high b.station)

theorem above (hx : b.z < x) : 0 < a.drift x ∧ 0 < a.U x ∧ 0 < a.lam₁ x := by
  have ht := b.drift.trans (b.reg.drift b.high (b.high.trans hx) hx)
  have he := b.reg.U_inc b.high b.drift.le (mem_Ici.mpr le_rfl) hx.le hx
  rw [b.U] at he
  exact ⟨ht,he,mul_pos (mul_pos b.reg.cubic (b.pos.trans hx)) he⟩

theorem to_left (hx : a.j < x) (hy : x < b.z) (hh : 0 ≤ a.drift x) : a.lam₁ x < 0 := by
  have he := b.reg.U_inc hx hh (mem_Ici.mpr le_rfl) hy.le hy
  rw [b.U] at he
  exact mul_neg_of_pos_of_neg (mul_pos b.reg.cubic (a.jPos.trans hx)) he

theorem left_zero (hx : a.j < x) (hy : x < b.z) (he : a.lam x = gamma a.P) :
    a.depth x = 0 ∧ a.drift x < 0 := by
  change gamma a.P-a.B*x^2*a.depth x = gamma a.P at he
  have hd : a.depth x = 0 := (mul_eq_zero.mp (show a.B*x^2*a.depth x=0 by linarith only [he])).resolve_left
    (mul_pos b.reg.cubic (sq_pos_of_pos (a.jPos.trans hx))).ne'
  have ht := b.reg.depth_tangent hx b.high
  rw [hd] at ht
  exact ⟨hd,neg_of_mul_neg_right (by unfold Angular.drift; linarith only [ht,b.depth]) (sub_nonneg.mpr hy.le)⟩

theorem before_zero (hx : a.j < x) (hy : x < b.z) (he : a.lam x = gamma a.P)
    (hj : a.j < y) (h : y < x) : gamma a.P < a.lam y := by
  obtain ⟨hd,hg⟩ := b.left_zero hx hy he
  have ht := b.reg.depth_tangent hx hj
  rw [hd] at ht
  have h' : a.depth y < 0 := by
    unfold Angular.drift at hg
    linarith only [ht,mul_pos_of_neg_of_neg (sub_neg.mpr h) hg]
  unfold Angular.lam
  linarith only [mul_neg_of_pos_of_neg (mul_pos b.reg.cubic (sq_pos_of_pos (a.jPos.trans hj))) h']

theorem after_zero (hx : a.j < x) (hy : x < b.z) (he : a.lam x = gamma a.P)
    (hh : x ≤ y) (hj : y < b.z) : a.lam₁ y < 0 := by
  have hu := hx.trans_le hh
  have hp := a.jPos.trans hu
  rcases le_or_gt 0 (a.drift y) with h|h
  · exact b.to_left hu hj h
  have ht := b.reg.depth_tangent hu hx
  rw [(b.left_zero hx hy he).1] at ht
  change 0 ≤ a.depth y-(x-y)*a.drift y at ht
  have hv := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) h.le
  rw [a.lam₁_eq,Angular.U]
  exact mul_neg_of_pos_of_neg (mul_pos b.reg.cubic hp) (by linarith only [ht,hv,mul_neg_of_pos_of_neg hp h])

end Bottom

namespace Angular

variable (a : Angular) (z : ℝ)

/-- Minus the logarithmic derivative of the density in position. -/
def rate := (4+a.D/(z+a.σ))/z-1/(z-a.j)
def r₁ := -(4+a.D/(z+a.σ))/z^2-a.D/(z*(z+a.σ)^2)+1/(z-a.j)^2
def c' := a.lam₂ z+a.rate z*a.lam₁ z
def c'' := a.lam₃ z+3*a.rate z*a.lam₂ z+(2*a.rate z^2+a.r₁ z)*a.lam₁ z

variable {z}

theorem drate (hz : a.j < z) : HasDerivAt a.rate (a.r₁ z) z := by
  have hp := a.jPos.trans hz
  have hh := a.Npos hz
  have hs := sub_pos.mpr hz
  have hx := hasDerivAt_id' z
  have hd := ((hasDerivAt_const z a.D).div (hx.add_const a.σ) hh.ne').const_add 4
  apply ((hd.div hx hp.ne').sub ((hasDerivAt_const z (1:ℝ)).div (hx.sub_const a.j) hs.ne')).congr_deriv
  simp only [r₁,Pi.div_apply]
  field_simp
  ring

theorem dc' (hz : a.j < z) : HasDerivAt a.c' (a.c'' z - 2*a.rate z*a.c' z) z := by
  apply ((a.dl₂ hz).add ((a.drate hz).mul (a.dl₁ hz))).congr_deriv
  unfold c' c''
  ring

end Angular

namespace Frame

variable {a : Angular} {p : DoubleParams} (f : Frame a p) {z : ℝ}
include f

theorem dL (hz : a.j < z) : HasDerivAt (a.L p) (-a.rate z*a.L p z) z := by
  have hp := a.jPos.trans hz
  have hn := a.Npos hz
  have hs := sub_pos.mpr hz
  have h := hasDerivAt_id' z
  have hd := (h.sub_const a.j).mul (f.dK hz)
  apply (hd.div ((h.add_const a.σ).mul (h.pow 3)) (show (z+a.σ)*z^3 ≠ 0 by positivity)).congr_deriv
  simp only [Pi.mul_apply,Pi.pow_apply,Angular.rate,Angular.L,Angular.D]
  field_simp
  ring

theorem dc (hz : a.j < z) :
    HasDerivAt (fun t => a.lam₁ t/a.L p t) (a.c' z/a.L p z) z := by
  have h := a.Lpos p hz
  apply ((a.dl₁ hz).div (f.dL hz) h.ne').congr_deriv
  unfold Angular.c'
  field_simp
  ring

theorem ddc (hz : a.j < z) :
    HasDerivAt (fun t => a.c' t/(a.L p t)^2) (a.c'' z/(a.L p z)^2) z := by
  have h := a.Lpos p hz
  apply ((a.dc' hz).div ((f.dL hz).pow 2) (pow_ne_zero _ h.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

end Frame

theorem Bottom.c'pos {a : Angular} {p : DoubleParams} (b : Bottom a p) {z : ℝ} (hz : b.z < z) :
    0 < a.c' z := by
  have hp := b.pos.trans hz
  have hj := b.high.trans hz
  have hn := a.Npos hj
  have hs := sub_pos.mpr hj
  obtain ⟨hd,hu,hc⟩ := b.above hz
  have hv := b.reg.U₁pos hj hd.le
  have hD : 0 < a.D := by linarith only [b.reg.clip,a.jPos]
  have h₁ : z*a.U z ≤ (z-a.j)*(2*a.U z+z*a.U₁ z) := by
    rcases le_total z (2*(z-a.j)) with h|h
    · linarith only [mul_le_mul_of_nonneg_right h hu.le,mul_pos (mul_pos hs hp) hv]
    · linarith only [mul_le_mul_of_nonneg_left (b.reg.upper_U hj h) hp.le,
        mul_le_mul_of_nonneg_left (b.reg.lower_U₁ hj h) (mul_pos hs hp).le,mul_pos hs hu]
  have he : 0 < a.U z+z*a.U₁ z+a.rate z*z*a.U z := by
    unfold Angular.rate
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h₁ hn.le,mul_pos (mul_pos hs hu) hn,
      mul_pos (mul_pos hs hu) hD]
  rw [Angular.c',a.lam₁_eq,a.lam₂_eq]
  linarith only [mul_pos b.reg.cubic he]

namespace Band
variable {a : Angular} {p : DoubleParams} {s : Response.Side p.chart} {B : ℝ}
  (q : Band a s (-1) B) (g : a.Regular) {y : ℝ}
include g

theorem ld₂ (hy : y ∈ Ioo 0 (q.ω B)) :
    HasDerivAt (deriv q.l) (a.c' (q.z y)/(a.L p (q.z y))^2) y := by
  have hz := q.z_in hy
  have hh := (q.frame.dc hz).comp y (q.z_deriv hy)
  have he : deriv q.l =ᶠ[𝓝 y] (fun t => a.lam₁ t/a.L p t) ∘ q.z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact (q.ld g hx).deriv
  apply (hh.congr_of_eventuallyEq he).congr_deriv
  ring

theorem ld₃ (hy : y ∈ Ioo 0 (q.ω B)) :
    HasDerivAt (deriv (deriv q.l)) (a.c'' (q.z y)/(a.L p (q.z y))^3) y := by
  have hz := q.z_in hy
  have hh := (q.frame.ddc hz).comp y (q.z_deriv hy)
  have he : deriv (deriv q.l) =ᶠ[𝓝 y] (fun t => a.c' t/(a.L p t)^2) ∘ q.z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx
    exact (q.ld₂ g hx).deriv
  apply (hh.congr_of_eventuallyEq he).congr_deriv
  ring

end Band

namespace Bottom
variable {p : DoubleParams} {a : Angular} (b : Bottom a p) {x : ℝ}

theorem extra (hx : a.j < x) (hy : x < b.z) (hh : 0 < a.lam₁ x)
    (hup : a.σ = -1 → a.D/29 ≤ a.j) : ExtraCut a := by
  obtain ⟨y,hxy,hp⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b.z from Ioo_mem_nhdsGT hy).and
    (grows ((a.dl hx).deriv.symm ▸ hh))).exists
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.le)
    (show ContinuousOn a.lam (Icc x b.z) from fun _ ht => (a.dl (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
  have hu := hp.trans_le (hm (Ioo_subset_Icc_self hxy))
  have hv : a.lam b.z < a.lam z := (b.reg.minimum b.high b.station b.below hx).trans_lt hu
  have hw : z ∈ Ioo x b.z := ⟨hz.1.lt_of_ne (fun h => hu.ne (congrArg a.lam h)),
    hz.2.lt_of_ne (fun h => hv.ne' (congrArg a.lam h))⟩
  have hi := hx.trans hw.1
  have he : IsLocalMax a.lam z := Eventually.mono (Icc_mem_nhds hw.1 hw.2) (fun _ h => hm h)
  have h₁ := (a.dl hi).deriv.symm.trans he.deriv_eq_zero
  have hf : deriv a.lam =ᶠ[𝓝 z] a.lam₁ := by
    filter_upwards [eventually_gt_nhds hi] with u hu
    exact (a.dl hu).deriv
  have h₂ : a.lam₂ z ≤ 0 := by
    by_contra! h
    have hl : 0 < deriv (deriv a.lam) z := by rwa [((a.dl₁ hi).congr_of_eventuallyEq hf).deriv]
    exact (show LocalComparison a.lam z from
      ⟨a.lam,a.lam,EventuallyEq.rfl,EventuallyEq.rfl,rfl,rfl,(a.dl hi).continuousAt,le_rfl,fun _ _ => hl⟩).no_max he
  obtain ⟨hn,hu,hb⟩ := b.reg.extra b.high b.below (sub_pos.mpr hi)
    (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel])
  have hσ : a.σ=1 := a.sign.resolve_right (fun h => hn.not_ge (hup h))
  exact ⟨b.reg,hσ,hn,hu,hb⟩

end Bottom

namespace Stage
variable {p : DoubleParams} {a : Angular} {B E T d : ℝ} {M τ : ℝ → ℝ}
  (i : Stage p a (-1) B M τ E T d) (g : a.Regular)

structure Valley where
  low : ℝ
  mem : low ∈ Ioo 0 i.leg.fold.H
  below : i.law.l low < gamma a.P
  station : deriv i.law.l low = 0

include g in
theorem valley (ht : gamma a.P < i.law.l i.leg.fold.H) {x : ℝ}
    (hx : x ∈ Ioc 0 i.leg.fold.H) (h : i.law.l x < gamma a.P) : Nonempty i.Valley := by
  obtain ⟨w,he,hw⟩ := ((Stage.early_slope (te := fun _ => T) i g).and (Ioo_mem_nhdsGT hx.1)).exists
  have hp := hw.2.le.trans hx.2
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hp)
    (show ContinuousOn i.law.l (Icc w i.leg.fold.H) from fun _ hz =>
      (i.law.slope _ ⟨hw.1.trans_le hz.1,hz.2⟩).continuousAt.continuousWithinAt)
  have hl := (hm (show x ∈ Icc w i.leg.fold.H from ⟨hw.2.le,hx.2⟩)).trans_lt h
  have hr := hv.2.lt_of_ne (fun h => (hl.trans ht).ne (congrArg i.law.l h))
  have hu := hv.1.lt_of_ne (fun h => (hl.trans he).ne' (congrArg i.law.l h))
  have hs : IsLocalMin i.law.l v := Eventually.mono (Icc_mem_nhds hu hr) (fun _ h => hm h)
  exact ⟨⟨v,⟨hw.1.trans hu,hr⟩,hl,hs.deriv_eq_zero⟩⟩

namespace Valley
variable {i} (b : i.Valley) {y : ℝ}

theorem reach : b.low ∈ Ioo 0 (i.b.ω B) := i.reach (Ioo_subset_Ioc_self b.mem)

def bottom : Bottom a p where
  frame := i.b.frame
  reg := g
  z := i.b.z b.low
  high := i.b.z_in b.reach
  station := by
    have he : deriv i.b.l b.low = 0 := b.station
    rw [(i.b.ld g b.reach).deriv,div_eq_zero_iff] at he
    exact he.resolve_right (a.Lpos _ (i.b.z_in b.reach)).ne'
  below := (i.b.l_eq g b.reach).symm.trans_lt b.below

include g in
theorem minimum (hy : y ∈ Ioc 0 i.leg.fold.H) : i.law.l b.low ≤ i.law.l y := by
  have hh := i.reach hy
  let t := b.bottom g
  exact (i.b.l_eq g b.reach).trans_le ((g.minimum t.high t.station t.below (i.b.z_in hh)).trans_eq
    (i.b.l_eq g hh).symm)

include g in
theorem ascending (hy : y ∈ Ioc b.low i.leg.fold.H) :
    0 < deriv i.law.l y ∧ 0 < deriv (deriv i.law.l) y := by
  have hh := i.reach ⟨b.mem.1.trans hy.1,hy.2⟩
  let t := b.bottom g
  have ht : t.z < i.b.z y := i.b.z_mono b.reach hh hy.1
  have hp := a.Lpos p (i.b.z_in hh)
  change 0 < deriv i.b.l y ∧ 0 < deriv (deriv i.b.l) y
  rw [(i.b.ld g hh).deriv,(i.b.ld₂ g hh).deriv]
  exact ⟨div_pos (t.above ht).2.2 hp,div_pos (t.c'pos ht) (sq_pos_of_pos hp)⟩

include g in
theorem earlier : ∃ y ∈ Ioo 0 b.low, i.law.l y = gamma a.P := by
  obtain ⟨x,hx,hh⟩ := ((Stage.early_slope (te := fun _ => T) i g).and (Ioo_mem_nhdsGT b.mem.1)).exists
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hh.2.le
    (show ContinuousOn i.law.l (Icc x b.low) from fun _ hz =>
      (i.law.slope _ ⟨hh.1.trans_le hz.1,hz.2.trans b.mem.2.le⟩).continuousAt.continuousWithinAt)
    ⟨b.below.le,hx.le⟩
  refine ⟨u,⟨hh.1.trans_le hu.1,hu.2.lt_of_ne ?_⟩,he⟩
  rintro rfl
  exact b.below.ne he

include g in
theorem cutoff (hup : a.σ = -1 → a.D/29 ≤ a.j) : ∃ c ∈ Ico 0 b.low,
    (∀ x ∈ Ioc 0 b.low, c ≤ x → deriv i.law.l x ≤ 0) ∧
    (∀ x ∈ Ioo 0 c, gamma a.P < i.law.l x) ∧ (0 < c → ExtraCut a) := by
  by_cases hn : ∀ x ∈ Ioc 0 b.low, deriv i.law.l x ≤ 0
  · exact ⟨0,⟨le_rfl,b.mem.1⟩,fun x hx _ => hn x hx,by simp,by simp⟩
  push Not at hn
  obtain ⟨x,hx,hp⟩ := hn
  have hh := hx.2.lt_of_ne (by rintro rfl; rw [b.station] at hp; exact lt_irrefl _ hp)
  let t := b.bottom g
  have hreach (y : ℝ) (hy : y ∈ Ioc 0 b.low) : y ∈ Ioo 0 (i.b.ω B) :=
    i.reach ⟨hy.1,hy.2.trans b.mem.2.le⟩
  have hpos : 0 < a.lam₁ (i.b.z x) := by
    change 0 < deriv i.b.l x at hp
    rw [(i.b.ld g (hreach _ hx)).deriv] at hp
    exact (div_pos_iff_of_pos_right (a.Lpos _ (i.b.z_in (hreach _ hx)))).mp hp
  have he := t.extra (i.b.z_in (hreach _ hx)) (i.b.z_mono (hreach _ hx) b.reach hh) hpos hup
  obtain ⟨c,hc,hq⟩ := b.earlier g
  have hu := hreach c (Ioo_subset_Ioc_self hc)
  have hr := i.b.z_in hu
  have ht := i.b.z_mono hu b.reach hc.2
  have hd := (i.b.l_eq g hu).symm.trans hq
  refine ⟨c,Ioo_subset_Ico_self hc,?_,?_,fun _ => he⟩
  · intro y hy hh
    rcases hy.2.lt_or_eq with hk|rfl
    · have hv := hreach y hy
      have hw := t.after_zero hr ht hd (i.b.z_mono.monotoneOn hu hv hh) (i.b.z_mono hv b.reach hk)
      exact (i.b.ld g hv).deriv.trans_le ((div_neg_of_neg_of_pos hw (a.Lpos _ (i.b.z_in hv))).le)
    · exact b.station.le
  · intro y hy
    have hv := hreach _ ⟨hy.1,(hy.2.trans hc.2).le⟩
    exact (t.before_zero hr ht hd (i.b.z_in hv) (i.b.z_mono hv hu hy.2)).trans_eq (i.b.l_eq g hv).symm

/-- All height conditions left after the physical coefficient
and motion estimates. -/
def Tests (l : ℝ) : Prop :=
  (∀ y ∈ Ioc b.low i.leg.fold.H, 0 < i.law.W y) ∧
  ∃ u ∈ Ioo b.low i.leg.fold.H, l ≤ i.law.l u ∧ i.law.l u ≤ 1/4 ∧
    (∀ y ∈ Ioo b.low u, i.law.Original y) ∧ (∀ y ∈ Icc u i.leg.fold.H, i.law.ξ y < i.law.D y*i.law.W y)

include g in
theorem rising {l : ℝ} (h : b.Tests l) (ht : 1/4 < i.law.l i.leg.fold.H) :
    ∃ v : Leg.Rising i.law, v.low = b.low ∧ l ≤ i.law.l v.cut := by
  obtain ⟨hf,u,hu,hc,hq,h₀,h₁⟩ := h
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hu.2.le (show ContinuousOn i.law.l (Icc u i.leg.fold.H)
    from fun _ hx => (i.law.slope _ ⟨(b.mem.1.trans hu.1).trans_le hx.1,hx.2⟩).continuousAt.continuousWithinAt)
    ⟨hq,ht.le⟩
  have h' := hz.2.lt_of_ne (by rintro rfl; exact ht.ne' he)
  exact ⟨⟨b.low,u,z,b.mem.1,hu.1,hz.1,h',he,fun _ hx =>
    i.b.smooth g 3 (i.reach ⟨b.mem.1.trans hx.1,hx.2⟩),
    fun _ hx => (b.ascending g hx).1,fun _ hx => (b.ascending g hx).2,hf,h₀,h₁⟩,rfl,hc⟩

end Valley
variable {Mi Me ti te : ℝ → ℝ} (u : Stage p a (-1) B Mi ti E (te E) d)
  (e : Stage p a 1 a.cap Me te E (te E) d)

theorem turn_below (g : a.Regular) : e.leg.F.C.a e.leg.F.C.τ < gamma a.P :=
  e.turn.trans_lt (sub_pos.mp (e.b.deficit_pos g (e.reach (right_mem_Ioc.mpr e.leg.fold.pos))))

theorem lower_input (g : a.Regular) (ho : Changes u.v.v e.v.v) :
    ∃ x ∈ Ioc 0 u.leg.fold.H, u.law.l x < e.leg.F.C.a e.leg.F.C.τ := by
  by_contra! hn
  obtain ⟨s,hs,_,_,x,hx,h⟩ := Motion.ordered u.leg e.leg ho
  have he := e.leg.visits.response.forward u.leg.visits.response le_rfl
    ⟨hs.1.trans hx.1,hx.2⟩ (by simp) (by
      intro t ht
      have hk : t ∈ Ioo 0 (te E) := ⟨ht.1,ht.2.trans_lt hx.2⟩
      change e.leg.visits.input t ≤ u.leg.visits.input t
      rw [u.input_at hk]
      exact (Visits.slope_max (fun _ h => e.outer_curvature g h) (e.leg.visits.out_mem hk)).trans
        (hn _ (u.heightOf_pos (Ioo_subset_Ico_self hk))))
  exact h.not_ge he.1

/-- The high-slope sign criterion with only the two inner tests
on the rising branch still to check. -/
theorem valley_certificate (g : a.Regular) (hm : Mi E = Me E) (ho : Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h) (hu : a.σ = -1 → a.D/29 ≤ a.j)
    (tests : ∀ b : u.Valley, u.law.l b.low < e.leg.F.C.a e.leg.F.C.τ →
      b.Tests (e.leg.F.C.a e.leg.F.C.τ)) : Nonempty (FlightComparison (iteratedDeriv 3 (Me-Mi) E)) := by
  have h₁ := e.turn_below g
  have h₂ : gamma a.P ≤ 1/4 := sub_le_self _ (by positivity)
  rw [←u.leg.turn_slope,u.turn] at ht
  obtain ⟨x,hx,hv⟩ := u.lower_input e g ho
  obtain ⟨b⟩ := u.valley g (h₂.trans_lt ht) hx (hv.trans h₁)
  obtain ⟨r,hr,hh⟩ := b.rising g (tests b ((b.minimum g hx).trans_lt hv)) ht
  obtain ⟨c,hc,hn,hg,hb⟩ := b.cutoff g hu
  let q : Shape u e := ⟨r,hh,c,⟨hc.1,hc.2.le.trans_eq hr.symm⟩,
    by rw [hr]; exact fun _ h => b.minimum g ⟨h.1,h.2.trans b.mem.2.le⟩,
    by rw [hr]; exact hn,fun _ h => (h₁.trans (hg _ h)).le⟩
  have hd := q.speed g (fun _ h => (g.gamma_pos.trans (hg _ h)).le)
  have hs := q.stop g hm ho (fun _ => hd) (q.stationary hb)
  exact ⟨(q.comparison g he hm ho (fun _ => hd) hs).projected.visits.flight⟩

theorem valley_sign (g : a.Regular) (hm : Mi E = Me E) (ho : Changes u.v.v e.v.v)
    (he : e.Restoring) (ht : 1/4 < u.v.v.slope u.v.v.h) (hu : a.σ = -1 → a.D/29 ≤ a.j)
    (tests : ∀ b : u.Valley, u.law.l b.low < e.leg.F.C.a e.leg.F.C.τ →
      b.Tests (e.leg.F.C.a e.leg.F.C.τ)) : iteratedDeriv 3 (Me-Mi) E < 0 := by
  obtain ⟨q⟩ := u.valley_certificate e g hm ho he ht hu tests
  exact q.sign

end Stage

end FourCycles.Jacobi
