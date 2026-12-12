module

public import FourCycles.ObliqueArcs
public import FourCycles.SlopeDuration

@[expose] public section

/-!
# The signed traversal at a second root

In the two-root chart, the slope discriminant in the row variation
is the cube of the signed damping coefficient times one quarter
minus the ordinary force slope.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles

noncomputable section
open Response Return

namespace Response.Side

variable {c : Perko.Chart} {s : Side c} {M τ : ℝ → ℝ} {E d : ℝ} {z : ℝ → Plane}

/-- Signed continuation up to the turn without any assumption on
the damping sign. -/
structure SignedTrial (s : Side c) (M τ : ℝ → ℝ) (E h : ℝ) where
  v : Traversal M τ E (fun _ => True)
  height : v.h = h
  drag : v.a = s.a
  force : v.b = s.b
  stop : DX v.Y (E,v.out v.h) = 0
  simple : DX v.V (E,v.out v.h) ≠ 0
  restoring : s.b h < 0

theorem b_neg (s : Side c) (x : ℝ) (hp : 0 < s.y x) (hn : s.e*c.R (s.y x) < 0) : s.b x < 0 := by
  rw [b,mul_right_comm]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero (s.weight_ne _))) hp

def trial (w : s.Excursion z d (fun _ => True)) (v : s.Bundle M E z d)
    (hc : ContDiffAt ℝ 2 τ E) (hm : deriv M =ᶠ[𝓝 E] fun x => Real.exp (-τ x)) :
    s.SignedTrial M τ E w.h := by
  have hh := right_mem_Icc.mpr w.pos.le
  have ht := w.ob hh
  have hy : (v.p (E,w.out w.h)).2 = s.y w.h := by rw [v.ref _ ht, w.oy _ hh]
  have hp : 0 < (v.p (E,w.out w.h)).2 := by rw [hy]; exact w.high _ hh
  have h := s.turn (v.smooth _ ht) hp (v.ode _ ht)
    (by rw [v.ref _ ht,w.rest]) (by rw [hy]; exact w.restoring)
  exact ⟨v.traversal w hc hm,rfl,rfl,rfl,h.1,h.2.2,s.b_neg _ (w.high _ hh) w.restoring⟩

end Response.Side

namespace Response.ChartPair

variable {F : Field} {c : Perko.Chart} {a : Conjugacy F c.field} {l : EnergyLine F}
  {m : ℝ} {L : Loop F} (v : Response.ChartPair a l m L)
  {T : ℝ} (u : EnergyArc l v.E v.H T)

def upperTrial (ht : a.scale*v.U = T) :
    (upperSide c m).SignedTrial u.M (EnergyArc.loss u) v.E (v.rows.h-m) := by
  let w := v.upper.forward (test := fun _ => True) (fun _ _ => True.intro) zero_lt_one
  let z := fun t => (a.tour L).z (t+v.upper.u 0)
  have h₀ : z 0 = a.map (l.side 1 v.E) := by simp only [z,zero_add,v.upper_times.1,v.begin_visit]
  have hd : a.scale * (v.upper.d 0 - v.upper.u 0) = T := by
    rw [v.upper_times.1,v.upper_times.2]; exact ht
  exact Side.trial w (Side.bundle a v.energies v.analytic u v.energies_pos.1 v.energies_pos.2
    ((a.tour L).ode.shift _) h₀ hd)
    ((EnergyArc.smooth_loss u v.energies_pos.1 v.energies_pos.2).of_le le_top)
    (EnergyArc.multiplier u v.energies_pos.1 v.energies_pos.2)

def lowerTrial (ht : a.scale*v.D = T) :
    (lowerSide c m).SignedTrial u.M (EnergyArc.loss u) v.E (m-v.rows.l) := by
  let w := v.lower.forward (test := fun _ => True) (fun _ _ => True.intro) zero_lt_one
  let z := fun t => (a.tour L).z (t+v.lower.u 0)
  have h₀ : z 0 = a.map (l.side 1 v.E) := by simp only [z,zero_add,v.lower_times.1,v.begin_visit]
  have hd : a.scale * (v.lower.d 0 - v.lower.u 0) = T := by
    rw [v.lower_times.1,v.lower_times.2,sub_right_comm]; exact ht
  exact Side.trial w (Side.bundle (s := lowerSide c m) a v.energies v.analytic u
    v.energies_pos.1 v.energies_pos.2 ((a.tour L).ode.shift _) h₀ hd)
    ((EnergyArc.smooth_loss u v.energies_pos.1 v.energies_pos.2).of_le le_top)
    (EnergyArc.multiplier u v.energies_pos.1 v.energies_pos.2)

end Response.ChartPair

namespace DoubleParams
variable (p : DoubleParams) (s : Response.Side p.chart) {x : ℝ}

theorem weight_eq {y : ℝ} (hy : 0 < y) : s.weight y = s.k * (p.S y / y) := by
  have he : Real.log y * (1 - p.q) = -p.chart.q * Real.log y + Real.log y := by
    change _ = -p.q * _ + _
    ring
  simp only [Response.Side.weight,S,k,Real.rpow_def_of_pos hy,he,Real.exp_add,Real.exp_log hy,
    mul_div_cancel_right₀ _ hy.ne']

theorem drag_eq (hp : p.regular) (hy : 0 < s.y x) : s.a x = s.e * s.k * p.Fd (s.y x) := by
  rw [Response.Side.a, p.damping_eq hp hy.ne',p.weight_eq s hy,Fd]
  ring

theorem restoring_eq (hy : 0 < s.y x) : s.b x = s.e * s.k^2 * p.force (s.y x) := by
  rw [Response.Side.b, p.weight_eq s hy,force,R]
  ring

theorem slope_discriminant (hp : p.regular) (hy : 0 < s.y x)
    (h₁ : s.y x ≠ 1) (hK : s.y x ≠ p.K) :
    discriminant s.a s.b x = s.a x^3 * (1/4 - p.slope (s.y x)) := by
  have hd : HasDerivAt s.y s.e x := by
    exact (((hasDerivAt_id' x).const_mul s.e).const_add s.m).congr_deriv (mul_one _)
  have he : s.b =ᶠ[𝓝 x] fun t => s.a t * s.k * p.D (s.y t) := by
    filter_upwards [hd.continuousAt.eventually_const_lt hy,hd.continuousAt.eventually_ne h₁,
      hd.continuousAt.eventually_ne hK] with t ht ht₁ htK
    rw [p.restoring_eq s ht,p.drag_eq s hp ht,p.force_eq ht₁ htK]
    ring
  have ha := ((s.smooth_a hy).differentiableAt (by simp)).hasDerivAt
  have hb := (((ha.mul_const s.k).mul ((p.D_deriv hp hy h₁ hK).comp x hd)).congr_of_eventuallyEq he).deriv
  rw [discriminant,he.eq_of_nhds,hb,p.drag_eq s hp hy]
  simp only [Function.comp_apply]
  ring

end DoubleParams

namespace Response.Side.SignedTrial
variable {M τ : ℝ → ℝ} {E h : ℝ} {p : DoubleParams} {s : Response.Side p.chart}
  (v : s.SignedTrial M τ E h) (hp : p.regular)
include hp v

theorem ordinary (hs : s.a 0 = 0) (h₀ : s.b 0 < 0)
    (had : ∀ x ∈ Ioo 0 h, 0 < s.a x)
    (hslope : ∀ x ∈ Ioo 0 h, 0 < s.y x ∧ s.y x ≠ 1 ∧ s.y x ≠ p.K ∧ p.slope (s.y x) < 1/4) :
    0 < deriv τ E := by
  have hh := v.v.ordinary
  rw [v.drag,v.force,v.height] at hh
  refine hh hs h₀ v.restoring had ?_
  intro x hx
  obtain ⟨hy,h₁,h₂,h₃⟩ := hslope x hx
  rw [p.slope_discriminant s hp hy h₁ h₂]
  exact mul_pos (pow_pos (had x hx) _) (sub_pos.mpr h₃)

theorem second {l : ℝ} (hl : 0 < l) (hr : l ≤ h) (hs : s.a l = 0) (h₀ : s.b l < 0)
    (had : ∀ x ∈ Ioo 0 l, 0 < s.a x)
    (hcross : ∀ x ∈ Ioo l h, s.a x < 0)
    (hslope : ∀ x ∈ Ioo l h, 0 < s.y x ∧ s.y x ≠ 1 ∧ s.y x ≠ p.K ∧ p.slope (s.y x) < 1/4) :
    deriv τ E < 0 := by
  rcases hr.eq_or_lt with he | hr
  · apply v.v.touching _ _ v.stop v.simple
    · rwa [v.drag,v.height,← he]
    · rwa [v.drag,v.height,← he]
  have hh := v.v.crossing (l := l)
  rw [v.drag,v.force,v.height] at hh
  refine hh hl hr hs h₀ v.restoring had hcross ?_
  intro x hx
  obtain ⟨hy,h₁,h₂,h₃⟩ := hslope x hx
  rw [p.slope_discriminant s hp hy h₁ h₂]
  exact mul_neg_of_neg_of_pos (Odd.pow_neg (by decide) (hcross x hx)) (sub_pos.mpr h₃)

end Response.Side.SignedTrial

namespace DoubleParams
variable (p : DoubleParams) (hp : p.regular)
include hp

theorem Fd_sign {y : ℝ} (hy : 0 < y) :
    (y < 1 ∨ p.K < y → 0 < p.Fd y) ∧
    (1 < y → y < p.K → p.Fd y < 0) := by
  constructor
  · intro he
    have hs : 0 < p.A y := by
      rcases he with he | he
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr (he.trans hp.1))
      · exact mul_pos (sub_pos.mpr (hp.1.trans he)) (sub_pos.mpr he)
    exact div_pos (mul_pos hs (p.S_pos hy)) (pow_pos hy _)
  · intro hl hr
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hl) (sub_neg.mpr hr)) (p.S_pos hy))
      (pow_pos hy _)

theorem restoring_sign (hu : 0 < p.U) (hv : 0 < p.V) :
    0 < p.chart.R 1 ∧ p.chart.R p.K < 0 := by
  have hK := sub_pos.mpr hp.1
  exact ⟨(div_pos_iff_of_pos_right hK).mp hu,neg_pos.mp ((div_pos_iff_of_pos_right hK).mp hv)⟩

end DoubleParams

namespace DoubleParams

variable (p : DoubleParams) (hp : p.regular) (hu : 0 < p.U) (hv : 0 < p.V)
  {M τ : ℝ → ℝ} {E h : ℝ}

include hp hu hv in
theorem exterior_variation (w : (upperSide p.chart p.K).SignedTrial M τ E h)
    (hs : ∀ y ∈ Ioo p.K (p.K+h), p.slope y < 1/4) : 0 < deriv τ E := by
  let s := upperSide p.chart p.K
  have hk := zero_lt_one.trans hp.1
  have hy (x : ℝ) : s.y x = p.K+x := by simp [s,Side.y,upperSide]
  have h₀ : s.y 0 = p.K := by rw [hy,add_zero]
  have hh : 0 < s.y 0 := h₀.symm ▸ hk
  have hsign := (p.restoring_sign hp hu hv).2
  have h₁ : s.a 0 = 0 := by rw [p.drag_eq s hp hh,h₀]; simp [Fd,A]
  have h₂ : s.b 0 < 0 := s.b_neg 0 hh (by rw [h₀]; simpa only [s,upperSide,one_mul] using hsign)
  apply w.ordinary hp h₁ h₂
  · intro x hx
    have he : p.K < s.y x := by rw [hy]; exact lt_add_of_pos_right _ hx.1
    have hd := (p.Fd_sign hp (hk.trans he)).1 (.inr he)
    change 0 < s.a x
    rw [p.drag_eq s hp (hk.trans he)]
    simpa only [s,upperSide,one_mul] using hd
  · intro x hx
    have he : s.y x ∈ Ioo p.K (p.K+h) := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    exact ⟨hk.trans he.1, (hp.1.trans he.1).ne', he.1.ne', hs _ he⟩

include hp hu hv in
theorem opposite_variation (w : (lowerSide p.chart p.K).SignedTrial M τ E h)
    (hh : p.K-1 ≤ h) (hl : h < p.K)
    (hs : ∀ y ∈ Ioo (p.K-h) 1, p.slope y < 1/4) : deriv τ E < 0 := by
  let s := lowerSide p.chart p.K
  have hy (x : ℝ) : s.y x = p.K-x := by simp [s,Side.y,lowerSide,sub_eq_add_neg]
  have h₀ : s.y (p.K-1) = 1 := by rw [hy,sub_sub_cancel]
  have hpos : 0 < s.y (p.K-1) := by rw [h₀]; exact zero_lt_one
  have hsign := (p.restoring_sign hp hu hv).1
  have h₁ : s.a (p.K-1) = 0 := by rw [p.drag_eq s hp hpos,h₀]; simp [Fd,A]
  have h₂ := s.b_neg _ hpos (by rw [h₀]; simpa only [s,lowerSide,neg_one_mul,neg_neg_iff_pos] using hsign)
  apply w.second hp (sub_pos.mpr hp.1) hh h₁ h₂
  · intro x hx
    have he : s.y x ∈ Ioo 1 p.K := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    have hp' := zero_lt_one.trans he.1
    have hd := (p.Fd_sign hp hp').2 he.1 he.2
    change 0 < s.a x
    rw [p.drag_eq s hp hp']
    simpa only [s,lowerSide,mul_one,neg_one_mul,neg_pos] using hd
  · intro x hx
    have he : s.y x ∈ Ioo 0 1 := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    have hd := (p.Fd_sign hp he.1).1 (.inl he.2)
    change s.a x < 0
    rw [p.drag_eq s hp he.1]
    simpa only [s,lowerSide,mul_one,neg_one_mul,neg_neg_iff_pos] using hd
  · intro x hx
    have he : s.y x ∈ Ioo (p.K-h) 1 := by rw [hy]; constructor <;> linarith [hx.1,hx.2]
    exact ⟨(sub_pos.mpr hl).trans he.1, he.2.ne, (he.2.trans hp.1).ne, hs _ he⟩

end DoubleParams

namespace Oblique.Upper

variable (u : Upper) (hb : 0 < u.b) {L : Loop u.p.field} (v : u.Pair hb L)

theorem cap_of_pair {y : ℝ} (hy : y ≤ v.rows.h) : u.a*y < (1+u.a)*(u.params hb).K := by
  have hp (t : ℝ) : 0 < (((u.change hb).tour L).z t).2 := v.rows.low.trans_le (v.rows.all t).1
  have ha : (u.params hb).q < 0 := by rw [u.q_eq hb]; linarith [u.a_gt]
  have hc := DoubleParams.projection_cap (u.regular hb) ha ((u.change hb).tour L) hp (v.rows.u v.rows.h)
  have he : (((u.change hb).tour L).z (v.rows.u v.rows.h)).2 = v.rows.h :=
    v.rows.uy _ (right_mem_Icc.mpr v.rows.lh.le)
  rw [u.q_eq hb,neg_neg,sub_neg_eq_add,he] at hc
  exact (mul_le_mul_of_nonneg_left hy (zero_lt_one.trans u.a_gt).le).trans_lt hc

variable {P : ℝ → ℝ} {r : ℝ} (s : EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T)

theorem exterior_increases (hw : 0 < u.w) : 0 < deriv (EnergyArc.loss s.o) v.E := by
  have hs := u.residues hb (ε := 1) (by simpa using hw)
  simp only [one_mul] at hs
  have ht := (v.times.2 (u.scale_plus hb hw)).2
  apply (u.params hb).exterior_variation (u.regular hb) hs.2.1 hs.2.2.1 (v.upperTrial s.o ht.symm)
  intro y hy
  exact (u.exterior_slope hb hw (zero_lt_one.trans ((u.regular hb).1.trans hy.1))
    (.inr hy.1) (u.cap_of_pair hb v (by linarith [hy.2]))).trans ((u.params hb).gamma_lt (u.regular hb))

include s in
/-- Triple contact excludes both touching and crossing the second
damping root on the marked side in the ordinary upper chart. -/
theorem ordinary_floor (hw : 0 < u.w) (hs : ContDiffAt ℝ 3 P r) (hc : Contact P r) :
    1 < v.rows.l := by
  have h₁ := u.exterior_increases hb v s hw
  have he := (s.third hs hc).2.1
  by_contra! hl
  have hu := u.residues hb (ε := 1) (by simpa using hw)
  simp only [one_mul] at hu
  have ht := (v.times.2 (u.scale_plus hb hw)).1
  have h₂ : deriv (EnergyArc.loss s.i) v.E < 0 := by
    apply (u.params hb).opposite_variation (u.regular hb) hu.2.1 hu.2.2.1 (v.lowerTrial s.i ht.symm)
      (by linarith) (sub_lt_self _ v.rows.low)
    intro y hy
    exact (u.exterior_slope hb hw (by linarith [hy.1,v.rows.low]) (.inl hy.2)
      (u.cap_of_pair hb v (hy.2.trans ((u.regular hb).1.trans v.middle.2)).le)).trans
      ((u.params hb).gamma_lt (u.regular hb))
  linarith only [he,h₁,h₂]

theorem ordinary_pair (hu : used u.p u.r) (hC : crit u.p < u.p.C) (hc : u.p.contactAt P r) :
    ∃ L : Loop u.p.field, ∃ v : u.Pair hb L, 1 < v.rows.l ∧
      ReturnAt u.p.field (range L.z) P r ∧ Nonempty (EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T) := by
  obtain ⟨L,v,hfloor,hP,⟨s⟩⟩ := u.chart_pair hb hu hC hc
  refine ⟨L,v,?_,hP,⟨s⟩⟩
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul u.orient_pos.ne') with hw | hw
  · exact hfloor hw
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := hc
  exact u.ordinary_floor hb v s hw hP.smooth ht

end Oblique.Upper

end
end FourCycles
