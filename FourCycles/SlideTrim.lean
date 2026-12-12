module

public import FourCycles.SlideMatches
public import FourCycles.SlideTurn

@[expose] public section

/-!
# Trimming a sign pattern before the second damping root

The return duration falls past the second root. Where it is
positive every zero of the normalized gap there is strictly
upward. Thus both separated sublevel points can be chosen
strictly before the second root.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Slide
variable {g i e : Graph} {w : Clock} {x t a b c h y z : ℝ}

theorem Graph.Regular.ratio_smooth (hr : g.Regular x) (hE : 0<g.E x) (hN : 0<g.N x) :
    DifferentiableAt ℝ g.path.z x := by
  have he := (speed_d hE).comp x hr.E.differentiableAt.hasDerivAt
  have hn := (speed_d hN).comp x hr.N.differentiableAt.hasDerivAt
  exact ((he.sub hn).div (he.add hn) (by dsimp [speed]; positivity)).differentiableAt

theorem Graph.Regular.gap_smooth (hr : g.Regular x) (hE : 0<g.E x) (hN : 0<g.N x)
    (hu : Unit w (g.duration x)) : DifferentiableAt ℝ (gap g.path w) x :=
  (hr.ratio_smooth hE hN).sub (hu.value.differentiableAt.comp x hr.τ.differentiableAt)

/-- At equal speed ratio a positive target advance implies a loss of energy. -/
theorem energy_loss (ht : 0<t) (hE : 0<g.E x) (hN : 0<g.N x)
    (ha : 0 < A t (g.path.z x)) : g.N x < g.E x := by
  by_contra! hn
  have hi : 0 < speed (g.E x) := by unfold speed; positivity
  have hj : 0 < speed (g.N x) := by unfold speed; positivity
  have hk : speed (g.E x) ≤ speed (g.N x) := Real.sqrt_le_sqrt (by linarith)
  let z := g.path.z x
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) (add_pos hi hj).le
  have hz' : -1 < z := (lt_div_iff₀ (add_pos hi hj)).mpr (by linarith)
  have he := e_pos t
  have hp : 0 < 1+z := by linarith
  have hm : 0 < 1-z := by linarith
  have hr : (Slide.e t)^2 ≤ 1 := by rw [e_sq]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have h₁ : 1 ≤ (1-z)/(1+z) := (one_le_div hp).mpr (by linarith)
  have h₂ : (Slide.e t)^2*(1+z)/(1-z) ≤ 1 :=
    (div_le_one hm).mpr (by linarith only [mul_le_mul_of_nonneg_right hr hp.le,hz])
  exact ha.not_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*z ≤ 0)
    (sub_nonneg.mpr (h₂.trans h₁))) he.le)

theorem Graph.Regular.rising_contact (hr : g.Regular x) (hE : 0<g.E x) (hN : 0<g.N x)
    (ht : 0<g.duration x) (hd : deriv g.duration x < 0) (hu : Unit w (g.duration x))
    (hh : gap g.path w x=0) : 0 < deriv (gap g.path w) x := by
  have heq : g.path.z x=w.z (g.duration x) := sub_eq_zero.mp hh
  have hm := hr.motion hN (energy_loss ht hE hN (heq.symm ▸ hu.advance))
  have hi := hm.time.deriv
  change deriv g.duration x = _ at hi
  have hn := neg_of_mul_neg_right (hi ▸ hd) hm.pos.le
  rw [neutral hm hu hh]
  exact mul_pos (div_pos (mul_pos hm.pos hu.advance) hu.pos) (sub_pos.mpr (hn.trans hu.pos))

/-- Cut the rightmost point back, preserving a middle point of
positive gap. The duration need not be positive elsewhere. -/
theorem trim {d : ℝ} (hab : a<b) (hbc : b<c) (hh : gap g.path w a ≤ 0)
    (hm : 0 < gap g.path w b) (hr : gap g.path w c ≤ 0) (ht : 0<g.duration c)
    (reg : ∀ x ∈ Icc a c, g.Regular x) (en : ∀ x ∈ Icc a c, 0 < g.E x ∧ 0 < g.N x)
    (drop : ∀ x ∈ Icc a c, d ≤ x → deriv g.duration x < 0)
    (unit : ∀ t>0, Unit w t) :
    ∃ r ∈ Icc a c, r<d ∧ pattern (gap g.path w) a r := by
  have hPat {x : ℝ} (hx : b < x) (hy : gap g.path w x ≤ 0) : pattern (gap g.path w) a x :=
    ⟨a,b,x,le_rfl,hab,hx,le_rfl,hh,hm,hy⟩
  rcases lt_or_ge c d with hcd | hdc
  · exact ⟨c,⟨(hab.trans hbc).le,le_rfl⟩,hcd,hPat hbc hr⟩
  let s := max b d
  have hs : s ∈ Icc a c := ⟨hab.le.trans (le_max_left _ _),max_le hbc.le hdc⟩
  have sub : Icc s c ⊆ Icc a c := Icc_subset_Icc_left hs.1
  have anti : AntitoneOn g.duration (Icc s c) := by
    apply StrictAntiOn.antitoneOn
    exact strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => (reg x (sub hx)).τ.continuousAt.continuousWithinAt)
      (fun x hx => drop x (sub (interior_subset hx)) ((le_max_right _ _).trans (interior_subset hx).1))
  have pos (x : ℝ) (hx : x ∈ Icc s c) : 0 < g.duration x :=
    ht.trans_le (anti hx ⟨hs.2,le_rfl⟩ hx.2)
  have smooth (x : ℝ) (hx : x ∈ Icc s c) :=
    (reg x (sub hx)).gap_smooth (en x (sub hx)).1 (en x (sub hx)).2 (unit _ (pos x hx))
  have rise (x : ℝ) (hx : x ∈ Icc s c) :=
    (reg x (sub hx)).rising_contact (en x (sub hx)).1 (en x (sub hx)).2 (pos x hx)
      (drop _ (sub hx) ((le_max_right _ _).trans hx.1)) (unit _ (pos x hx))
  have hlow : gap g.path w s ≤ 0 := by
    rcases hs.2.eq_or_lt with he | hl
    · rwa [he]
    by_contra! h
    exact hr.not_gt (Excursion.upcross hl smooth rise h.le)
  have hb : b<d := by
    by_contra! h
    rw [show s=b from max_eq_left h] at hlow
    exact hm.not_ge hlow
  have hsd : s=d := max_eq_right hb.le
  have hneg : ∀ᶠ x in 𝓝[<] s, gap g.path w x < 0 := by
    rcases hlow.lt_or_eq with h | h
    · exact ((smooth s ⟨le_rfl,hs.2⟩).continuousAt.eventually_mem (Iio_mem_nhds h)).filter_mono nhdsWithin_le_nhds
    have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos (rise s ⟨le_rfl,hs.2⟩ h) h
    filter_upwards [self_mem_nhdsWithin,hv.filter_mono nhdsWithin_le_nhds] with x hx hv
    rw [sign_neg (sub_neg.mpr hx),sign_eq_neg_one_iff] at hv
    exact hv
  have ho : ∀ᶠ x in 𝓝[<] s, x ∈ Ioo b s := Ioo_mem_nhdsLT (hb.trans_eq hsd.symm)
  obtain ⟨x,hx,h⟩ := (ho.and hneg).exists
  exact ⟨x,⟨(hab.trans hx.1).le,hx.2.le.trans hs.2⟩,hx.2.trans_eq hsd,hPat hx.1 h.le⟩

theorem between_peak {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b < c)
    (hf : ∀ x ∈ Icc a c, DifferentiableAt ℝ f x)
    (ha : f a=0) (hb : f b=0) (hc : f c=0) (h₁ : 0 ≤ deriv f a) (h₂ : deriv f b ≠ 0) :
    ∃ y ∈ Ioo a c, 0 < f y ∧ deriv f y=0 := by
  have hm : ∃ x ∈ Ioo a c, 0 < f x := by
    rcases lt_or_gt_of_ne h₂ with hl | hl
    · have he : a < b := hab.lt_of_ne (fun e => hl.not_ge (e ▸ h₁))
      have hh := eventually_nhdsWithin_sign_eq_of_deriv_neg hl hb
      have hj : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b := Ioo_mem_nhdsLT he
      obtain ⟨x,hx,hk⟩ := (hj.and (hh.filter_mono nhdsWithin_le_nhds)).exists
      rw [sign_pos (sub_pos.mpr hx.2),sign_eq_one_iff] at hk
      exact ⟨x,⟨hx.1,hx.2.trans hbc⟩,hk⟩
    have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos hl hb
    have hj : ∀ᶠ x in 𝓝[>] b, x ∈ Ioo b c := Ioo_mem_nhdsGT hbc
    obtain ⟨x,hx,hk⟩ := (hj.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    rw [sign_pos (sub_pos.mpr hx.1),sign_eq_one_iff] at hk
    exact ⟨x,⟨hab.trans_lt hx.1,hx.2⟩,hk⟩
  obtain ⟨x,hx,hp⟩ := hm
  obtain ⟨y,hy,hym⟩ := isCompact_Icc.exists_isMaxOn ⟨x,Ioo_subset_Icc_self hx⟩
    (fun k hk => (hf k hk).continuousAt.continuousWithinAt)
  have ht := hp.trans_le (hym (Ioo_subset_Icc_self hx))
  have hl : a < y := hy.1.lt_of_ne (fun he => ht.ne' (he ▸ ha))
  have hr : y < c := hy.2.lt_of_ne (fun he => ht.ne' (he.symm ▸ hc))
  exact ⟨y,⟨hl,hr⟩,ht,(hym.isLocalMax (Icc_mem_nhds hl hr)).deriv_eq_zero⟩

def upMatch (i e : Graph) (h x : ℝ) : Prop :=
  ∃ y ∈ Ioo 0 h, e.E y=i.E x ∧ e.N y=i.N x ∧ e.duration y ≤ i.duration x

theorem upMatch.read (hx : upMatch i e h x) (hi : i.Regular x)
    (he : ∀ t ∈ Ioo 0 h, e.Regular t) (ho : Face e.path h) :
    D i e h x=0 ∧ 0 ≤ deriv (D i e h) x ∧ 0 < i.duration x := by
  obtain ⟨y,hy,hm,hn,hd⟩ := hx
  obtain ⟨hh,ht⟩ := matched_d hi he hy hm
  rw [hh,hn,sub_self,ht.deriv]
  exact ⟨rfl,mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hd))) hi.e.le,
    (ho.pos _ hy).trans_le hd⟩

theorem trim_matches {d : ℝ} (hab : a ≤ b) (hbc : b < c)
    (ha : upMatch i e h a) (hb : b ∈ roots i e h) (hc : upMatch i e h c)
    (hi : ∀ x ∈ Icc a c, i.Regular x) (he : ∀ t ∈ Ioo 0 h, e.Regular t)
    (en : ∀ x ∈ Icc a c, 0 < i.E x ∧ 0 < i.N x)
    (drop : ∀ x ∈ Icc a c, d ≤ x → deriv i.duration x < 0) (ho : Face e.path h)
    (unit : ∀ t>0, Unit (target e.path h) t) :
    ∃ r ∈ Icc a c, r<d ∧ pattern (gap i.path (target e.path h)) a r := by
  have had := (hab.trans_lt hbc).le
  let f := D i e h
  have brack (x : ℝ) (hx : x ∈ Icc a c) : ∃ y ∈ Ioo 0 h, e.E y=i.E x := by
    obtain ⟨u,hu,hu',_⟩ := ha
    obtain ⟨v,hv,hv',_⟩ := hc
    have hm := (regular_inc (convex_Icc _ _) hi).monotoneOn
    have hs : i.E x ∈ Icc (e.E u) (e.E v) := by
      rw [hu',hv']
      exact ⟨hm ⟨le_rfl,had⟩ hx hx.1,hm hx ⟨had,le_rfl⟩ hx.2⟩
    have hvu := ((regular_inc (convex_Ioo _ _) he).le_iff_le hu hv).mp (hs.1.trans hs.2)
    have sub : Icc u v ⊆ Ioo 0 h := fun _ h => ⟨hu.1.trans_le h.1,h.2.trans_lt hv.2⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hvu
      (fun t ht => (he t (sub ht)).E.continuousAt.continuousWithinAt) hs
    exact ⟨t,sub ht,he⟩
  have step (x : ℝ) (hx : x ∈ Icc a c) : DifferentiableAt ℝ f x ∧
      ∃ y ∈ Ioo 0 h, e.E y=i.E x ∧ f x=e.N y-i.N x ∧
      (0 ≤ deriv f x ↔ e.path.t y ≤ i.path.t x) ∧
      (deriv f x=0 → e.path.t y=i.path.t x) := by
    obtain ⟨y,hy,hE⟩ := brack x hx
    obtain ⟨hN,hs⟩ := matched_d (hi _ hx) he hy hE
    refine ⟨hs.differentiableAt,y,hy,hE,hN,?_,?_⟩
    · rw [hs.deriv,mul_nonneg_iff_of_pos_right (hi _ hx).e,sub_nonneg,Real.exp_le_exp,neg_le_neg_iff]
      rfl
    · rw [hs.deriv]
      intro hzero
      exact neg_inj.mp (Real.exp_injective (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
        (hi _ hx).e.ne')))

  obtain ⟨h₁,h₁',_⟩ := ha.read (hi a ⟨le_rfl,had⟩) he ho
  obtain ⟨h₂,h₂'⟩ := simple (hi b ⟨hab,hbc.le⟩) he hb
  obtain ⟨h₃,h₃',ht⟩ := hc.read (hi c ⟨had,le_rfl⟩) he ho
  obtain ⟨y,hy,hm,hd⟩ := between_peak hab hbc (fun x hx => (step x hx).1) h₁ h₂ h₃ h₁' h₂'
  obtain ⟨hn,hp⟩ := signs ho (fun x hx => ⟨(en _ hx).1,(en _ hx).2,(step x hx).2⟩)
  exact trim hy.1 hy.2 (hn _ ⟨le_rfl,had⟩ h₁ h₁') (hp y (Ioo_subset_Icc_self hy) hm hd)
    (hn _ ⟨had,le_rfl⟩ h₃ h₃') ht hi en drop unit

end FourCycles.Slide
