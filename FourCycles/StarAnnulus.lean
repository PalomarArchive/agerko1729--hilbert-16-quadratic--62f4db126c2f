module

public import FourCycles.AnalyticRay
public import FourCycles.Disk
public import FourCycles.Isolation
public import FourCycles.StarTransport
public import FourCycles.Trapping

@[expose] public section

/-! # Geometry of the trapping annuli in the auxiliary examples -/

namespace FourCycles.Barriers
open Set Rotation
noncomputable section

namespace Data
variable (A : Data)

def annulus (lo hi : ℝ) : Set Plane :=
  {z | A.radius z.1 z.2 ≤ R ∧ A.P z.1 z.2 ∈ Icc (lo^2) (hi^2)}

def bandOpen (lo hi : ℝ) : Set Plane :=
  {z | A.radius z.1 z.2 < R ∧ A.P z.1 z.2 ∈ Ioo (lo^2) (hi^2)}

theorem continuous_radius : Continuous (fun z : Plane => A.radius z.1 z.2) := by
  unfold radius I
  fun_prop

theorem continuous_P : Continuous (fun z : Plane => A.P z.1 z.2) := by
  have he (i : ℕ) (p : Row) : Continuous (fun z : Plane => ev i p z.1 z.2) := by
    induction i with
    | zero => exact continuous_const
    | succ n ih => exact (continuous_fst.mul ih).add (continuous_const.mul (continuous_snd.pow _))
  unfold P
  exact (((((((he _ _).add (he _ _)).add (he _ _)).add (he _ _)).add (he _ _)).add
    (he _ _)).add (he _ _)).div_const _

theorem annulus_compact (hA : A.Good) (lo hi : ℝ) : IsCompact (A.annulus lo hi) := by
  have hc : IsClosed (A.annulus lo hi) :=
    (isClosed_le A.continuous_radius continuous_const).inter (isClosed_Icc.preimage A.continuous_P)
  apply ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).of_isClosed_subset hc
  intro z hz
  have ha := A.axes z.1 z.2 hA (Real.sqrt_nonneg _) (A.radius_sq hA z.1 z.2)
  exact ⟨abs_le.mp (ha.1.trans hz.1),abs_le.mp (ha.2.1.trans hz.1)⟩

theorem band_interior (lo hi : ℝ) : A.bandOpen lo hi ⊆ interior (A.annulus lo hi) :=
  interior_maximal (fun _ hz => ⟨hz.1.le,Ioo_subset_Icc_self hz.2⟩)
    ((isOpen_lt A.continuous_radius continuous_const).inter (isOpen_Ioo.preimage A.continuous_P))

theorem field_zero (s : ℝ) : (A.field s).eval 0 = 0 := by
  simp [field, Field.eval, Poly.eval]

theorem nonvanishing (hA : A.Good) {s : ℝ} (hs : s ≠ 0) {z : Plane}
    (hpos : 0 < A.radius z.1 z.2) (hb : A.radius z.1 z.2 ≤ R) :
    wedge z ((A.field s).eval z) ≠ 0 := by
  have hc := A.clockwise z.1 z.2 hA hpos hb (A.radius_sq hA z.1 z.2)
  rw [field_eval]
  unfold wedge
  convert! mul_ne_zero hs hc.ne using 1
  ring

theorem annulus_turns (hA : A.Good) {lo hi s : ℝ} (hs : s ≠ 0) (hl : 0 < lo) :
    Turns (A.field s) (A.annulus lo hi) := fun _ hz =>
  A.nonvanishing hA hs (A.radius_pos hA _ _ ((sq_pos_of_pos hl).trans_le hz.2.1)) hz.1

theorem radius_lt (hA : A.Good) {lo hi : ℝ} (hh : 0 < hi) (hR : hi ≤ R/2)
    {z : Plane} (hz : z ∈ A.annulus lo hi) : A.radius z.1 z.2 < R := by
  refine hz.1.lt_of_ne ?_
  intro he
  have lower := (A.estimates z.1 z.2 hA (by norm_num [R] : 0 < R) le_rfl
    (by rw [A.radius_sq hA,he])).1
  nlinarith only [lower,hh,hR,hz.2.2]

theorem strict_inward (hA : A.Good) {s lo hi : ℝ}
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi)
    {z : ℝ → Plane} {a b : ℝ} (hd : (A.field s).ArcODE z a b) (ha : z a ∈ A.annulus lo hi) :
    ∀ t ∈ Ioc a b, z t ∈ A.bandOpen lo hi := by
  have hu := fun t ht => (hd t ht).fst
  have hw := fun t ht => (hd t ht).snd
  simp only [field_eval] at hu hw
  exact A.trapped hA hl hlh hR hin hout hu hw (A.radius_lt hA (hl.trans hlh) hR ha) ha.2

theorem annulus_inward (hA : A.Good) {s lo hi : ℝ}
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    Inward (A.field s) (A.annulus lo hi) := fun hd ha t ht =>
  A.band_interior lo hi (A.strict_inward hA hl hlh hR hin hout hd ha t ht)

theorem radius_axis (x : ℝ) (hx : 0 ≤ x) : A.radius x 0 = x := by
  simp [radius,I,Real.sqrt_sq hx]

/-- The positive-axis section of this annulus is a nondegenerate interval.
Strict trapping at both ovals maps it to its interior. -/
theorem axis_section (hA : A.Good) {lo hi : ℝ} (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2) :
    ∃ l h : ℝ, 0 < l ∧ l < h ∧
      (∀ r ∈ Icc l h, (r,0) ∈ A.annulus lo hi) ∧
      (∀ z ∈ A.annulus lo hi, z ∈ ray → z.1 ∈ Icc l h) ∧
      (∀ z ∈ A.bandOpen lo hi, z ∈ ray → z.1 ∈ Ioo l h) := by
  have he : A.I 1 0 = 1 := by simp [I]
  obtain ⟨l,⟨hl',hlp⟩,_⟩ := A.ray_level 1 0 hA hl (hlh.le.trans hR) he
  obtain ⟨h,⟨hh',hhp⟩,_⟩ := A.ray_level 1 0 hA (hl.trans hlh) hR he
  have hf := A.ray_increasing 1 0 hA he
  simp only [mul_one,mul_zero] at hlp hhp hf
  have hll := Ioo_subset_Icc_self hl'
  have hhh := Ioo_subset_Icc_self hh'
  have hlt : l < h := (hf.lt_iff_lt hll hhh).mp (by rw [hlp,hhp]; nlinarith)
  refine ⟨l,h,hl'.1,hlt,?_,?_,?_⟩
  · intro x hx
    have hx' : x ∈ Icc 0 R := ⟨hll.1.trans hx.1,hx.2.trans hhh.2⟩
    refine ⟨by simpa [radius_axis _ _ hx'.1] using hx'.2, ?_⟩
    rw [← hlp,← hhp]
    exact ⟨hf.monotoneOn hll hx' hx.1,hf.monotoneOn hx' hhh hx.2⟩
  · rintro ⟨u,w⟩ ⟨hr,hp,hq⟩ ⟨hu,rfl⟩
    have hz : u ∈ Icc 0 R := ⟨hu.le,by simpa [radius_axis _ _ hu.le] using hr⟩
    exact ⟨(hf.le_iff_le hll hz).mp (hlp.trans_le hp),
           (hf.le_iff_le hz hhh).mp (hq.trans_eq hhp.symm)⟩
  · rintro ⟨u,w⟩ ⟨hr,hp,hq⟩ ⟨hu,rfl⟩
    have hz : u ∈ Icc 0 R := ⟨hu.le,by simpa [radius_axis _ _ hu.le] using hr.le⟩
    exact ⟨(hf.lt_iff_lt hll hz).mp (hlp.trans_lt hp),
           (hf.lt_iff_lt hz hhh).mp (hq.trans_eq hhp.symm)⟩

/-- Existence of a first return on the *whole closed section*, with
both endpoints returning strictly into the interior. -/
theorem returns (hA : A.Good) {s lo hi : ℝ} (hs : s ≠ 0)
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    ∃ l h : ℝ, 0 < l ∧ l < h ∧
      (∀ r ∈ Icc l h, (r,0) ∈ A.annulus lo hi) ∧
      (∀ z ∈ A.annulus lo hi, z ∈ ray → z.1 ∈ Icc l h) ∧
      ∃ f : ℝ → ℝ, MapsTo f (Icc l h) (Ioo l h) ∧
        ∀ r ∈ Icc l h, (A.field s).FirstHit ray (r,0) (f r,0) := by
  obtain ⟨l,h,hl',hh',ha,hb,hc⟩ := A.axis_section hA hl hlh hR
  have ht := A.annulus_turns (hi := hi) hA hs hl
  have hiv : Inward (A.field s) (A.annulus lo hi) := A.annulus_inward hA hl hlh hR hin hout
  have H (r : ℝ) : ∃ u : ℝ, r ∈ Icc l h → u ∈ Ioo l h ∧
      (A.field s).FirstHit ray (r,0) (u,0) := by
    by_cases hr : r ∈ Icc l h
    · have hrr : (r,0) ∈ ray := ⟨hl'.trans_le hr.1,rfl⟩
      obtain ⟨v,⟨hv,hvr⟩,hret⟩ := ht.first_hit (A.annulus_compact hA lo hi) hiv.traps (ha r hr) hrr
      have ho : v ∈ A.bandOpen lo hi := by
        obtain ⟨T,hT,z,hz,hz',hd,_⟩ := hret
        rw [← hz']
        exact A.strict_inward hA hl hlh hR hin hout hd (hz.symm ▸ ha r hr) T ⟨hT,le_rfl⟩
      refine ⟨v.1,fun _ => ⟨hc v ho hvr,?_⟩⟩
      rwa [show (v.1,0) = v from Prod.ext rfl hvr.2.symm]
    · exact ⟨0,fun hx => (hr hx).elim⟩
  choose f hf using H
  exact ⟨l,h,hl',hh',ha,hb,f,fun x hx => (hf x hx).1,fun x hx => (hf x hx).2⟩

/-- A point surrounded by an orbit in the ellipse lies in that ellipse,
using the horizontal ray directed away from the vertical axis. -/
theorem surrounded_radius {Γ : Orbit} (hΓ : ∀ z ∈ Γ, A.radius z.1 z.2 ≤ R)
    {z : Plane} (hz : Surrounds Γ z) : A.radius z.1 z.2 ≤ R := by
  let B : Frame := ⟨(0,-1),(1,0),by norm_num [wedge]⟩
  have H (e : ℝ) (he : e^2=1) (hsg : 0 ≤ z.1 * e) : A.radius z.1 z.2 ≤ R := by
    obtain ⟨t,ht,hh⟩ := B.surrounds_ray hz e he
    simp only [B,Frame.point,Frame.x,Frame.y,wedge, mul_one, zero_mul, mul_zero,
      neg_mul,one_mul,mul_neg,zero_sub,zero_add,add_zero,neg_neg] at hh
    refine le_trans ?_ (hΓ _ hh)
    unfold radius I
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_nonneg hsg ht.le, sq_nonneg (e*t)]
  rcases le_total 0 z.1 with hp|hn
  · exact H 1 (by norm_num) (by simpa)
  · exact H (-1) (by norm_num) (by simpa)

theorem annulus_surrounds (hA : A.Good) {s lo hi : ℝ} (hs : s ≠ 0) {Γ : Orbit}
    (hp : (A.field s).PeriodicOrbit Γ) (hsub : Γ ⊆ A.annulus lo hi) : Surrounds Γ 0 := by
  obtain ⟨z,hz,hsur,_⟩ := periodic_orbit_mark hp
  have hb := A.surrounded_radius (fun v hv => (hsub hv).1) hsur
  have he : A.radius z.1 z.2 = 0 := by
    by_contra hh
    have hpos : 0 < A.radius z.1 z.2 := (Real.sqrt_nonneg _).lt_of_ne (Ne.symm hh)
    exact A.nonvanishing hA hs hpos hb (by rw [hz.1]; simp [wedge])
  have ha := A.axes z.1 z.2 hA (Real.sqrt_nonneg _) (A.radius_sq hA _ _)
  have hez : z = 0 := Prod.ext (abs_nonpos_iff.mp (ha.1.trans_eq he))
    (abs_nonpos_iff.mp (ha.2.1.trans_eq he))
  exact hez ▸ hsur

theorem nest_in_annulus (hA : A.Good) {s lo hi : ℝ} (hs : s ≠ 0)
    (hl : 0 < lo) (hlh : lo < hi) (hR : hi ≤ R/2)
    (hin : A.Outward s lo) (hout : A.Outward (-s) hi) :
    ∃ Γ ∈ (A.field s).nest 0, Γ ⊆ A.bandOpen lo hi := by
  have hturn := A.annulus_turns (hi := hi) hA hs hl
  have hiv : Inward (A.field s) (A.annulus lo hi) := A.annulus_inward hA hl hlh hR hin hout
  obtain ⟨l,h,hl',hlh',haxis,hsec,f,hf,hret⟩ := A.returns hA hs hl hlh hR hin hout
  obtain ⟨hc,ha⟩ := analytic_hit hl' (A.field_zero s)
    (fun x hx => Ioo_subset_Icc_self (hf hx)) hret
    (fun x hx => hturn.transverse (haxis x hx) ⟨hl'.trans_le hx.1,rfl⟩)
  obtain ⟨Γ,hΓ,hsub⟩ := annulus_cycle (A.annulus_compact hA lo hi) hturn hiv
    hl' hlh' hsec haxis hf hret hc ha
  have hsub' := hsub.trans interior_subset
  refine ⟨Γ,⟨hΓ,A.field_zero s,A.annulus_surrounds hA hs hΓ.1 hsub'⟩,?_⟩
  obtain ⟨z,hz,_,_,rfl⟩ := hΓ.1
  rintro _ ⟨t,rfl⟩
  exact A.strict_inward hA hl hlh hR hin hout (a := t-1) (b := t)
    (fun x _ => hz x) (hsub' (mem_range_self _)) t ⟨by linarith,le_rfl⟩
end Data
end
end FourCycles.Barriers
