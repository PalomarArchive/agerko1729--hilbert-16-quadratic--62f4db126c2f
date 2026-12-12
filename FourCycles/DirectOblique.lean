module

public import FourCycles.PoleShifted
public import FourCycles.ReflectedOblique
public import FourCycles.DoubleWall

@[expose] public section

/-!
# Direct comparisons in the positive oblique direction

At high limiting slope the shifted power test uses the
physical cap and the lower bound on the separation of
the two angular walls.
-/

namespace FourCycles.Oblique.Upper

open Set Response Return PoleBasis.Projected DoubleParams.PoleCoordinate

noncomputable section

variable (u : Upper) (hb : 0<u.b)

theorem plus_eq (hr : u.r=plus u.p) : u.a=Oblique.a u.p := by simp [a,Oblique.a,hr]

theorem shifted_index (hr : u.r=plus u.p) (hC : crit u.p<u.p.C) (hg : Paired.gap u.p)
    (hl : 2/9<μ u.p) (hu : u.b≤3*u.P/22) : 10/3<u.a := by
  have h := (Oblique.b₀_gt _ u.ha.2.1 hC hl).trans (u.b₀_lt_b hr hC hg)
  rw [Oblique.P,←u.plus_eq hr] at h
  have hy := (div_lt_iff₀ (by linarith [u.a_gt] : 0<u.a+4)).mp (h.trans_le hu)
  change u.P < _ at hy
  apply lt_of_mul_lt_mul_left _ u.P_pos.le
  nlinarith only [hy]

theorem ratio_eq (hw : 0<u.w) :
    ratio u.a u.b₀*(u.params hb).L = (u.params hb).γ-2/9 := by
  have ha := u.a_gt
  have hq := u.q_pos
  have hB := u.B_pos
  have hP := u.P_pos
  have ht := u.t_pos
  have hs : 0<u.a+u.p.q := by linarith
  have hu : 1+u.b₀=u.p.t*u.B := by
    unfold b₀ P B Oblique.B
    linarith only [u.p.t_mul u.q_den.ne']
  have hv : u.a-u.b₀=u.p.t*(u.a+u.p.q) := by
    unfold b₀ P
    linear_combination -u.a*(u.p.t_mul u.q_den.ne')
  have he : u.a-1-2*u.b₀=u.p.t*u.w := by
    unfold b₀ P w Oblique.w
    linear_combination (1-u.a)*(u.p.t_mul u.q_den.ne')
  rw [u.L_eq hb,u.gamma_eq hb,PoleBasis.Projected.ratio,hu,hv,he]
  field_simp
  unfold P
  ring

theorem ratio_bound (hr : u.r=plus u.p) (hC : crit u.p<u.p.C) (hg : Paired.gap u.p)
    (hl : 2/9<μ u.p) (hu : u.b≤3*u.P/22) :
    (u.params hb).γ-2/9 ≤ ratio u.a u.b*(u.params hb).L := by
  have ha := u.shifted_index hr hC hg hl hu
  have hw := u.plus_sign hC hr
  have ht := u.t_pos
  have hp := u.P_pos
  have hq := u.q_pos
  have h₀ : 0<u.b₀ := mul_pos (mul_pos ht hq) hp
  have h₁ : u.b₀≤u.b := by
    have h := (u.b₀_lt_b hr hC hg).le
    simpa only [b₀,Oblique.b₀,P,Oblique.P,u.plus_eq hr] using h
  have h₂ : 0<u.a-u.b := by unfold P at hu; linarith
  have h₃ : 0<u.a-1-2*u.b := by unfold P at hu; linarith
  have h₄ : 0<u.a-2 := by linarith
  have h₅ : 0<u.a-u.b₀ := by linarith
  have h₆ : 0<u.a-1-2*u.b₀ := by linarith
  have hrs := (u.residues hb (ε:=1) (by simpa using hw)).1
  rw [←u.ratio_eq hb hw]
  apply mul_le_mul_of_nonneg_right _ (by linarith only [hrs])
  unfold PoleBasis.Projected.ratio
  gcongr

theorem upper_shifted (hr : u.r=plus u.p) (hC : crit u.p<u.p.C) (hg : Paired.gap u.p)
    (hl : 2/9<μ u.p) (hu : u.b≤3*u.P/22) (hc : (u.params hb).poleMix.valid)
    {M τ : ℝ → ℝ} {E T r : ℝ}
    (d : (upperSide (u.params hb).chart (u.params hb).K).Data M τ E T)
    (hcap : T < (u.params hb).K/u.a) (he : r=τ E) :
    ∃ f : d.v.Folding, Cubic.Ordinary.Exterior (d.wave f he) (2/9) := by
  let p := u.params hb
  have ht := d.v.pos.trans_eq d.height
  have b := outer_band (u.regular hb) le_rfl (ht.trans hcap)
  have hs : 0<(upperSide p.chart p.K).e := zero_lt_one
  have ha := u.shifted_index hr hC hg hl hu
  have hA := zero_lt_one.trans u.a_gt
  have h₁ : p.poleMix.a=u.a := by change -(u.params hb).q=_; rw [u.q_eq hb,neg_neg]
  have h₂ : p.poleMix.b=u.b := u.gapScale_eq hb
  refine ⟨b.fold d hcap,b.ordinary d hcap he hs le_rfl ?_⟩
  intro x hx
  have hy := b.outward d hcap he hs hx
  have h' := hx
  rw [b.wave_top] at h'
  have hr' := b.rev.interior ⟨h'.1,h'.2.trans_lt (b.top d hcap).2⟩
  have hY : b.Y x ≤ p.K+p.K/u.a := by
    change p.K+1*b.rev.x x≤_
    simpa using (add_le_add_left hr'.2.le p.K)
  have ht : 1<b.Y x := (b.row ⟨h'.1,h'.2.trans_lt (b.top d hcap).2⟩).1
  have hZ : u.a*u.b/(u.a+1+u.b)≤b.Z x := by
    change _ ≤ 1/(b.Y x-1)
    apply (div_le_div_iff₀ (by positivity) (sub_pos.mpr ht)).mpr
    have hm : u.a*u.b*(p.K+p.K/u.a-1) = 1*(u.a+1+u.b) := by
      rw [show p.K=1+1/u.b from u.K_eq hb]
      field_simp
      ring
    rw [←hm]
    gcongr
  have h := mix_shifted p.poleMix hc (by rw [h₁]; exact ha.le)
    (by rw [h₁,h₂]; exact hu) (by rw [h₁,h₂]; exact hZ) (z:=b.Z x) hy
  have hv := u.ratio_bound hb hr hC hg hl hu
  have hm : p.γ-2/9 ≤ ratio p.poleMix.a p.poleMix.b*p.poleMix.value 0 := by
    rw [h₁,h₂,origin_value (u.regular hb)]
    exact hv
  exact h.extend (sub_le_sub_left hm _)

include hb in
theorem ordinary_direct (hr : u.r=plus u.p) (hC : crit u.p<u.p.C)
    (hl : μ u.p≤2/9 ∨ u.b≤3*Oblique.P u.p/22)
    {P : ℝ → ℝ} {r : ℝ} (hc : u.p.contactAt P r) : DirectPair P r := by
  have hu : used u.p u.r := Or.inl hr
  have hw := u.plus_sign hC hr
  have hq := u.p.saddleRange_of_positive u.ha.1 u.q_pos (by linarith [u.ha.2.1.2.1])
  have hg := Saddle.gap_of_neutral _ u.ha hC (Saddle.neutral_of_contact hq hc)
  have hm := u.signed_mix hb hu hC hg hc
  rw [u.orient_plus hw,PoleBasis.Mix.scale_one] at hm
  obtain ⟨hL,_,hV,_⟩ := u.residues hb (ε := 1) (by simpa using hw)
  simp only [one_mul] at hL hV
  have heq : μ u.p=(u.params hb).γ-(u.params hb).L := by
    rw [μ,←u.plus_eq hr]
    exact u.direction_slope hb
  obtain ⟨L,v,hfloor,hP,⟨s⟩⟩ := u.ordinary_pair hb hu hC hc
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := hc
  obtain ⟨h₁,h₂⟩ := v.times.2 (u.scale_plus hb hw)
  let i := v.lowerData s.i (u.below hb v hfloor) h₁.symm
  let o := v.upperData s.o (u.above hb v) h₂.symm
  have tt := (s.third hP.smooth ht).1
  obtain ⟨k,hk,f,hf⟩ : ∃ k ≤ (u.params hb).γ, ∃ f : o.v.Folding, Cubic.Ordinary.Exterior (o.wave f tt) k := by
    rcases le_or_gt (μ u.p) (2/9) with hv|hv
    · exact ⟨μ u.p,by linarith only [heq,hL],upper_ordinary (u.regular hb) hm hv heq o tt⟩
    have hu' := hl.resolve_left hv.not_ge
    rw [Oblique.P,←u.plus_eq hr] at hu'
    have hcap := u.cap_of_pair hb v le_rfl
    have hc' : v.rows.h-(u.params hb).K < (u.params hb).K/u.a :=
      (lt_div_iff₀ (zero_lt_one.trans u.a_gt)).mpr (by linarith only [hcap])
    exact ⟨2/9,by linarith only [heq,hL,hv],u.upper_shifted hb hr hC hg hv hu' hm o hc' tt⟩
  obtain ⟨g,hg'⟩ := lower_general (u.regular hb) hV hm i (sub_lt_sub_left hfloor _) rfl
  obtain ⟨K,d,hi⟩ := hg' k hk
  have hp := return_transfer (MI := s.i.M) (MO := s.o.M) (χ := s.χ)
    (by rw [s.initial]; exact s.i.smooth_map.of_le le_top)
    (by rw [s.initial]; exact s.o.smooth_map.of_le le_top) s.smooth hP.smooth
    s.regular s.passages.increasing s.identity ht.fixed ht.tangent ht.flat
  rw [s.initial] at hp
  exact s.compared (Cubic.Ordinary.direct (Cubic.Ordinary.of_data o f tt)
    (Cubic.Ordinary.of_data i g rfl) hf hi (s.o.smooth_map.of_le le_top)
    (s.i.smooth_map.of_le le_top) hp.1 hp.2.1 hp.2.2.1)
end
end FourCycles.Oblique.Upper
