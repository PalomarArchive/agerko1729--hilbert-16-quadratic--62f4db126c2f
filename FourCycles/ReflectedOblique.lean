module

public import FourCycles.PolePeak
public import FourCycles.PoleReference
public import FourCycles.ObliqueArcs
public import FourCycles.CubicReflected
public import FourCycles.PhysicalPassages

@[expose] public section

/-! # Reflected oblique comparison at a physical threefold contact (§12.7) -/

namespace FourCycles.Oblique.Upper
open Set Response Return
noncomputable section

variable (u : Upper) (hb : 0<u.b)

theorem reflected_restore {L : Loop u.p.field} (v : u.Pair hb L)
    (hw : u.w < 0) {m : Plane} (hm : u.p.field.attractingFocus m)
    (hy : 0 < m.2) (hs : Surrounds (range L.z) m) :
    ∀ x ∈ Ioo v.rows.l (u.params hb).K, 0 < (u.params hb).R x := by
  let e := u.change hb
  let q := u.params hb
  let H := e.tour L
  have hH : ∀ s, 0 < (H.z s).2 := fun s => v.rows.low.trans_le (v.rows.all s).1
  have hm' := (u.mark_location hb hm hy).2 hw
  have he : Surrounds (range H.z) (e.map m) := by
    rw [e.tour_range L]
    exact Conjugacy.surrounds_map e.map hs
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span H (Perko.Chart.hor_T q.chart)
  have ht : (H.z s.a).2 ≤ (H.z (v.rows.u v.rows.l)).2 := by
    simpa only [Perko.Chart.height] using s.lo (v.rows.u v.rows.l)
  have hl := ht.trans_eq (v.rows.uy _ (left_mem_Icc.mpr v.rows.lh.le))
  have hr := (Perko.Chart.restoring_signs (p := q.chart) H hH s (e.map m) he
    (e.equilibrium hm.1.1)).1
  exact fun x hx => hr x ⟨hl.trans hx.1.le,hx.2.trans hm'⟩

theorem direction_slope : slope u.p u.a = (u.params hb).γ - (u.params hb).L := by
  unfold DoubleParams.γ DoubleParams.L
  rw [u.q_eq hb,u.C_eq hb]
  change (u.a+1)*u.p.q*(1+u.a*u.p.q)/u.B^2 = _
  ring

include hb in
theorem reflected_direct (hr : u.r=minus u.p) (hC : crit u.p < u.p.C)
    (ha : 1-2*u.p.q ≤ aMinus u.p*u.p.q) {P : ℝ → ℝ} {r : ℝ}
    (hc : u.p.contactAt P r)
    : DirectPair P r := by
  have hu : used u.p u.r := Or.inr ⟨hr,hC,ha⟩
  have hw := u.minus_sign hr
  have hq := u.p.saddleRange_of_positive u.ha.1 u.q_pos (by linarith [u.ha.2.1.2.1])
  have hg := Saddle.gap_of_neutral _ u.ha hC (Saddle.neutral_of_contact hq hc)
  have hm := u.signed_mix hb hu hC hg hc
  rw [u.orient_minus hw] at hm
  obtain ⟨hL,_,hV,_⟩ := u.residues hb (ε := -1) (by simpa using hw)
  have heq := u.direction_slope hb
  have hμ := (slope_bounds u.p u.ha.2.1 (zero_lt_one.trans u.a_gt)).2
  have hlow : 2/9 ≤ slope u.p u.a := by
    apply (slope_test u.p u.ha.2.1 (zero_lt_one.trans u.a_gt)).2.mpr
    simpa [aMinus,Upper.a,hr] using ha
  obtain ⟨L,v,⟨m,hy,hfocus,hs⟩,hP,⟨s⟩⟩ := u.marked_pair hb hu hC hc
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := hc
  have hl := u.reflected_floor hb v hw hfocus hy hs
  obtain ⟨h₁,h₂⟩ := v.times.1 (u.scale_minus hb hw)
  let i := v.upperData s.i (u.above hb v) h₁.symm
  let o := v.lowerData s.o (u.below hb v hl) h₂.symm
  have tt := (s.third hP.smooth ht).1
  obtain ⟨f,hf⟩ := DoubleParams.PoleCoordinate.upper_reflected (u.regular hb) hm hlow hμ heq i rfl
  obtain ⟨g,K,d,hg'⟩ := DoubleParams.PoleCoordinate.lower_reflected (u.regular hb)
    (by linarith only [hV]) hm o (sub_lt_sub_left hl _)
    (by simpa using u.reflected_restore hb v hw hfocus hy hs)
    (show (u.params hb).γ ≤ slope u.p u.a by linarith only [heq,hL]) tt
  have hp := return_transfer (MI := s.i.M) (MO := s.o.M) (χ := s.χ)
    (by rw [s.initial]; exact s.i.smooth_map.of_le le_top)
    (by rw [s.initial]; exact s.o.smooth_map.of_le le_top) s.smooth hP.smooth
    s.regular s.passages.increasing s.identity ht.fixed ht.tangent ht.flat
  rw [s.initial] at hp
  exact s.compared (Cubic.Reflected.direct (Cubic.Reflected.of_data i f rfl)
    (Cubic.Reflected.of_data o g tt) hf hg' (s.i.smooth_map.of_le le_top)
    (s.o.smooth_map.of_le le_top) hp.1 hp.2.1 hp.2.2.1)

end
end FourCycles.Oblique.Upper

namespace FourCycles.Oblique

theorem reflected_direct {p : Params} (hp : p.admissible) (hC : crit p < p.C)
    (ha : 1-2*p.q ≤ aMinus p*p.q) {P : ℝ → ℝ} {r : ℝ} (hc : p.contactAt P r) :
    DirectPair P r := by
  obtain ⟨u,rfl,hr⟩ := upper_exists p hp hC (r := minus p) (.inr ⟨rfl,hC,ha⟩)
  have hq := u.p.saddleRange_of_positive u.ha.1 u.q_pos (by linarith [u.ha.2.1.2.1])
  have hg := Saddle.gap_of_neutral _ u.ha hC (Saddle.neutral_of_contact hq hc)
  exact u.reflected_direct (u.b_pos_of_used hg (.inr ⟨hr,hC,ha⟩) hC) hr hC ha hc

end FourCycles.Oblique
