module

public import FourCycles.ObliqueWall
public import FourCycles.ObliqueStages
public import FourCycles.OrderedFour

@[expose] public section

/-!
# Angular data above the larger damping root

The residue bound and the upper projection cap both refer
to the same orbit whose passages form the two stages.
-/

noncomputable section
namespace FourCycles.Oblique.Upper
open Set Response Return Jacobi
variable (u : Upper) (hb : 0 < u.b)

theorem angular_extra (h : u.p.q < u.a/(3*u.a+2)) :
    (u.angular hb).v < ((u.angular hb).H-1)/(2*(u.angular hb).H) := by
  change (1+u.a)*u.p.q/u.B < (u.a+1-1)/(2*(u.a+1))
  have ha := u.a_gt
  rw [lt_div_iff₀ (by linarith)] at h
  rw [div_lt_div_iff₀ u.B_pos (by linarith)]
  unfold B Oblique.B
  linarith only [h]

theorem angular_upper (hw : 0 < u.w) (hg : Paired.gap u.p) (hμ : 2/9 < slope u.p u.a) :
    3 < (u.angular hb).H ∧ 1/3 < u.angle ∧ u.angle < (u.angular hb).v₀ := by
  have hc := (u.residues hb (ε := 1) (by simpa)).1
  rw [one_mul,←u.angular_J hb,u.angular_slope] at hc
  have ht : 2/9 < gamma u.P := by linarith
  have hp := u.P_pos
  have ha := u.a_gt
  have hh : 3 < u.P := by
    unfold gamma at ht
    have hi : 1/(4*u.P^2) < (1:ℝ)/36 := by linarith
    rw [div_lt_iff₀ (by positivity)] at hi
    nlinarith
  have hv := u.angular_slope
  have hu : 1/3 < u.angle := by nlinarith only [hv,hμ,sq_nonneg (u.angle-1/3)]
  refine ⟨?_,hu,?_⟩
  · change 3 < u.a+1
    unfold P at hh; linarith
  change (1+u.a)*u.p.q/u.B < (u.a+1)*u.b/(u.P*(u.b+1))
  rw [div_lt_div_iff₀ u.B_pos (by positivity)]
  have he := u.b_gt hw (u.y_lt hg)
  change (1+2*u.p.q)⁻¹*u.p.q*u.P < u.b at he
  rw [mul_assoc,inv_mul_lt_iff₀ u.q_den] at he
  have h₁ := mul_lt_mul_of_pos_left he (show 0 < u.a+1 by linarith)
  unfold P B Oblique.B at *
  linarith only [h₁]

theorem angular_size (hw : 0 < u.w) (w : (u.params hb).UpperContact u.orient)
    (hcap : u.a*w.n < (1+u.a)*(u.params hb).K) :
    u.b < u.P/5 ∧ (u.angular hb).V < (u.angular hb).ρ*(u.angular hb).c/(u.angular hb).H := by
  obtain ⟨_,hj,_,_,hi,he⟩ := u.contact_bounds hb w hcap
  have hh := hi.trans he
  have hp : 0 < u.a := zero_lt_one.trans u.a_gt
  have hH : 0 < u.a+1 := by linarith
  have hd : u.delta hb = (u.angular hb).c/(u.angular hb).H := by
    unfold delta Jacobi.Angular.c
    rw [u.orient_plus hw,DoubleParams.k,u.q_eq hb]
    change 1*((u.params hb).L/(1- -u.a))-1*(u.params hb).U*(u.b*(u.a-u.b)/(u.a+1)) =
      ((u.a+1)*((u.params hb).L/(u.a+1))-(u.a+1-(u.b+1))*(u.b*(u.params hb).U))/(u.a+1)
    rw [show 1- -u.a = u.a+1 by ring]
    field_simp; ring
  rw [u.orient_plus hw,one_mul,u.K_eq hb,hd] at hh
  refine ⟨hj,?_⟩
  rw [Jacobi.Angular.ρ,ite_eq_right (show (u.angular hb).σ ≠ 1 by norm_num [angular])]
  change u.b*(u.params hb).V < (u.b+1)/(u.a+1-1)*(u.angular hb).c/(u.angular hb).H
  calc
    _ < u.b*((1+1/u.b)*((u.angular hb).c/(u.angular hb).H)/u.a) := mul_lt_mul_of_pos_left hh hb
    _ = _ := by rw [add_sub_cancel_right]; field_simp

theorem angular_regular (hw : 0 < u.w) (hg : Paired.gap u.p) (hμ : 2/9 < slope u.p u.a)
    (w : (u.params hb).UpperContact u.orient) (hcap : u.a*w.n < (1+u.a)*(u.params hb).K)
    (hw' : 0 < (u.angular hb).wall) : (u.angular hb).Regular := by
  obtain ⟨_,hB,hV,_⟩ := u.residues hb (ε := 1) (by simpa)
  simp only [one_mul] at hB hV
  obtain ⟨hj,hs⟩ := u.angular_size hb hw w hcap
  refine ⟨?_,fun _ => u.angular_upper hb hw hg hμ,?_,mul_pos hb hB,mul_pos hb hV,hs,hw'⟩
  · change u.b+1 < 2*(u.a+1- -1)/5
    unfold P at hj; linarith
  intro h; norm_num [angular] at h

theorem projection_within (g : (u.angular hb).Regular)
    {L : Loop u.p.field} (v : u.Pair hb L) :
    v.rows.h - (u.params hb).K < (u.angular hb).row 1 (u.angular hb).cap := by
  rw [g.outer_row,ite_eq_right (show (u.angular hb).σ ≠ 1 by norm_num [angular])]
  have ha : 0 < u.a := zero_lt_one.trans u.a_gt
  have hcap := u.cap_of_pair hb v le_rfl
  change _ < (u.b+1)/(u.b*(u.a+1-1))
  calc
    _ < (u.params hb).K / u.a := (lt_div_iff₀ ha).mpr (by linarith only [hcap])
    _ = _ := by rw [u.K_eq hb,add_sub_cancel_right]; field_simp

theorem extra_of_plus (hr : u.r = plus u.p) (hC : crit u.p < u.p.C)
    (hq : aMinus u.p * u.p.q < 1-2*u.p.q ∨ u.p.q < 1/5) :
    (u.angular hb).v < ((u.angular hb).H-1)/(2*(u.angular hb).H) := by
  apply u.angular_extra
  rcases hq with h|h
  · rw [show u.a = Oblique.a u.p by simp [a,Oblique.a,hr]]
    exact (reflected_test _ u.ha.2.1 hC).mp h
  exact h.trans ((lt_div_iff₀ (by linarith only [u.a_gt])).mpr (by linarith only [u.a_gt]))

theorem packet (hr : u.r = plus u.p) (hC : crit u.p < u.p.C)
    (hμ : 2/9 < μ u.p) (hb' : 3*Oblique.P u.p/22 < u.b)
    (hq' : aMinus u.p * u.p.q < 1-2*u.p.q ∨ u.p.q < 1/5)
    {P : ℝ → ℝ} {r : ℝ} (hc : u.p.contactAt P r) :
    ∃ (L : Loop u.p.field) (v : u.Pair hb L)
      (s : EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T),
      ReturnAt u.p.field (range L.z) P r ∧
      Nonempty (Jacobi.DataPair s.i.M s.o.M (EnergyArc.loss s.i) (EnergyArc.loss s.o) v.E) := by
  have hplus := u.plus_sign hC hr
  have hu : used u.p u.r := .inl hr
  have hq := u.p.saddleRange_of_positive u.ha.1 u.q_pos (by linarith [u.ha.2.1.2.1])
  have hg := Saddle.gap_of_neutral _ u.ha hC (Saddle.neutral_of_contact hq hc)
  obtain ⟨L,v,⟨m,hy,hm,hs⟩,hP,⟨s⟩⟩ := u.marked_pair hb hu hC hc
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := hc
  obtain ⟨w,_,z,hz,he⟩ := u.neutral_contact hb hu hC hg hm hy hs hP ht.tangent
  let e := u.change hb
  have ha' : e.map z ∈ range (e.tour L).z := by rw [e.tour_range L]; exact mem_image_of_mem _ hz
  obtain ⟨t,hz'⟩ := ha'
  have hh : w.n ≤ v.rows.h := ((congrArg Prod.snd hz').trans he).symm.trans_le (v.rows.all t).2
  refine ⟨L,v,s,hP,?_⟩
  have ha : u.a = Oblique.a u.p := by simp [Upper.a,Oblique.a,hr]
  have hμ' : 2/9 < slope u.p u.a := by rw [ha]; exact hμ
  have hm' : 3*(u.angular hb).P/22 < (u.angular hb).m := by
    change 3*(2*u.a-1)/22 < u.b
    rw [ha]
    exact hb'
  have oldY (t : ℝ) : 0 < (L.z t).2 :=
    Confinement.upper_orbit hP.periodic hs hm.1.1 hy (mem_range_self t)
  have g := u.angular_regular hb hplus hg hμ' w (u.cap_of_pair hb v hh) (u.wall hb v oldY)
  have hl := u.ordinary_floor hb v s hplus hP.smooth ht
  obtain ⟨h₁,h₂⟩ := v.times.2 (u.scale_plus hb hplus)
  let i := v.lowerData s.i (u.below hb v hl) h₁.symm
  let o := v.upperData s.o (u.above hb v) h₂.symm
  have hi : i.v.h < (u.params hb).K-1 := by rw [i.height]; exact sub_lt_sub_left hl _
  have ho : o.v.h < (u.angular hb).row 1 (u.angular hb).cap := by
    rw [o.height]; exact u.projection_within hb g v
  obtain ⟨tt,td,_⟩ := s.third hP.smooth ht
  exact (u.frame hb).dataPair g (fun _ => ⟨hm',u.extra_of_plus hb hr hC hq'⟩) i o
    (u.middle hb).symm (neg_neg 1).symm rfl (u.middle hb).symm (neg_neg 1).symm (neg_neg 1).symm
    hi ho tt td (u.exterior_increases hb v s hplus)

end FourCycles.Oblique.Upper
