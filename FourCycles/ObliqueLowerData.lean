module

public import FourCycles.ObliqueWall
public import FourCycles.ObliqueStages
public import FourCycles.OrderedFour
public import FourCycles.NodeMean

@[expose] public section

/-!
# Angular data below the smaller damping root

The projection floor is applied at the equal-force pair and
at the actual extremum of the orbit.
-/

noncomputable section
namespace FourCycles.Oblique.Lower
open Set Response Return Jacobi DoubleParams
variable (u : Lower) (hb : 0 < u.b)

theorem angular_lower (hg : Paired.gap u.p) : 0 < (u.angular hb).k := by
  change 0 < 1*(u.P*((u.a-1)*u.p.q/u.B)/(u.a-1) - (u.b+1)/u.b)
  have ha : 0 < u.a-1 := by linarith only [u.a_gt]
  have he := u.b_gt u.w_pos (u.y_lt hg)
  rw [←u.identities.2.2.2] at he
  change (1+2*u.p.q)⁻¹*u.B < u.b at he
  rw [inv_mul_lt_iff₀ u.q_den] at he
  rw [one_mul,sub_pos,show u.P*((u.a-1)*u.p.q/u.B)/(u.a-1) = u.P*u.p.q/u.B by
    field_simp [u.B_pos.ne'],div_lt_div_iff₀ hb u.B_pos]
  unfold P B at *
  linarith only [he]

theorem angular_size (w : (u.params hb).LowerContact)
    (hl : 2*u.a-1 < u.P*w.l) : (u.angular hb).V < (u.angular hb).ρ*(u.angular hb).c/(u.angular hb).H := by
  have ha : 0 < u.a-1 := by linarith only [u.a_gt]
  obtain ⟨_,hu,hv,_⟩ := u.residues hb
  have hd : Node.delta (u.params hb) = (u.angular hb).c := by
    unfold Node.delta Angular.c
    rw [u.j_eq hb,u.q_eq hb]
    change _ = (u.a-1)*((u.params hb).L/(u.a-1))-(u.a-1-u.b)*(u.b*(u.params hb).V)
    rw [mul_div_cancel₀ _ ha.ne']; ring
  have hi := Node.contact_residue (u.params hb) (u.regular hb) (by rw [u.q_eq hb]; linarith) w
    hu hv (u.delta_pos hb) (by rw [u.q_eq hb]; exact hl)
  rw [u.q_eq hb,hd] at hi
  rw [Angular.ρ,ite_eq_left (show (u.angular hb).σ = 1 from rfl)]
  change u.b*(u.params hb).U < 2*u.b/(2*u.a+1)*(u.angular hb).c/(u.a-1)
  calc
    _ < u.b*(2/(2*u.a+1)*((u.angular hb).c/(u.a-1))) := mul_lt_mul_of_pos_left hi hb
    _ = _ := by ring

theorem angular_regular (hg : Paired.gap u.p) (hj : u.b < 2*(u.a-2)/5)
    (w : (u.params hb).LowerContact) (hl : 2*u.a-1 < u.P*w.l)
    (hw : 0 < (u.angular hb).wall) : (u.angular hb).Regular := by
  obtain ⟨_,hu,hv,_⟩ := u.residues hb
  refine ⟨?_,?_,fun _ => u.angular_lower hb hg,mul_pos hb hv,mul_pos hb hu,u.angular_size hb w hl,hw⟩
  · change u.b < 2*(u.a-1-1)/5
    linarith only [hj]
  intro h; norm_num [angular] at h

theorem floor_of_pair {L : Loop u.p.field} (v : u.Pair hb L) {x : ℝ} (hx : v.rows.l ≤ x) :
    2*u.a-1 < u.P*x := by
  let e := u.change hb
  have hs : ∀ t, 0 < ((e.tour L).z t).2 := by
    intro t
    have hh : (u.oriented hb).map (L.z (e.scale*t)) ∈ range ((u.oriented hb).tour L).z := by
      rw [(u.oriented hb).tour_range L]
      exact mem_image_of_mem _ (mem_range_self _)
    obtain ⟨s,he⟩ := hh
    have h := v.rows.low.trans_le (v.rows.all s).1
    rw [he,u.oriented_height hb] at h
    exact h
  obtain ⟨z,hz,hr⟩ := u.projected hb v (left_mem_Icc.mpr v.rows.lh.le)
  have hz' : e.map z ∈ range (e.tour L).z := by rw [e.tour_range L]; exact mem_image_of_mem _ hz
  obtain ⟨t,ht⟩ := hz'
  have hy : ((e.tour L).z t).2 = v.rows.l := (congrArg Prod.snd ht).trans hr
  have hq : 1/2 < (u.params hb).q := by rw [u.q_eq hb]; linarith [u.a_gt]
  have hf := DoubleParams.projection_floor (u.regular hb) hq (e.tour L) hs t
  rw [hy,u.q_eq hb] at hf
  exact hf.trans_le (mul_le_mul_of_nonneg_left hx u.P_pos.le)

theorem projection_within (g : (u.angular hb).Regular)
    {L : Loop u.p.field} (v : u.Pair hb L) :
    1-v.rows.l < (u.angular hb).row 1 (u.angular hb).cap := by
  rw [g.outer_row,ite_eq_left (show (u.angular hb).σ = 1 from rfl)]
  change 1-v.rows.l < 2/u.P
  rw [lt_div_iff₀ u.P_pos]
  have h := u.floor_of_pair hb v le_rfl
  unfold P at h ⊢
  linarith only [h]

theorem packet (hg : Paired.gap u.p) {P : ℝ → ℝ} {r : ℝ} (hc : u.p.contactAt P r) :
    ∃ (L : Loop u.p.field) (v : u.Pair hb L)
      (s : EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T),
      ReturnAt u.p.field (range L.z) P r ∧
      Nonempty (Jacobi.DataPair s.i.M s.o.M (EnergyArc.loss s.i) (EnergyArc.loss s.o) v.E) := by
  obtain ⟨m,Γ,hy,hm,_,hs,hP,ht⟩ := hc
  obtain ⟨hj,w,hw,hw'⟩ := u.neutral_contact hb hm hy hs hP ht.tangent
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,_⟩ := hP.multiplier
  let L : Loop u.p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : range L.z = Γ := hΓ
  let e := u.oriented hb
  have hp (s : ℝ) : 0 < ((e.tour L).z s).2 := by
    change 0 < ((u.oriented hb).map (L.z (e.scale*s))).2
    rw [u.oriented_height hb]
    exact u.scaled_pos hb hP.periodic hm.1 hy hs (.inl (hL ▸ mem_range_self (e.scale*s)))
  obtain ⟨a⟩ := visits (e.tour L) hp (e.tour_primitive L hno)
  have bound {x : ℝ} (hx : x ∈ (fun z => ((u.change hb).map z).2) '' Γ) : x ∈ Icc a.l a.h := by
    obtain ⟨z,hz,rfl⟩ := hx
    have h : e.map z ∈ range (e.tour L).z := by rw [e.tour_range L,hL]; exact mem_image_of_mem _ hz
    obtain ⟨t,he⟩ := h
    simpa only [he,e,u.oriented_height hb] using a.all t
  let v : u.Pair hb L := ⟨a, ⟨(bound hw).1.trans_lt w.low, w.inner.trans_le (bound hw').2⟩,
    (u.rep hb).smooth, Side.pull_line _ (u.rep hb) _⟩
  rw [← hL] at hs hP
  obtain ⟨s⟩ := v.pair hP hno
  refine ⟨L,v,s,hP,?_⟩
  have oldY (t : ℝ) : 0 < (L.z t).2 :=
    Confinement.upper_orbit hP.periodic hs hm.1.1 hy (mem_range_self t)
  have g := u.angular_regular hb hg hj w (u.floor_of_pair hb v (bound hw).1) (u.wall hb v oldY)
  have hh := u.ordinary_cap hb v s hm hy hs hP ht
  let i := u.marked hb v s hh
  let o := u.opposite hb v s
  have hi : i.v.h < (u.params hb).K-1 := by rw [i.height]; exact sub_lt_sub_right hh _
  have ho : o.v.h < (u.angular hb).row 1 (u.angular hb).cap := by
    rw [o.height]; exact u.projection_within hb g v
  have h₁ : 0 < deriv (EnergyArc.loss s.o) v.E := by
    obtain ⟨_,hu,hv,_⟩ := u.residues hb
    apply (u.params hb).low_variation (u.regular hb) hu hv
      (v.lowerTrial s.o (v.times.1 (u.forward hb)).2.symm) (sub_lt_self _ v.rows.low)
    intro y hY
    exact u.neutral_slope hb hm hy hs hP ht.tangent (u.projected hb v
      ⟨by linarith [hY.1],(hY.2.trans v.middle.2).le⟩) (.inl hY.2)
  obtain ⟨tt,td,_⟩ := s.third hP.smooth ht
  exact (u.frame hb).dataPair g (by norm_num [angular]) i o
    (u.middle hb).symm rfl rfl (u.middle hb).symm rfl rfl hi ho tt td h₁

end FourCycles.Oblique.Lower
