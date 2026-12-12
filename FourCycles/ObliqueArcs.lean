module

public import FourCycles.ChartPair
public import FourCycles.ObliqueNeutral

@[expose] public section

/-!
# The comparison arcs of the oblique charts

Pull back the section's mechanical energy to a line of the original
field. The implicit map for the very return is computed before the
second damping zero is excluded.
-/

open Set Filter
open scoped Topology ContDiff

namespace FourCycles

noncomputable section

open Return Response

namespace Conjugacy

/-- Matrix representation of an affine change of variables. -/
structure AffineRep {F G : Field} (a : Conjugacy F G) where
  A : Perko.Mat
  b : Plane
  regular : A.det ≠ 0
  eq : ∀ z, a.map z = A.apply z + b

namespace AffineRep
variable {F G : Field} {a : Conjugacy F G} (r : AffineRep a)
include r

theorem smooth : ContDiff ℝ ω a.map := by
  rw [show (a.map : Plane → Plane) = fun z => r.A.linear z + r.b from funext r.eq]
  exact r.A.linear.contDiff.add contDiff_const

theorem velocity (z : Plane) : G.eval (a.map z) = a.scale • r.A.linear (F.eval z) := by
  rw [a.velocity, show (a.map : Plane → Plane) = fun z => r.A.linear z + r.b from funext r.eq,
    (r.A.linear.hasFDerivAt.add_const r.b).fderiv]

theorem respects (p q : Plane) (t : ℝ) :
    a.map (a.map.symm p + t • r.A.inv.apply q) = p + t • q := by
  have hp : r.A.linear (a.map.symm p) + r.b = p :=
    (r.eq _).symm.trans (a.map.apply_symm_apply p)
  have hq : r.A.linear (r.A.inv.apply q) = q := r.A.apply_inv r.regular q
  rw [r.eq]
  change r.A.linear _ + r.b = _
  rw [map_add, map_smul, hq, add_right_comm, hp]

/-- Affine pullback with the signed determinant and time factor. -/
def pull (l : EnergyLine G) : EnergyLine F where
  origin := a.map.symm l.origin
  dir := r.A.inv.apply l.dir
  k := l.k / (a.scale * r.A.det)
  nonzero := div_ne_zero l.nonzero (mul_ne_zero a.nz r.regular)
  linear u := by
    let d := r.A.inv.apply l.dir
    let p := a.map.symm l.origin + u • d
    have hd : r.A.linear d = l.dir := r.A.apply_inv r.regular _
    have hp : a.map p = l.origin + u • l.dir := r.respects _ _ _
    have he : wedge (r.A.linear d) (a.scale • r.A.linear (F.eval p)) = l.k * u := by
      rw [← r.velocity,hd,hp,l.linear]
    have hw (v w : Plane) : wedge (r.A.linear v) (a.scale • r.A.linear w) =
        wedge v w * (a.scale*r.A.det) := by
      change wedge (r.A.apply v) (a.scale • r.A.apply w) = _
      dsimp [wedge,Perko.Mat.apply,Perko.Mat.det]
      ring
    rw [hw] at he
    rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero a.nz r.regular)]
    exact he

theorem pull_point (l : EnergyLine G) (u : ℝ) :
    a.map ((r.pull l).point u) = l.point u := r.respects _ _ _

def trans {H : Field} {e : Conjugacy G H} (s : AffineRep e) : AffineRep (a.trans e) where
  A := s.A.mul r.A
  b := s.A.apply r.b + s.b
  regular := by
    have he : (s.A.mul r.A).det = s.A.det * r.A.det := by
      dsimp [Perko.Mat.mul, Perko.Mat.det]
      ring
    rw [he]
    exact mul_ne_zero s.regular r.regular
  eq z := by
    change e.map (a.map z) = _
    rw [s.eq,r.eq,Perko.Mat.mul_apply]
    change s.A.linear (r.A.apply z + r.b) + s.b = _
    rw [map_add,add_assoc]
    rfl

end AffineRep
end Conjugacy

namespace Response.Side

variable {c : Perko.Chart} (s : Side c)

def line (hm : s.m ≠ 0) : EnergyLine c.field :=
  EnergyLine.horizontal (g := c.g) hm (inv_ne_zero (s.weight_ne s.m)) (by
    intro x
    simp [Perko.Chart.field,Field.eval,Poly.eval])

theorem pull_line {F : Field} {a : Conjugacy F c.field} (r : a.AffineRep) (hm : s.m ≠ 0) :
    s.normalized a (r.pull (s.line hm)) := by
  intro u
  rw [r.pull_point,line,EnergyLine.horizontal_point]
  refine ⟨rfl,?_⟩
  dsimp only [v]
  have hn := s.weight_ne s.m
  field_simp
  ring

end Response.Side

namespace Oblique.Upper
variable (u : Upper) (hb : 0 < u.b)

def rep : (u.change hb).AffineRep := by
  have r : (rawChange u.p u.r u.hr u.hc).AffineRep :=
    ⟨matrix u.p u.r,shift u.p u.r,by rw [matrix_det]; exact abs_ne_zero.mpr u.hc, fun _ => rfl⟩
  have s : (u.roots hb).change.AffineRep :=
    ⟨(u.roots hb).matrix,0,(u.roots hb).det_nz,fun _ => rfl⟩
  exact r.trans s

/-- Launch energy in §12.6, on the scaled upper damping row. -/
def sectionLine : EnergyLine u.p.field :=
  (u.rep hb).pull ((upperSide (u.params hb).chart (u.params hb).K).line
    (zero_lt_one.trans (u.regular hb).1).ne')

abbrev Pair (L : Loop u.p.field) :=
  Response.ChartPair (c := (u.params hb).chart) (u.change hb) (u.sectionLine hb) (u.params hb).K L

theorem above {L : Loop u.p.field} (v : u.Pair hb L) : v.above := by
  intro y hy
  have hp := (u.regular hb).1.trans hy.1
  have hn := zero_lt_one.trans hp
  rw [(u.params hb).damping_eq (u.regular hb) hn.ne']
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hy.1))) hn

theorem below {L : Loop u.p.field} (v : u.Pair hb L) (hl : 1 < v.rows.l) : v.below := by
  intro y hy
  have hp := hl.trans_le hy.1
  have hn := zero_lt_one.trans hp
  rw [(u.params hb).damping_eq (u.regular hb) hn.ne']
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hp) (sub_neg.mpr hy.2))) hn

theorem scale_plus (hw : 0 < u.w) : (u.change hb).scale < 0 := by
  have h := u.orient_plus hw
  have hσ : σ u.p u.r = -1 := by unfold orient at h; linarith
  rw [u.change_scale hb,u.mixed_eq,hσ]
  exact inv_lt_zero.mpr (by linarith only [mul_pos u.B_pos (u.small_pos hb)])

theorem scale_minus (hw : u.w < 0) : 0 < (u.change hb).scale := by
  have h := u.orient_minus hw
  have hσ : σ u.p u.r = 1 := by unfold orient at h; linarith
  rw [u.change_scale hb,u.mixed_eq,hσ]
  exact inv_pos.mpr (by linarith only [mul_pos u.B_pos (u.small_pos hb)])

/-- In the reflected chart negative residue rules out crossing or
touching the smaller damping root. -/
theorem reflected_floor {L : Loop u.p.field} (v : u.Pair hb L)
    (hw : u.w < 0) {m : Plane} (hm : u.p.field.attractingFocus m)
    (hy : 0 < m.2) (hs : Surrounds (range L.z) m) : 1 < v.rows.l := by
  let e := u.change hb
  let q := u.params hb
  let H := e.tour L
  have hH : ∀ s, 0 < (H.z s).2 := fun s => v.rows.low.trans_le (v.rows.all s).1
  have hm' : 1 < (e.map m).2 := (u.regular hb).1.trans ((u.mark_location hb hm hy).2 hw)
  have he : Surrounds (range H.z) (e.map m) := by
    rw [e.tour_range L]
    exact Conjugacy.surrounds_map e.map hs
  have hu' := (u.residues hb (ε := -1) (by simpa using hw)).2.1
  have hu : q.U ≤ 0 := le_of_lt (by simpa only [neg_one_mul,neg_pos] using hu')
  obtain ⟨s⟩ := Perko.Chart.frame.nonempty_span H (Perko.Chart.hor_T q.chart)
  obtain ⟨g,hl,_,_⟩ := q.graph_of_span (u.regular hb) H s hH he (e.equilibrium hm.1.1)
  have ht := (g.high_only (u.regular hb) hm' hu).2
  rw [hl] at ht
  have hp : (H.z s.a).2 ≤ (H.z (v.rows.u v.rows.l)).2 := by
    simpa only [Perko.Chart.height] using s.lo (v.rows.u v.rows.l)
  exact (ht.trans_le hp).trans_eq (v.rows.uy _ (left_mem_Icc.mpr v.rows.lh.le))

/-- Every neutral upper contact supplies physical energy passages on
the chosen oblique row, even before the second zero is excluded. -/
theorem marked_pair (hu : used u.p u.r) (hC : crit u.p < u.p.C)
    {P : ℝ → ℝ} {r : ℝ} (hc : u.p.contactAt P r) :
    ∃ L : Loop u.p.field, ∃ v : u.Pair hb L,
      (∃ m : Plane, 0 < m.2 ∧ u.p.field.attractingFocus m ∧ Surrounds (range L.z) m) ∧ ReturnAt u.p.field (range L.z) P r ∧
      Nonempty (EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T) := by
  have hq := u.p.saddleRange_of_positive u.ha.1 u.q_pos (by linarith [u.ha.2.1.2.1])
  have hg := Saddle.gap_of_neutral _ u.ha hC (Saddle.neutral_of_contact hq hc)
  obtain ⟨m,Γ,hy,hm,_,hs,hP,ht⟩ := hc
  obtain ⟨w,hw,hw'⟩ := u.neutral_contact hb hu hC hg hm hy hs hP ht.tangent
  obtain ⟨T,hT,z,hz,hper,hΓ,hno,_⟩ := hP.multiplier
  let L : Loop u.p.field := ⟨z,hz,⟨T/2,0,hno _ ⟨by linarith,by linarith⟩⟩,T,hT,hper⟩
  have hL : range L.z = Γ := hΓ
  let e := u.change hb
  have hp (s : ℝ) : 0 < ((e.tour L).z s).2 :=
    u.scaled_pos hb hP.periodic hm.1 hy hs (.inl (hL ▸ mem_range_self (e.scale*s)))
  obtain ⟨a⟩ := visits (e.tour L) hp (e.tour_primitive L hno)
  have bound {x : ℝ} (hx : x ∈ (fun z => (e.map z).2) '' Γ) : x ∈ Icc a.l a.h := by
    obtain ⟨z,hz,rfl⟩ := hx
    have h : e.map z ∈ range (e.tour L).z := by rw [e.tour_range L,hL]; exact mem_image_of_mem _ hz
    obtain ⟨t,he⟩ := h
    simpa only [he] using a.all t
  let v : u.Pair hb L := ⟨a, ⟨(bound hw).1.trans_lt w.inner, w.outer.trans_le (bound hw').2⟩,
    (u.rep hb).smooth, Side.pull_line _ (u.rep hb) _⟩
  rw [← hL] at hs hP
  exact ⟨L,v,⟨m,hy,hm,hs⟩,hP,v.pair hP hno⟩

theorem chart_pair (hu : used u.p u.r) (hC : crit u.p < u.p.C)
    {P : ℝ → ℝ} {r : ℝ} (hc : u.p.contactAt P r) :
    ∃ L : Loop u.p.field, ∃ v : u.Pair hb L,
      (u.w < 0 → 1 < v.rows.l) ∧ ReturnAt u.p.field (range L.z) P r ∧
      Nonempty (EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T) := by
  obtain ⟨L,v,⟨m,hy,hm,hs⟩,hP,hv⟩ := u.marked_pair hb hu hC hc
  exact ⟨L,v,fun hw => u.reflected_floor hb v hw hm hy hs,hP,hv⟩

end Oblique.Upper

namespace Oblique.Upper
variable (u : Upper) (hb : 0 < u.b) {L : Loop u.p.field} (v : u.Pair hb L)
  {P : ℝ → ℝ} {r : ℝ} (s : EnergyPair (u.sectionLine hb) P r v.E v.H v.B L.T)

/-- In the reflected direction the upper passage runs forward. -/
def reflectedI (hw : u.w < 0) : Cubic.Arc s.i.M v.E :=
  v.upperArc s.i (v.times.1 (u.scale_minus hb hw)).1.symm (u.above hb v)

def reflectedO (hw : u.w < 0) (hl : 1 < v.rows.l) : Cubic.Arc s.o.M v.E :=
  v.lowerArc s.o (v.times.1 (u.scale_minus hb hw)).2.symm (u.below hb v hl)

/-- In the positive direction the lower passage runs forward. -/
def ordinaryI (hw : 0 < u.w) (hl : 1 < v.rows.l) : Cubic.Arc s.i.M v.E :=
  v.lowerArc s.i (v.times.2 (u.scale_plus hb hw)).1.symm (u.below hb v hl)

def ordinaryO (hw : 0 < u.w) : Cubic.Arc s.o.M v.E :=
  v.upperArc s.o (v.times.2 (u.scale_plus hb hw)).2.symm (u.above hb v)

end Oblique.Upper

end
end FourCycles
