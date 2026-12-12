module

public import FourCycles.JacobiDataPair
public import FourCycles.AffineStar
public import FourCycles.ResponseForward
public import FourCycles.MeasuredCurve

@[expose] public section

/-!
# From an oblique flight to two Jacobi stages

Along the exterior, comparison with the affine equation at the
critical slope gives a positive restoring force, including at the turn.
-/

noncomputable section
namespace FourCycles.Response
open Order Set

theorem Order.Curve.restoring {r t : ℝ} (p : Order.Curve r)
    (h : ∀ s ∈ Ioo 0 r, p.input s ≤ 1/4) (ht : t ∈ Ioo 0 r) : 0 < p.σ t := by
  let q := (Affine.star r).toCurve
  obtain ⟨hz,ha⟩ := p.forward q le_rfl ht (fun hf => (lt_irrefl _ hf).elim) (by
    intro u hu
    change p.input u ≤ Affine.lam 0
    simpa [Affine.lam] using h u ⟨hu.1,hu.2.trans_lt ht.2⟩)
  have hu := Ioo_subset_Ioc_self ht
  have hj := jmono.monotoneOn (p.zmem _ hu) (q.zmem _ hu) hz
  have he : 0 < q.σ t := by
    change 0 < Affine.S 0 t
    have hZ := Affine.star_mem ht.1
    have hh : 0 < 1-(Affine.Z 0 t)^2 := by nlinarith only [hZ.1,hZ.2]
    have hL := Affine.L_pos 0 ht.1
    have hpos := ht.1
    unfold Affine.S Affine.d Affine.lam
    rw [ite_eq_left rfl]
    positivity
  unfold Order.Curve.a at ha
  linarith only [ha,hj,he]

theorem Traversal.Profile.restoring {M τ : ℝ → ℝ} {E : ℝ} {v : Traversal M τ E}
    (q : v.Profile) (h : ∀ x ∈ Ioo 0 v.h, v.slope x ≤ 1/4) :
    ∀ x ∈ Ioc 0 v.h, v.b x < 0 := by
  intro x hx
  rcases hx.2.eq_or_lt with rfl|hh
  · have hs := sq_pos_of_pos q.p_pos
    rw [q.square_turn] at hs
    linarith only [hs]
  have hi := Ioc_subset_Icc_self hx
  have ht : v.t x ∈ Ioo 0 (τ E) := by
    rw [←v.start]
    constructor
    · exact v.stop.symm.trans_lt (v.decreasing hi (right_mem_Icc.mpr v.pos.le) hh)
    exact v.decreasing (left_mem_Icc.mpr v.pos.le) hi hx.1
  have hf := q.curve.restoring (fun t ht => h _ (v.X_interior ht)) ht
  obtain ⟨hn,hp⟩ := v.velocities (Ioo_subset_Ioc_self ht)
  have h' := hn.trans hp
  change 0 < v.σ (v.t x) at hf
  rw [Traversal.σ,v.XT hi,div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_right (by positivity),Traversal.force,div_pos_iff_of_pos_right (v.damping _ hx)] at hf
  exact neg_pos.mp hf

end FourCycles.Response

namespace FourCycles.Jacobi
open Set Response
variable {p : DoubleParams} {a : Angular} {Mi Me ti te : ℝ → ℝ} {E L H T d : ℝ}

theorem Stage.exterior_restoring (e : Stage p a 1 a.cap Me te E T d) (g : a.Regular) :
    e.Restoring := by
  obtain ⟨q⟩ := e.v.v.profile_exists e.v.stop e.v.peak e.v.simple
  apply e.of_force (q.restoring ?_)
  intro x hx
  have hh := Ioo_subset_Ioc_self hx
  rw [e.law.along_slope hh]
  obtain ⟨h₁,h₂,_⟩ := g.margin (e.b.outer_w (e.reach (Motion.Leg.Law.height e.leg hh)))
  exact (h₂.trans h₁).le.trans (by norm_num)

theorem Frame.dataPair (f : Frame a p) (g : a.Regular)
    (extra : a.σ = -1 → 3*a.P/22 < a.m ∧ a.v < (a.H-1)/(2*a.H))
    {s r : Side p.chart} (i : s.Data Mi ti E L) (e : r.Data Me te E H)
    (hi : s.m = a.middle) (ki : s.k = -a.σ) (si : s.e = a.σ)
    (he : r.m = a.middle) (ke : r.k = -a.σ) (se : r.e = -a.σ)
    (hl : i.v.h < p.K-1) (hh : e.v.h < a.row 1 a.cap)
    (ht : ti E = te E) (hd : deriv ti E = deriv te E) (hp : 0 < deriv te E) :
    Nonempty (DataPair Mi Me ti te E) := by
  obtain ⟨B,hB,hb⟩ := Angular.Regular.inner_row f i.v.pos hl
  let I : Stage p a (-1) B Mi ti E (te E) (deriv te E) :=
    ⟨s,Angular.Regular.inner f s hi ki si hB,L,i,hb,ht,hd,hp⟩
  let O : Stage p a 1 a.cap Me te E (te E) (deriv te E) :=
    ⟨r,g.outer f r he ke se,H,e,hh,rfl,rfl,hp⟩
  exact ⟨⟨p,a,B,g,I,O,O.exterior_restoring g,extra⟩⟩

end FourCycles.Jacobi
