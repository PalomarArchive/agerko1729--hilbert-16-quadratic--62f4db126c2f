module

public import FourCycles.StableStation
public import FourCycles.OrderedFour
public import FourCycles.ChartEnergy
public import FourCycles.UpperChart

@[expose] public section

/-!
# Ordering the descending launches

A periodic orbit is recorded on the ray of the equilibrium and on the
fixed descending section at the zero of the damping. Launch order on
one section agrees with launch order on the other.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.One.Stable
open Saddle Confinement

variable {p : Params} {m : Plane} {r u v : ℝ}

def entry (p : Params) (u : ℝ) : Plane :=
  (-p.t-u*(p.A/S p p.A),p.A)

@[simp] theorem entry_shift (g : Drive) (p : Params) (t u : ℝ) :
    entry (g.shift p t) u = entry p u := rfl

theorem entry_anti (h : p.saddleRange) : StrictAnti (fun u => (entry p u).1) :=
  fun _ _ huv => sub_lt_sub_left (mul_lt_mul_of_pos_right huv (div_pos h.1 (S_pos p h.1))) _

theorem entry_down (h : p.saddleRange) (hu : 0 < u) : (p.field.eval (entry p u)).2 < 0 := by
  have he := (entry_anti h) hu
  have hh := mul_lt_mul_of_pos_right he h.1
  rw [Params.field_eval]
  dsimp [entry] at hh ⊢
  simp only [Params.t,div_eq_mul_inv] at hh ⊢
  linarith only [hh]

theorem entry_hit {L : Loop p.field} (a : TwoArcs p L) (h : p.saddleRange) :
    entry p ((a.paired h).i.p.speed 0) ∈ range L.z := by
  refine ⟨a.fallTime p.A,?_⟩
  rw [a.launch_point h,TwoArcs.launchEnergy,Return.EnergyLine.side_square _ _ (a.paired h).i.p_pos.le,
    one_mul,energyLine,Return.EnergyLine.horizontal_point]
  apply Prod.ext
  · dsimp [entry]
    rw [neg_div,mul_div_cancel_left₀ _ h.1.ne']
    ring
  · rfl

theorem same_entry (L : Loop p.field) (h : p.saddleRange) {z : Plane}
    (hz : z ∈ range L.z) (hy : z.2 = p.A) (hd : (p.field.eval z).2 < 0)
    (hu : 0 < u) (he : entry p u ∈ range L.z) : z = entry p u := by
  obtain ⟨a⟩ := Perko.Chart.frame.nonempty_span L (Saddle.hor_T p)
  obtain ⟨s,rfl⟩ := hz
  obtain ⟨t,ht⟩ := he
  rw [←ht]
  apply a.same_side
  · simpa [ht,entry] using hy
  · simpa [ht] using mul_pos_of_neg_of_neg hd (entry_down h hu)

/-- A matched ray return, without an isolation assumption. -/
structure Cross (p : Params) (m : Plane) (r : ℝ) : Prop where
  zero : p.field.eval m = 0
  pos : 0 < m.2
  ray : HasRay p.field m r
  fix : rayReturn p.field m r = r

namespace Cross
variable (a : Cross p m r) (h : p.saddleRange)

include a in
theorem hit : p.field.FirstHit (markRay m) (launch m r) (launch m r) := by
  simpa only [a.fix] using a.ray.hit

def visit : RayVisit p.field m r :=
  (ray_visit a.zero a.ray.pos a.hit ((chart p).ray_up a.zero a.pos a.ray.pos)).some

def L := a.visit.L

theorem periodic : p.field.PeriodicOrbit (range a.L.z) := a.visit.ret.periodic
theorem surrounds : Surrounds (range a.L.z) m := Perko.Chart.visit_mark (p := chart p) a.visit a.zero
theorem launch_mem : launch m r ∈ range a.L.z := a.visit.hit
theorem upper : range a.L.z ⊆ upperHalfPlane := upper_orbit a.periodic a.surrounds a.zero a.pos

def arcs := (nonempty_twoArcs_of_range h.1 h.2.2.2 a.L a.pos a.surrounds).some
def flights : Saddle.Flights p := (a.arcs h).paired h
def speed := (a.flights h).i.p.speed 0

theorem speed_pos : 0 < a.speed h := (a.flights h).i.p_pos
theorem speed_mem : entry p (a.speed h) ∈ range a.L.z := entry_hit (a.arcs h) h

theorem speed_eq (hu : 0 < u) (he : entry p u ∈ range a.L.z) : u = a.speed h :=
  (entry_anti h).injective (congrArg Prod.fst
    (same_entry a.L h he rfl (entry_down h hu) (a.speed_pos h) (a.speed_mem h)))

theorem speed_lt {r' : ℝ} (b : Cross p m r') (hr : r < r') : a.speed h < b.speed h := by
  let B := Perko.Chart.frame
  obtain ⟨c⟩ := NestAnnulus.radius b.L (horiz p) b.zero b.surrounds
  have hc : c.r = r' := NestAnnulus.unique_hit b.L (horiz p) b.zero b.surrounds
    c.pos b.ray.pos c.hit b.launch_mem
  have hi : launch m r ∈ B.chords b.L := (c.interval r a.ray.pos.le).mpr (hc.symm ▸ hr.le)
  have hn : entry p (a.speed h) ∉ range b.L.z := by
    intro he
    have eq := a.periodic.eq_of_mem b.periodic (a.speed_mem h) he
    exact hr.ne (NestAnnulus.unique_hit b.L (horiz p) b.zero b.surrounds
      a.ray.pos b.ray.pos (eq ▸ a.launch_mem) b.launch_mem)
  obtain ⟨s,hs⟩ := a.launch_mem
  obtain ⟨t,ht⟩ := a.speed_mem h
  have hmem : entry p (a.speed h) ∈ B.chords b.L := by
    rw [←ht];rw [←hs] at hi
    rcases le_total s t with hst | hts
    · exact (B.arc_chords_iff (hor_T p) b.L (fun t _ => a.L.ode t) (right_mem_Icc.mpr hst)).mpr hi
    · exact (B.arc_chords_iff (hor_T p) b.L (fun t _ => a.L.ode t) (right_mem_Icc.mpr hts)).mp hi
  obtain ⟨y,_,hy,_,hx,_⟩ := hmem
  simp only [B,Perko.Chart.height] at hy
  simp only [B,NestAnnulus.abscissa] at hx
  have ht : (p.field.eval (b.L.z y)).2 < 0 := by
    have hd := entry_down h (a.speed_pos h)
    rw [Params.field_eval] at hd ⊢
    change _ * _ + _ < 0
    rw [hy]
    exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right hx h.1.le) _) hd
  have he := same_entry b.L h (mem_range_self y) hy ht (b.speed_pos h) (b.speed_mem h)
  rw [he] at hx
  exact lt_of_le_of_ne ((entry_anti h).le_iff_ge.mp hx)
    (fun e => hn (e.symm ▸ b.speed_mem h))

end Cross

def Good (up : Bool) (D : ℝ → ℝ) (r : ℝ) :=
  if up then 0 ≤ deriv D r else deriv D r ≤ 0

private theorem find_upcross {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (ha : ∀ r ∈ Icc u v, AnalyticAt ℝ f r) (hu : f u ≤ 0) (hv : 0 ≤ f v) :
    ∃ r ∈ Icc u v, f r = 0 ∧ 0 ≤ deriv f r := by
  by_contra! h
  have hd (y : ℝ) (hy : y ∈ Icc u v) := (ha y hy).differentiableAt.hasDerivAt.neg
  have hz (y : ℝ) (hy : y ∈ Icc u v) (he : -f y = 0) : 0 < deriv (-f) y := by
    rw [(hd y hy).deriv]
    exact neg_pos.mpr (h y hy (neg_eq_zero.mp he))
  have hh := Excursion.upcross huv (fun y hy => (hd y hy).differentiableAt) hz (neg_nonneg.mpr hu)
  exact hv.not_gt (neg_pos.mp hh)


theorem find_cross (up : Bool) {f : ℝ → ℝ} (huv : u < v)
    (ha : ∀ r ∈ Icc u v, AnalyticAt ℝ f r)
    (hz : if up then f u ≤ 0 ∧ 0 ≤ f v else 0 ≤ f u ∧ f v ≤ 0) :
    ∃ r ∈ Icc u v, f r = 0 ∧ Good up f r := by
  cases up
  · obtain ⟨r,hr,h₁,h₂⟩ := find_upcross huv (fun x hx => (ha x hx).neg)
      (neg_nonpos.mpr hz.1) (neg_nonneg.mpr hz.2)
    rw [(ha r hr).differentiableAt.hasDerivAt.neg.deriv] at h₂
    exact ⟨r,hr,neg_eq_zero.mp h₁,neg_nonneg.mp h₂⟩
  exact find_upcross huv ha hz.1 hz.2

def Between (p : Params) (h : p.saddleRange) (up : Bool) (u v : ℝ) :=
  ∃ m r, ∃ a : Cross p m r, Good up (delta p.field m) r ∧ a.speed h ∈ Ioo u v

theorem middle (H : p.saddleRange) (h : p.field.upperFour) (up : Bool) :
    ∃ s t : Saddle.Flights p, Between p H up (s.i.p.speed 0) (t.i.p.speed 0) := by
  classical
  obtain ⟨a,ha,hf,h₄⟩ := h
  obtain ⟨Γ,hi,hg⟩ := Retention.enumerate (n := 4) h₄
  have hu (i : Fin 4) : Γ i ∈ p.field.hyperbolicNest a := hg i
  have hv (i : Fin 4) : ∃ r > (0:ℝ), launch a r ∈ Γ i := by
    obtain ⟨u,_,hu,hm⟩ := launches (hu i).1.1.1 (hu i).1.2.2
    exact ⟨u true,hu,hm true⟩
  choose x hx hx' using hv
  have hinj : Function.Injective x := by
    intro i j he
    exact hi ((hu i).1.1.1.eq_of_mem (hu j).1.1.1 (hx' i) (he.symm ▸ hx' j))
  let S := Finset.univ.image x
  have hcard : S.card = 4 := by simp [S,Finset.card_image_of_injective _ hinj]
  let y := S.orderEmbOfFin hcard
  have hh (i : Fin 4) : ∃ j, x j = y i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact ⟨j,hj⟩
  choose j hj using hh
  have hy (i : Fin 4) : 0 < y i := hj i ▸ hx (j i)
  have hy' (i : Fin 4) : launch a (y i) ∈ Γ (j i) := hj i ▸ hx' (j i)
  have htest (i : Fin 4) := simple_radius (hu (j i)) (hy i) (hy' i)
  have he := (hu (j 3)).1.2.1
  have hb := disk_return (hu (j 3)).1.1.1 (hu (j 3)).1.2.2 he (horiz p) (hy 3) (hy' 3)

  have h₀ := y.strictMono (show (0:Fin 4) < 1 by decide)
  have h₁ := y.strictMono (show (1:Fin 4) < 2 by decide)
  have h₂ := y.strictMono (show (2:Fin 4) < 3 by decide)
  have hr (r : ℝ) (h : r ∈ Icc (y 1) (y 2)) : HasRay p.field a r :=
    hb r ⟨(hy 1).trans_le h.1,h.2.trans h₂.le⟩
  have hd (r : ℝ) (h : r ∈ Icc (y 1) (y 2)) : AnalyticAt ℝ (delta p.field a) r :=
    ((hr r h).regular he).1.sub analyticAt_id
  obtain ⟨r,hx,hz,hs⟩ := find_cross up h₁ hd (by simp [(htest 1).2.1,(htest 2).2.1])
  let z : Cross p a r := ⟨he,ha,hr r hx,sub_eq_zero.mp hz⟩
  let v (i : Fin 4) : Cross p a (y i) := ⟨he,ha,(htest i).1,sub_eq_zero.mp (htest i).2.1⟩
  exact ⟨(v 0).flights H,(v 3).flights H,a,r,z,hs,
    (v 0).speed_lt H z (h₀.trans_le hx.1),z.speed_lt H (v 3) (hx.2.trans_lt h₂)⟩

def rising (p : Params) : Bool := decide (p.q ≤ 1/3)

theorem Path.terminal_empty {g : Drive} (w : Path p g) :
    ¬ Between (g.shift p 1) (w.range 1) (rising p) u v := by
  rintro ⟨m,r,a,h,_⟩
  obtain ⟨L,_,d,hd⟩ := flights_of_return (w.range 1) a.upper a.visit.ret
  have ht := w.terminal (d.paired (w.range 1))
  rw [Good,delta_eq a.ray a.zero,hd] at h
  by_cases hq : p.q ≤ 1/3
  · rw [ite_eq_right hq.not_gt] at ht
    simp only [rising,hq,decide_true,if_true] at h
    exact (Real.exp_lt_one_iff.mpr (sub_neg.mpr ht)).not_ge (sub_nonneg.mp h)
  rw [ite_eq_left (lt_of_not_ge hq)] at ht
  simp only [rising,hq,decide_false,Bool.false_eq_true,if_false] at h
  exact (Real.one_lt_exp_iff.mpr (sub_pos.mpr ht)).not_ge (sub_nonpos.mp h)

end FourCycles.One.Stable
end
