module

public import FourCycles.JacobiGreen

@[expose] public section

/-!
# The Jacobi test for paired physical passages

The two excursions use the same initial energy, duration and first
duration derivative. The endpoint variation formula, kinetic columns,
folded height data, and the times of both visits are obtained from
the excursions.
-/

noncomputable section

namespace FourCycles.Jacobi

open Response Set Filter
open scoped Topology ContDiff

namespace Motion

variable {Mi Me ti te : ℝ → ℝ} {E t d : ℝ}
  {i : Traversal Mi ti E} {e : Traversal Me te E}

structure Leg (i : Traversal Mi ti E) (t d : ℝ) where
  time : ti E = t
  variation : deriv ti E = d
  simple : DX i.V (E,i.out i.h) ≠ 0
  zero : i.a 0 = 0
  derivative : deriv i.a 0 ≠ 0
  positive : 0 < d
  fold : Fold i

namespace Leg

variable (p : Leg i t d)

include p in
theorem rising : 0 < deriv ti E := p.variation.symm ▸ p.positive

def data := boundary i p.zero p.derivative p.simple p.rising

def F : SingularFlight d (iteratedDeriv 2 ti E) where
  C := columns i p.simple p.rising
  J := (columns i p.simple p.rising).J
  Z := (columns i p.simple p.rising).Z (curvature i)
  b := curvature i
  rate := rate i p.simple p.rising
  jCont := (columns i p.simple p.rising).J_cont
  zCont := (columns i p.simple p.rising).Z_cont (curvature_cont i p.simple)
  green := { p.data with flight := p.variation ▸ p.data.flight }
  tE_pos := p.positive
  wronskian := (normalization i p.simple p.rising).trans (congrArg (fun z => 1/z) p.variation)

def visits : Visits p.F t := by
  let a := p.fold.visits p.data
  refine ⟨a.s, a.Y, a.W, p.time.symm, ?_, ?_, a.turn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a.cont.mono (Icc_subset_Icc_right p.time.ge)
  · exact fun x hx => a.diff _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩
  · exact (congrArg a.s p.time.symm).trans a.launch
  · exact fun x hx => a.out _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩
  · intro x hx
    have h := a.back _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩
    exact ⟨h.1,h.2.trans_eq p.time⟩
  · exact fun x hx => a.meet _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩
  · exact fun x hx => a.height _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩
  · exact fun x hx => a.force _ ⟨hx.1,hx.2.trans_eq p.time.symm⟩

def height : HeightData p.F :=
  let q := p.fold.data p.data
  ⟨q.H,q.Y,q.p,q.n,q.W,q.heightPos,q.heightCont,q.heightStart,q.heightTurn,q.heightDeriv,q.onHeight,
    q.pCont,q.nCont,q.pPos,q.nPos,q.pTurn,q.nTurn,q.pDeriv,q.nDeriv⟩

theorem data_end : p.height.n 0 = p.F.C.V p.F.C.t := p.fold.data_end p.data

theorem terminal : p.F.C.U 0 = Real.sqrt (2*E) ∧ p.F.C.V p.F.C.t = Real.sqrt (2*Mi E) :=
  p.fold.terminal p.data

theorem imbalance {s : ℝ} (hs : s ∈ Ioc 0 t) : p.visits.z s = i.z s :=
  p.fold.imbalance p.data ⟨hs.1,hs.2.trans_eq p.time.symm⟩

theorem input {s : ℝ} (hs : s ∈ Icc 0 t) : p.visits.input s = i.input s :=
  p.fold.input p.data ⟨hs.1,hs.2.trans_eq p.time.symm⟩

theorem turn_slope : p.F.C.a p.F.C.τ = i.slope i.h := by
  change slopeAlong i (firstTime i i.h) = _
  simp only [slopeAlong,profile,eval,Function.comp_apply,label_out i (right_mem_Icc.mpr i.pos.le),
    i.yo _ (right_mem_Icc.mpr i.pos.le)]

theorem return_height {s : ℝ} (hs : s ∈ Ioo p.F.C.τ p.F.C.t) :
    p.height.Y s ∈ Ioc 0 p.height.H ∧ -p.F.vel s = p.height.n (p.height.Y s) := by
  have h := p.fold.N_eq (Ioo_subset_Icc_self hs)
  exact ⟨p.fold.Y_mem ⟨(turn i).1.trans hs.1,hs.2⟩,(congrArg Neg.neg (difference i s)).trans h.symm⟩

end Leg

def Changes (i : Traversal Mi ti E) (e : Traversal Me te E) :=
  ∃ u ∈ Ioo 0 (te E), (∀ s ∈ Ioo 0 u, e.z s < i.z s) ∧
    (∀ s ∈ Ioo u (te E), i.z s ≤ e.z s) ∧ ∃ s ∈ Ioo u (te E), i.z s < e.z s

variable (p : Leg i (te E) d) (q : Leg e (te E) d)

theorem ordered (h : Changes i e) : p.visits.Ordered q.visits := by
  obtain ⟨u,hu,hl,hr,x,hx,hi⟩ := h
  refine ⟨u,hu,?_,?_,x,hx,?_⟩
  · intro s hs
    have hh : s ∈ Ioc 0 (te E) := ⟨hs.1,(hs.2.trans hu.2).le⟩
    rw [p.imbalance hh,q.imbalance hh]
    exact hl s hs
  · intro s hs
    have hh : s ∈ Ioc 0 (te E) := ⟨hu.1.trans hs.1,hs.2.le⟩
    rw [p.imbalance hh,q.imbalance hh]
    exact hr s hs
  · have hh : x ∈ Ioc 0 (te E) := ⟨hu.1.trans hx.1,hx.2.le⟩
    rwa [p.imbalance hh,q.imbalance hh]

theorem smooth_map (v : Traversal Mi ti E) : ContDiffAt ℝ 3 Mi E := by
  have h := (v.right (left_mem_Ico.mpr v.pos)).1.smooth
  have hf : ContDiffAt ℝ ω (fun u => v.g (u,0)) E :=
    h.comp (f := fun u => (u,(0:ℝ))) E (contDiffAt_id.prodMk contDiffAt_const)
  exact (hf.congr_of_eventuallyEq v.final.symm).of_le le_top

include p q in
theorem cubic : iteratedDeriv 3 (Me-Mi) E =
    Real.exp (-te E)*(iteratedDeriv 2 ti E-iteratedDeriv 2 te E) := by
  rw [iteratedDeriv_sub (n := 3) (smooth_map e) (smooth_map i),
    (energy_derivatives e.duration e.multiplier).2,(energy_derivatives i.duration i.multiplier).2,
    p.variation,q.variation,i.multiplier.eq_of_nhds,e.multiplier.eq_of_nhds,p.time]
  ring

/-- Remaining geometric input for the high-slope test. The quantities
refer to the physical columns and cuts of the two excursions. -/
structure Comparison where
  matched : Mi E = Me E
  upper : 1/4 < i.slope i.h
  distinct : ∃ x ∈ Ioo 0 (min p.fold.H q.fold.H), p.fold.W x ≠ q.fold.W x
  incoming : Incoming
  inForce : incoming.W = q.fold.W
  inHeight : incoming.H = q.fold.H
  inSpeed : incoming.n = q.fold.N
  roots : RootComparison p.F q.F
  ordered : Changes i e
  slopes : ProjectedSlopes q.F p.visits
  sampled : ∀ s ∈ Ioo 0 q.F.C.τ, q.F.C.a s = deriv roots.arc.V (q.fold.Y s/q.fold.H)
  decrease : q.F.J (1/2) < p.F.J (1/2) → ∀ t ∈ Ioo 0 (te E), deriv p.visits.u t ≤ 0
  stop : q.F.J (1/2) < p.F.J (1/2) → 1/2 ≤ (roots.leg (-1) (Or.inl rfl)).stop

variable {p q}

/-- Assembly of the matched third-derivative sign test. -/
def Comparison.projected (h : Comparison p q) : ProjectedPair (iteratedDeriv 3 (Me-Mi) E) where
  tE := d
  tiEE := iteratedDeriv 2 ti E
  teEE := iteratedDeriv 2 te E
  i := p.F
  e := q.F
  duration := cubic p q
  launch := p.terminal.1.trans q.terminal.1.symm
  finish := (p.terminal.2.trans (congrArg (fun z => Real.sqrt (2*z)) h.matched)).trans q.terminal.2.symm
  upper := by rw [SingularFlight.δ,p.turn_slope]; exact sub_neg.mpr h.upper
  vI := p.visits
  vE := q.visits
  inner := p.height
  outer := q.height
  innerEnd := p.data_end
  outerEnd := q.data_end
  distinctForces := h.distinct
  sectionForce := rfl
  sectionHeight := rfl
  incoming := h.incoming
  inForce := h.inForce
  inHeight := h.inHeight
  inTime := fun s hs => by rw [h.inHeight]; exact (q.return_height hs).1
  inVelocity := fun s hs => by rw [h.inSpeed]; exact (q.return_height hs).2
  roots := h.roots
  ordered := Motion.ordered p q h.ordered
  slopes := h.slopes
  sampled := by
    intro s hs
    change q.F.C.a s = deriv h.roots.arc.V (q.fold.Y s/q.fold.Y (firstTime e e.h))
    rw [q.fold.Y_turn]
    exact h.sampled s hs
  decrease := h.decrease
  stop := h.stop

theorem Comparison.sign (h : Comparison p q) : iteratedDeriv 3 (Me-Mi) E < 0 :=
  h.projected.sign

end Motion

end FourCycles.Jacobi
