module

public import FourCycles.RayFamily
public import FourCycles.SinkStrict

@[expose] public section

/-! # A positive limiting outer launch for every coefficient cluster point -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

variable {p : Params} {v : ℕ → AffineCoeffs} {Q : ∀ n, OrderedFour (slice p (v n))}

theorem FourthLimit.launch_limit (A : FourthLimit p v Q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R > (0:ℝ), launch A.b R ∈ range A.U.z ∧
      Tendsto (fun n => (Q (φ n)).x 3) atTop (𝓝 R) := by
  let f (n : ℕ) := lap (A.L n)
  let z (n : ℕ) := launch (Q (A.φ n)).b ((Q (A.φ n)).x 3)
  have he (n : ℕ) : ∃ t ∈ Icc (0:ℝ) 1, f n t = z n := by
    have h : z n ∈ range (lap (A.L n)) := by
      rw [lap_range,A.images n]
      exact (Q (A.φ n)).mem 3
    rw [← (lap_per _).image_Icc zero_lt_one 0,zero_add] at h
    exact h
  choose t ht he using he
  obtain ⟨s,_,ψ,hψ,hlim⟩ := isCompact_Icc.tendsto_subseq ht
  let u := lap A.U s
  let φ := A.φ ∘ ψ
  have hφ : StrictMono φ := A.mono.comp hψ
  have hl : TendstoUniformly (f ∘ ψ) (lap A.U) atTop :=
    fun S hS => hψ.tendsto_atTop.eventually (A.laps S hS)
  have hz : Tendsto (fun n => z (ψ n)) atTop (𝓝 u) := by
    have hh := hl.tendsto_comp (lap_deriv A.U s).continuousAt hlim
    simpa only [Function.comp_apply,he] using hh
  have hm := A.marks.comp hφ.tendsto_atTop
  let R := u.1-A.b.1
  have hr : Tendsto (fun n => (Q (φ n)).x 3) atTop (𝓝 R) := by
    simpa [z,φ] using hz.fst_nhds.sub hm.fst_nhds
  have hy : u.2 = A.b.2 := by
    apply tendsto_nhds_unique hz.snd_nhds
    simpa [z,φ] using hm.snd_nhds
  have hl : launch A.b R = u := by ext <;> simp [R,hy]
  have hu : u ∈ range A.U.z := mem_range_self _
  have hr' : 0 < R := by
    refine (ge_of_tendsto hr (Eventually.of_forall fun n => ((Q (φ n)).xp 3).le)).lt_of_ne ?_
    intro hh
    apply A.inside.1
    rw [← hl,← hh,show launch A.b 0 = A.b by ext <;> simp] at hu
    exact hu
  exact ⟨φ,hφ,R,hr',hl.symm ▸ hu,hr⟩

/-- A limit and a sequence of competitors on its fixed quadratic slice. -/
structure Outer (p : Params) where
  bounds : LimitBounds p
  b : Plane
  pos : b.2 ∈ Ioc 0 p.A
  good : b ∈ p.field.good
  trace : p.field.trace b ≤ 0
  zero : p.field.trace b = 0 ↔ p.α = 0
  Γ : Orbit
  upper : Γ ⊆ upperHalfPlane
  inside : Surrounds Γ b
  weak : Nonrepelling p.field Γ
  B : ℝ
  Bpos : 0 < B
  launch_mem : launch b B ∈ Γ
  v : ℕ → AffineCoeffs
  comp : ∀ n, v n ∈ competitors p.q p.C
  converges : Tendsto v atTop (𝓝 p.affine)
  Q : ∀ n, OrderedFour (slice p (v n))
  marks : Tendsto (fun n => (Q n).b) atTop (𝓝 b)
  outer : Tendsto (fun n => (Q n).x 3) atTop (𝓝 B)

theorem outer_of_closure (h : p.affine ∈ closure (competitors p.q p.C)) : Nonempty (Outer p) := by
  classical
  have hp := bounds_of_closure h
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp h
  let Q (n : ℕ) : OrderedFour (slice p (v n)) := (ordered_four (hv n).1 (hv n).2).some
  obtain ⟨A⟩ := fourth_limit hp.bounds ht Q
  obtain ⟨φ,hφ,R,hr,hm,hlim⟩ := A.launch_limit
  exact ⟨hp,A.b,A.pos,A.good,A.trace,A.zero,_,A.upper,A.inside,A.weak,R,hr,hm,
    v ∘ φ,fun n => hv (φ n),ht.comp hφ.tendsto_atTop,fun n => Q (φ n),
    A.marks.comp hφ.tendsto_atTop,hlim⟩

namespace Outer
variable (A : Outer p)

theorem per : p.field.PeriodicOrbit A.Γ := by
  obtain ⟨_,_,h,_⟩ := A.weak
  exact h.periodic

theorem hits : ∀ x ∈ Ioc 0 A.B, HasRay p.field A.b x :=
  disk_return A.per A.inside A.good.1 (horiz p) A.Bpos A.launch_mem

def data (n : ℕ) : Flow.Data := (Flow.coefficients (slice p (A.v n)).field,(A.Q n).b)

theorem data_lim : Tendsto A.data atTop (𝓝 (Flow.coefficients p.field,A.b)) :=
  ((slice_cont p).continuousAt.tendsto.comp A.converges).prodMk_nhds A.marks

include A in
theorem flight : ∃ s : Saddle.Flights p, s.e.duration ≤ s.i.duration := by
  have hp := Params.range_of_angular A.bounds.bounds.1 (A.pos.1.trans_le A.pos.2)
  obtain ⟨P,r,hr,hd⟩ := A.weak
  obtain ⟨L,_,d,h⟩ := Saddle.flights_of_return hp A.upper hr
  rw [h,Real.exp_le_one_iff,sub_nonpos] at hd
  exact ⟨d.paired hp,hd⟩

include A in
theorem admissible (h : 0 < p.α) : p.admissible := by
  obtain ⟨_,hs⟩ := A.flight
  exact A.bounds.admissible h hs

theorem sink (h : 0 < p.α) : p.field.attractingFocus A.b :=
  ⟨A.good,A.trace.lt_of_ne (mt A.zero.mp h.ne')⟩

end Outer


end
end FourCycles.Confinement
