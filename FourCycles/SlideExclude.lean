module

public import FourCycles.SlideGap

@[expose] public section

/-! # Nonpositive-gap exclusion for a family of ordinary exteriors -/
namespace FourCycles.Slide
open Set Filter Response Cubic.Ordinary
open scoped Topology
noncomputable section
variable {c : Perko.Chart} {s : Side c} {l r m μ γ a b k : ℝ} {v : ℝ → Path}

def outerSamples (v : ℝ → Path) (a b k γ : ℝ) : Prop :=
  ∀ u ∈ Ico a b, ∀ y ∈ Ioo 0 k, ∀ t, t=(v u).t y →
    ∃ (g : Graph) (z : ℝ) (o : Sample g z t), Exterior o.wave.toWave γ ∧
      (v u).z y=g.path.z z ∧ (v u).u y=g.path.u z ∧ (v u).g y=g.path.g z

def innerSamples (s : Side c) (l r γ μ : ℝ) : Prop :=
  ∀ x ∈ Icc l r, ∃ (p : Active s x) (f : p.datum.v.Folding) (K d : ℝ),
    Interior (p.sample f rfl).wave.toWave γ K d ∧ ∀ u ∈ Ioo 0 (min K (f.H x)), μ < f.S u

theorem Panel.excludes (h : Panel v (Icc a b) k) (hab : a ≤ b) (hm : progress v k a b)
    (ht : AffineClock (target (v b) k) μ) (hg : μ ≤ γ) (ho : outerSamples v a b k γ)
    (hi : innerSamples s l r γ μ) (hr : l ≤ r) (h₀ : 0 ≤ s.a 0) (hB : 0 < s.b 0) (hw : 0 < m)
    (h₁ : ∀ x ∈ Icc 0 m, 0 ≤ s.b x) (h₂ : ∀ x ∈ Ioc m r, s.e*c.R (s.y x) < 0) :
    ¬pattern (gap (graph s).path (target (v a) k)) l r := by
  intro hh
  have hact (x : ℝ) (hx : x ∈ Icc l r) : Active s x := (hi x hx).choose
  have hist : InteriorPath (graph s).path l r := by
    apply interior_of_sample
    intro x hx
    obtain ⟨p,f,_⟩ := hi x hx
    exact ⟨p.sample f rfl⟩
  have hcmp : curvatureOrder (graph s).path v k a b l r := by
    intro u hu x hx y hy htime hz hT
    obtain ⟨p,f,K,d,hf,hd⟩ := hi x hx
    let i := p.sample f rfl
    rcases hu.2.lt_or_eq with huv | he
    · obtain ⟨g,z,o,hf',h₃,h₄,h₅⟩ := ho u ⟨hu.1,huv⟩ y hy _ htime.symm
      exact (i.compare o hf' hf (hz.trans h₃) (hT.trans h₄)).trans_eq h₅.symm
    subst u
    let t := (graph s).duration x
    let w := target (v b) k
    have he : select (v b) k t=y := by
      change select (v b) k ((graph s).path.t x)=_
      rw [←htime,(h.ok b hu).left hy]
    have hez : (graph s).path.z x=w.z t := hz.trans (congrArg (v b).z he.symm)
    have heu : (graph s).path.u x=w.u t := hT.trans (congrArg (v b).u he.symm)
    have hv : 0 < f.H x := (f.origin.symm.trans_lt ((p.fold f).inc
      ⟨le_rfl,p.pos.le⟩ ⟨p.pos.le,le_rfl⟩ p.pos))
    have hexc : excess i.wave μ := excess_of_floor p.pos_time (lt_min hf.low hv) hd
    have hj := ht.matched i hg hf hexc (.inl (p.end_sign f rfl hB)) hez heu
    exact hj.trans_eq (congrArg (v b).g he)
  obtain ⟨p,f,K,d,hf,hd⟩ := hi r ⟨hr,le_rfl⟩
  exact ht.no_gap hact p f hf hg hd h₀ hB hw h₁ h₂ (h.persist hist hab hm hcmp hh)

end
end FourCycles.Slide
