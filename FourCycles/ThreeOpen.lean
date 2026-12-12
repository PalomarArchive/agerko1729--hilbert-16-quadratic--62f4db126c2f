module

public import FourCycles.WeakThree
public import FourCycles.OpenMinimum

@[expose] public section

/-! # Opening three regular zeros by one common perturbation -/

namespace FourCycles.Confinement
open Set Filter
open scoped Topology
noncomputable section

def SimpleThree (f : ℝ → ℝ) (L R : ℝ) :=
  ∃ x y z, L < x ∧ x < y ∧ y < z ∧ z < R ∧ SimpleRoot f x ∧ SimpleRoot f y ∧ SimpleRoot f z

theorem Three.opens {D : ℝ × ℝ → ℝ} {l r : ℝ}
    (h : Three (atPar D 0) l r)
    (ha : ∀ x ∈ Ioo l r, AnalyticAt ℝ D (0,x))
    (hp : ∀ x, Restoration.Neutral (atPar D 0) l r x → 0 < iteratedDeriv 2 (atPar D 0) x)
    (hs : ∀ x, Restoration.Neutral (atPar D 0) l r x →
      ∀ᶠ u in 𝓝[<] (0:ℝ), atPar D u x < 0) :
    ∀ᶠ u in 𝓝[<] (0:ℝ), SimpleThree (atPar D u) l r := by
  have two {x a b : ℝ} (hn : Restoration.Neutral (atPar D 0) l r x) (hx : x ∈ Ioo a b) :=
    min_near hx (ha x hn.1.1) hn.1.2 hn.2 (hp x hn) (hs x hn)
  have one {x a b : ℝ} (hz : Restoration.ZeroAt (atPar D 0) l r x) (hx : x ∈ Ioo a b) :
      ∀ᶠ u in 𝓝[<] (0:ℝ), ∃ y ∈ Ioo a b, SimpleRoot (atPar D u) y := by
    by_cases hd : deriv (atPar D 0) x = 0
    · filter_upwards [two ⟨hz,hd⟩ hx] with u hu
      obtain ⟨y,hy,hs⟩ := hu.1
      exact ⟨y,⟨hy.1,hy.2.trans hx.2⟩,hs⟩
    · exact (simple_near hx (ha x hz.1) ⟨hz.2,hd⟩).filter_mono nhdsWithin_le_nhds
  rcases h with ⟨x,y,z,hxy,hyz,hx,hy,hz⟩ | ⟨x,y,hne,hx,hy⟩ | ⟨x,hx,hxx⟩
  · obtain ⟨a,hxa,hay⟩ := exists_between hxy
    obtain ⟨b,hyb,hbz⟩ := exists_between hyz
    filter_upwards [one hx ⟨hx.1.1,hxa⟩,one hy ⟨hay,hyb⟩,one hz ⟨hbz,hz.1.2⟩]
      with u h₁ h₂ h₃
    obtain ⟨s,hs,hs'⟩ := h₁
    obtain ⟨t,ht,ht'⟩ := h₂
    obtain ⟨v,hv,hv'⟩ := h₃
    exact ⟨s,t,v,hs.1,hs.2.trans ht.1,ht.2.trans hv.1,hv.2,hs',ht',hv'⟩
  · rcases lt_or_gt_of_ne hne with h|h
    · obtain ⟨a,ha,hb⟩ := exists_between h
      filter_upwards [two hx ⟨hx.1.1.1,ha⟩,one hy ⟨hb,hy.1.2⟩] with u h₁ h₂
      obtain ⟨⟨s,hs,hs'⟩,⟨t,ht,ht'⟩⟩ := h₁
      obtain ⟨v,hv,hv'⟩ := h₂
      exact ⟨s,t,v,hs.1,hs.2.trans ht.1,ht.2.trans hv.1,hv.2,hs',ht',hv'⟩
    · obtain ⟨a,ha,hb⟩ := exists_between h
      filter_upwards [one hy ⟨hy.1.1,ha⟩,two hx ⟨hb,hx.1.1.2⟩] with u h₁ h₂
      obtain ⟨s,hs,hs'⟩ := h₁
      obtain ⟨⟨t,ht,ht'⟩,⟨v,hv,hv'⟩⟩ := h₂
      exact ⟨s,t,v,hs.1,hs.2.trans ht.1,ht.2.trans hv.1,hv.2,hs',ht',hv'⟩
  · exact ((hp x hx).ne' hxx).elim


end
end FourCycles.Confinement
