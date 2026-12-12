module

public import FourCycles.DistributionProof
public import FourCycles.Escape

@[expose] public section

/-! # Simultaneous retention for the bounded-field theorem (§2) -/

namespace FourCycles
open Set Filter
open scoped Topology
noncomputable section

namespace Flow

/-- Six samples determine the twelve quadratic coefficients. -/
def samples (f : Plane → Plane) : Coeff :=
  ![(1/2:ℝ) • (f (1,0) + f (-1,0)) - f (0,0),
    f (1,1) - f (1,0) - f (0,1) + f (0,0),
    (1/2:ℝ) • (f (0,1) + f (0,-1)) - f (0,0),
    (1/2:ℝ) • (f (1,0) - f (-1,0)),
    (1/2:ℝ) • (f (0,1) - f (0,-1)),f (0,0)]

theorem interpolate (F : Field) : coefficients F = samples F.eval := by
  funext i
  fin_cases i <;> ext <;> simp [coefficients,samples,Field.eval,Poly.eval] <;> ring

theorem sample_persistence (G : Field) (P : ℝ → Field)
    (he : ∀ z, (P 0).eval z = G.eval z) (hc : ∀ z, ContinuousAt (fun t => (P t).eval z) 0) :
    Retention.CountsPersist G P := by
  apply Retention.counts
  · have he' : coefficients (P 0) = coefficients G := by rw [interpolate,interpolate,funext he]
    exact congrArg field he'
  simp_rw [interpolate]
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> simp [samples] <;> fun_prop

end Flow

namespace Perko

theorem retention_three : RetentionThree := by
  intro F h₃
  rcases nest_alternatives (disk_marks F) (good_two F) (two_nest_distribution F) with
    ⟨a,he⟩ | ⟨a,b,hab,he,hb⟩
  · rw [he] at h₃
    obtain ⟨u,e,_,_,hv⟩ := Retention.retain_one (Retention.one_data (n := 3) (by norm_num) h₃).data
    obtain ⟨t,ht⟩ := hv.exists
    refine ⟨_,Retention.quad_fixed F u t,?_⟩
    intro P hp hc
    obtain ⟨d,_,_,hd⟩ := Flow.sample_persistence _ P hp hc (e t) 3 (by norm_num) ht
    exact hd.mono fun _ h => h.trans (encard_mono (fun _ hg => hg.1.1))
  have ha : 2 ≤ (F.nest a).encard := by
    rw [(disk_marks F).pair he,encard_union_eq ((disk_marks F).disjoint hab),hb] at h₃
    by_contra! hh
    have hv : (F.nest a).encard ≤ 1 :=
      (ENat.lt_add_one_iff (by simp : (1:ℕ∞) ≠ ⊤)).mp hh
    have := h₃.trans (add_le_add_left hv 1)
    norm_num at this
  obtain ⟨G,hG,c,d,hne,_,_,hc,hd⟩ := Retention.pair F a b 1 hab (by norm_num) ha hb.ge
  refine ⟨G,hG,?_⟩
  intro P hp ht
  have h := Flow.sample_persistence G P hp ht
  obtain ⟨u,hu,h₁,hh₁⟩ := h c 2 (by norm_num) hc
  obtain ⟨v,hv,h₂,hh₂⟩ := h d 1 (by norm_num) hd
  have hdiff : ∀ᶠ t in 𝓝 (0:ℝ), u t - v t ≠ 0 :=
    (h₁.sub h₂).eventually_ne (by simpa [hu,hv] using sub_ne_zero.mpr hne)
  filter_upwards [hh₁,hh₂,hdiff] with t ht₁ ht₂ hdiff
  have hdis := (disk_marks (P t)).disjoint (sub_ne_zero.mp hdiff)
  calc
    3 = (2:ℕ∞) + 1 := by norm_num
    _ ≤ ((P t).nest (u t)).encard + ((P t).nest (v t)).encard :=
      add_le_add (ht₁.trans ((P t).hyperbolic_count _)) (ht₂.trans ((P t).hyperbolic_count _))
    _ = ((P t).nest (u t) ∪ (P t).nest (v t)).encard := (encard_union_eq hdis).symm
    _ ≤ _ := encard_mono (union_subset (fun _ h => h.1) (fun _ h => h.1))

end Perko
end
end FourCycles
