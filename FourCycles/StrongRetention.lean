module

public import FourCycles.SmoothTour
public import FourCycles.TwoNests
public import FourCycles.Reduction

@[expose] public section

/-!
# Strong marks after retaining hyperbolic cycles

Lemmas 2.3 and 2.4. The trace perturbation vanishes at
the selected marks and has strictly positive trace. Hyperbolic
persistence concerns only finite lower counts.
-/

namespace FourCycles.Retention

open Filter Set
open scoped Topology

noncomputable section

def affineLine (F : Field) (u v : Affine) (e : ℝ) : Field :=
  ⟨u.perturb F.X e, v.perturb F.Y e⟩

theorem affineLine_quad (F : Field) (u v : Affine) (e : ℝ) :
    (affineLine F u v e).quad = F.quad := rfl

theorem affineLine_trace (F : Field) (u v : Affine) (e : ℝ) (a : Plane) :
    (affineLine F u v e).trace a = F.trace a + e * (u.x + v.y) := by
  unfold affineLine Affine.perturb Field.trace Poly.dx Poly.dy
  ring

theorem affineLine_fixed (F : Field) (u v : Affine) (e : ℝ) (a : Plane)
    (hu : u.eval a = 0) (hv : v.eval a = 0) :
    (affineLine F u v e).eval a = F.eval a := by
  have he : (affineLine F u v e).eval a = F.eval a + e • (u.eval a,v.eval a) := by
    ext <;> simp [affineLine,Field.eval,Poly.eval,Affine.perturb,Affine.eval] <;> ring
  rw [he,hu,hv,show ((0,0) : Plane) = 0 from rfl,smul_zero,add_zero]

def OneInput : Prop :=
  ∀ (F : Field) (a : Plane), 4 ≤ (F.nest a).encard → ∃ K, SmoothData F a K 4

def PairInput : Prop :=
  ∀ (F : Field) (a b : Plane) (k : ℕ), a ≠ b → 0 < k →
    2 ≤ (F.nest a).encard → (k : ℕ∞) ≤ (F.nest b).encard →
    ∃ K H, Convex ℝ K ∧ Convex ℝ H ∧ IsCompact K ∧ IsCompact H ∧ Disjoint K H ∧
      SmoothData F a K 2 ∧ SmoothData F b H k

def AffinePersistence : Prop :=
  ∀ (F : Field) (a : Plane) (u v : Affine) (k : ℕ), 0 < k →
    u.eval a = 0 → v.eval a = 0 → (k : ℕ∞) ≤ (F.hyperbolicNest a).encard →
    ∀ᶠ t in 𝓝 (0 : ℝ), (k : ℕ∞) ≤ ((affineLine F u v t).hyperbolicNest a).encard

/-- The mark continues and the finite hyperbolic count persists. -/
def CountsPersist (F : Field) (X : ℝ → Field) : Prop :=
  ∀ (a : Plane) (k : ℕ), 0 < k → (k : ℕ∞) ≤ (F.hyperbolicNest a).encard →
    ∃ c : ℝ → Plane, c 0 = a ∧ ContinuousAt c 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), (k : ℕ∞) ≤ ((X t).hyperbolicNest (c t)).encard

def SquarePersistence : Prop := ∀ F : Field, CountsPersist F F.toSquares

def QuadPersistence : Prop := ∀ F U : Field, CountsPersist F (F.addQuad U)

/-- Rank-one trace perturbation normal to the line through the two marks. -/
theorem boost {a b : Plane} (hab : a ≠ b) :
    ∃ u v : Affine, u.eval a = 0 ∧ u.eval b = 0 ∧ v.eval a = 0 ∧ v.eval b = 0 ∧
      0 < u.x + v.y := by
  let n := b.2 - a.2
  let m := a.1 - b.1
  let w : Affine := ⟨n,m,-n*a.1-m*a.2⟩
  have h : 0 < n*n + m*m := by
    by_cases he : n = 0
    · have hm : m ≠ 0 := by
        intro h
        exact hab (Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp he).symm)
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hm)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr he) (mul_self_nonneg _)
  refine ⟨w.scale n,w.scale m,?_,?_,?_,?_,h⟩ <;>
    simp only [Affine.scale,Affine.eval,w,m,n] <;> ring

private lemma trace_near (F : Field) (a : Plane) (u v : Affine) (hu : 0 < u.x + v.y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (affineLine F u v t).trace a ≠ 0 := by
  simp_rw [affineLine_trace]
  by_cases hz : F.trace a = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hz,zero_add]
    exact (mul_pos ht hu).ne'
  · have hc : ContinuousAt (fun t : ℝ => F.trace a + t * (u.x + v.y)) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using hz)).filter_mono nhdsWithin_le_nhds

/-- Rank-one perturbation with fixed quadratic part and fixed marks. -/
theorem strong_pair (hp : AffinePersistence) (F : Field) (a b : Plane) (k : ℕ)
    (hab : a ≠ b) (hk : 0 < k)
    (ha : 2 ≤ (F.hyperbolicNest a).encard) (hb : (k : ℕ∞) ≤ (F.hyperbolicNest b).encard) :
    ∃ G : Field, G.quad = F.quad ∧ G.strongPair k := by
  obtain ⟨u,v,ua,ub,va,vb,htr⟩ := boost hab
  have h₁ := hp F a u v 2 (by norm_num) ua va ha
  have h₂ := hp F b u v k hk ub vb hb
  have hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), (affineLine F u v t).strongPair k := by
    filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
      trace_near F a u v htr,trace_near F b u v htr] with t ha hb hta htb
    exact ⟨a,b,hab,hta,htb,ha,hb⟩
  obtain ⟨t,ht⟩ := hv.exists
  exact ⟨_,affineLine_quad F u v t,ht⟩

theorem pairRetention (hd : PairInput) (hp : AffinePersistence) : PairRetention := by
  intro F a b k hab hk ha hb
  obtain ⟨K,H,ck,ch,hk',hh,he,h₁,h₂⟩ := hd F a b k hab hk ha hb
  obtain ⟨u,e,r,_,_,_,_,hv⟩ := retain_two hab h₁.data h₂.data ck ch hk' hh he
  obtain ⟨t,ht,hq,hr⟩ := hv.exists
  obtain ⟨G,hG,hstrong⟩ := strong_pair hp (perturb F u t) (e t) (r t) k ht hk hq hr
  exact ⟨G,hG.trans (quad_fixed F u t),hstrong⟩

private lemma strong_one (hp : AffinePersistence) (F : Field) (a : Plane)
    (ha : 4 ≤ (F.hyperbolicNest a).encard) : ∃ G : Field, G.strongFour := by
  let u : Affine := ⟨1,0,-a.1⟩
  let v := Affine.const 0
  have hu := hp F a u v 4 (by norm_num) (by simp [u,Affine.eval]) (by simp [v]) ha
  have hv := trace_near F a u v (by simp [u,v,Affine.const])
  obtain ⟨t,htr,hc⟩ := (hv.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨affineLine F u v t,a,htr,hc⟩

private lemma squares_cont (F : Field) (c : ℝ → Plane) (hc : ContinuousAt c 0) :
    ContinuousAt (fun t => (F.toSquares t).trace (c t)) 0 := by
  dsimp only [Field.toSquares, Field.trace, Poly.dx, Poly.dy]
  fun_prop

private lemma quad_cont (F U : Field) (c : ℝ → Plane) (hc : ContinuousAt c 0) :
    ContinuousAt (fun t => (F.addQuad U t).trace (c t)) 0 := by
  dsimp only [Field.addQuad, Poly.addQuad, Field.trace, Poly.dx, Poly.dy]
  fun_prop

theorem genericRetention (hd : OneInput) (hp : AffinePersistence) (hq : SquarePersistence) :
    GenericRetention := by
  intro F a ha
  obtain ⟨K,hK⟩ := hd F a ha
  obtain ⟨u,e,_,_,hv⟩ := retain_one hK.data
  obtain ⟨t,ht⟩ := hv.exists
  obtain ⟨G,b,htr,hb⟩ := strong_one hp (perturb F u t) (e t) ht
  obtain ⟨c,he,hc,hm⟩ := hq G b 4 (by norm_num) hb
  refine ⟨G,?_⟩
  have hn := (squares_cont G c hc).eventually_ne (by simpa [he] using htr)
  filter_upwards [hn,hm] with s hs hs'
  exact ⟨c s,hs,hs'⟩

private lemma persist_pair {F : Field} {k : ℕ} (hk : 0 < k) (h : F.strongPair k)
    {X : ℝ → Field} (hX : X 0 = F) (hp : CountsPersist F X)
    (cont : ∀ (c : ℝ → Plane), ContinuousAt c 0 → ContinuousAt (fun t => (X t).trace (c t)) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (X t).strongPair k := by
  obtain ⟨a,b,hab,hn,hm,ha,hb⟩ := h
  obtain ⟨c,he,hc,h₁⟩ := hp a 2 (by norm_num) ha
  obtain ⟨d,hf,hd,h₂⟩ := hp b k hk hb
  have hcd : ∀ᶠ t in 𝓝 (0 : ℝ), c t - d t ≠ 0 :=
    (hc.sub hd).eventually_ne (by simpa [he,hf] using sub_ne_zero.mpr hab)
  have h₃ := (cont c hc).eventually_ne (by simpa [hX,he] using hn)
  have h₄ := (cont d hd).eventually_ne (by simpa [hX,hf] using hm)
  filter_upwards [h₁,h₂,h₃,h₄,hcd] with t ht₁ ht₂ ht₃ ht₄ hne
  exact ⟨c t,d t,sub_ne_zero.mp hne,ht₃,ht₄,ht₁,ht₂⟩

theorem pairPersistence (hq : SquarePersistence) (hp : QuadPersistence) : PairPersistence :=
  ⟨fun F _ hk h => persist_pair hk h F.toSquares_zero (hq F) (squares_cont F),
   fun F U _ hk h => persist_pair hk h (F.addQuad_zero U) (hp F U) (quad_cont F U)⟩

end
end FourCycles.Retention
