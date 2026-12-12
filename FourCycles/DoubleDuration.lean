module

public import FourCycles.CutContact

@[expose] public section

/-!
# Duration tests on balanced damping pairs (§§6, 10 and 12)

A quarter bound and strictly ordered slopes at equal-height force
contacts suffice for the multiplier inequality. The signs follow
from the time orientation of the physical damping clocks.
-/

noncomputable section

open Set
namespace FourCycles.DoubleParams.Graph
open Excursion

variable {p : DoubleParams} {m : ℝ} {g : Graph p m}
variable {ε r x y x' y' : ℝ}

namespace Track

variable (v : g.Track ε r x y)

private def relabel {W : ℝ → ℝ} {h σ d : ℝ} (l : Excursion.Leg 0 h σ W)
    (he : σ = d) : Excursion.Leg 0 h d W where
  speed := l.speed
  clock := l.clock
  cont := l.cont
  ctime := l.ctime
  pos := l.pos
  energy := by rw [← he]; exact l.energy
  time := l.time

structure Realization where
  f : CutFlight v.Q
  h : f.h = v.h
  p₀ : f.p.speed 0 = if ε = 1 then -g.d.v r else g.u.v r
  n₀ : f.n.speed 0 = if ε = 1 then g.u.v r else -g.d.v r
  eq : f.duration = ε*(g.τ (v.u v.h)-g.τ r)
  loss : f.loss f.h = 0
  rest : g.u.v (v.u v.h) = 0 → g.d.v (v.u v.h) = 0 →
    f.n.speed f.h = 0 ∧ f.p.speed f.h = 0

theorem realize (hs : ε^2=1) : Nonempty v.Realization := by
  let u := v.leg g.u 1 hs (by norm_num) (fun z hz => by rw [one_mul]; exact g.pos z hz)
  let d := v.leg g.d (-1) hs (by norm_num) (fun z hz => by rw [neg_one_mul,neg_pos]; exact g.neg z hz)
  have hu : u.clock 0 = 0 := by simp [u,leg,v.initial]
  have hd : d.clock 0 = 0 := by simp [d,leg,v.initial]
  have hi := v.balance
  unfold I at hi
  by_cases h : ε = 1
  · let f : CutFlight v.Q := ⟨v.h,v.hp,relabel d (by rw [h]; norm_num),
      relabel u (by rw [h]; norm_num),hd,hu⟩
    refine ⟨⟨f,rfl,?_,?_,?_,?_,?_⟩⟩
    · simp only [f,relabel,d,leg,v.initial,neg_one_mul,ite_eq_left h]
    · simp only [f,relabel,u,leg,v.initial,one_mul,ite_eq_left h]
    · dsimp [f,CutFlight.duration,relabel,u,d,leg,τ]; ring
    · dsimp [f,CutFlight.loss,relabel,u,d,leg]; linarith only [hi]
    · intro a b; simp [f,relabel,u,d,leg,a,b]
  have h' : ε = -1 := by
    have he : (ε-1)*(ε+1)=0 := by linarith only [hs]
    linarith only [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h)]
  let f : CutFlight v.Q := ⟨v.h,v.hp,relabel u (by rw [h']; norm_num),
    relabel d (by rw [h']; norm_num),hu,hd⟩
  refine ⟨⟨f,rfl,?_,?_,?_,?_,?_⟩⟩
  · simp only [f,relabel,u,leg,v.initial,one_mul,ite_eq_right h]
  · simp only [f,relabel,d,leg,v.initial,neg_one_mul,ite_eq_right h]
  · dsimp [f,CutFlight.duration,relabel,u,d,leg,τ]; ring
  · dsimp [f,CutFlight.loss,relabel,u,d,leg]; linarith only [hi]
  · intro a b; simp [f,relabel,u,d,leg,a,b]

theorem dominates_after (w : g.Track ε r x' y') (hp : p.regular) (hs : ε^2=1)
    (hv : g.u.v (v.u v.h) = 0) (hn : g.d.v (v.u v.h) = 0)
    (hcross : ∀ t ∈ Ioo 0 (min v.h w.h), p.D (v.u t) = p.D (w.u t) →
      p.slope (v.u t) < p.slope (w.u t) ∧ ∀ s ∈ Ioo t v.h, p.slope (v.u s) < 1/4) :
    ε*g.τ (w.u w.h) < ε*g.τ (v.u v.h) := by
  obtain ⟨a⟩ := v.realize hs
  obtain ⟨b⟩ := w.realize hs
  have he := w.not_ordered v hs (by simp [W,hv,hn])
  rw [min_comm] at he
  have H : b.f.duration < a.f.duration := by
    apply a.f.longer_after b.f ⟨a.n₀.trans b.n₀.symm,a.p₀.trans b.p₀.symm⟩ (a.rest hv hn) b.loss
    · rwa [a.h,b.h]
    · rw [a.h]
      exact fun x hx => (v.Qd hp hs hx).differentiableAt
    · rw [b.h]
      exact fun x hx => (w.Qd hp hs hx).differentiableAt
    rw [a.h,b.h]
    intro t ht he
    have h₁ := (lt_min_iff.mp ht.2).1
    have h₂ := (lt_min_iff.mp ht.2).2
    have hh : ε ≠ 0 := by intro he; simp [he] at hs
    rw [(v.Qd hp hs ⟨ht.1,h₁⟩).deriv,(w.Qd hp hs ⟨ht.1,h₂⟩).deriv]
    obtain ⟨hh,hb⟩ := hcross t ht (mul_left_cancel₀ hh he)
    exact ⟨hh,fun u hu => (v.Qd hp hs ⟨ht.1.trans hu.1,hu.2⟩).deriv.symm ▸ hb u hu⟩
  rw [a.eq,b.eq] at H
  linarith only [H]

theorem dominates (w : g.Track ε r x' y') (hp : p.regular) (hs : ε^2=1)
    (hv : g.u.v (v.u v.h) = 0) (hn : g.d.v (v.u v.h) = 0)
    (hbound : ∀ z ∈ Ioo x y, p.slope z < 1/4)
    (hcross : ∀ z ∈ Ioo x y, ∀ u ∈ Ioo x' y', p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : ε*g.τ (w.u w.h) < ε*g.τ (v.u v.h) := by
  refine v.dominates_after w hp hs hv hn ?_
  intro t ht he
  have h₁ := (lt_min_iff.mp ht.2).1
  have h₂ := (lt_min_iff.mp ht.2).2
  exact ⟨hcross _ (v.in_pair ⟨ht.1,h₁⟩) _ (w.in_pair ⟨ht.1,h₂⟩)
    (v.match_F w hs (Ioo_subset_Icc_self ht)) he,
      fun u hu => hbound _ (v.in_pair ⟨ht.1.trans hu.1,hu.2⟩)⟩

end Track

theorem Low.attracts_of_contacts (h : g.Low y) (hp : p.regular)
    (hbound : ∀ z ∈ Ioo g.l 1, p.slope z < 1/4)
    (hcross : ∀ z ∈ Ioo g.l 1, ∀ u ∈ Ioo 1 y, p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : g.τ y < g.τ g.l := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hf := e.dominates i hp (by norm_num) (by rw [he,g.ul]) (by rw [he,g.dl]) hbound hcross
  simpa only [he,hi,one_mul] using hf

theorem High.attracts_of_contacts (h : g.High x) (hp : p.regular)
    (hbound : ∀ z ∈ Ioo p.K g.h, p.slope z < 1/4)
    (hcross : ∀ z ∈ Ioo p.K g.h, ∀ u ∈ Ioo x p.K, p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : g.τ g.h < g.τ x := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hf := e.dominates i hp (by norm_num) (by rw [he,g.uh]) (by rw [he,g.dh]) hbound hcross
  simpa only [he,hi,neg_one_mul,neg_lt_neg_iff] using hf

theorem High.repels_of_contacts (h : g.High g.l) (hp : p.regular)
    (hbound : ∀ z ∈ Ioo g.l p.K, p.slope z < 1/4)
    (hcross : ∀ z ∈ Ioo g.l p.K, ∀ u ∈ Ioo p.K g.h, p.F z = p.F u → p.D z = p.D u →
      p.slope z < p.slope u) : g.τ g.l < g.τ g.h := by
  obtain ⟨e,i,he,hi⟩ := h.tracks hp
  have hf := i.dominates e hp (by norm_num) (by rw [hi,g.ul]) (by rw [hi,g.dl]) hbound hcross
  simpa only [he,hi,neg_one_mul,neg_lt_neg_iff] using hf

end FourCycles.DoubleParams.Graph
