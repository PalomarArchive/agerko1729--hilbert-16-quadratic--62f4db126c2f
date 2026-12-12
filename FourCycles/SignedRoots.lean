module

public import FourCycles.SignatureCharts
public import FourCycles.DoubleCount

@[expose] public section

/-! # Regularizing with the signs of the chart coefficients prescribed -/

open Set Filter
open scoped Topology
namespace FourCycles.Signed
open Perko
noncomputable section
variable {c : Chart} {d e : ℝ}

theorem opposite {S : Chart → Prop} (hf : c.field.strongFour) (hc : c.regularChart) (hs : S c)
    (hu : ∀ v, S v → v.useful) (hr : ∀ v, S v → S v.reflect) :
    ∃ v : Chart, S v ∧ ∃ w : v.Roots, w.params.reduced ∧ w.params.field.upperFour := by
  obtain ⟨v,hv,ht,hh⟩ : ∃ v : Chart, v.regularChart ∧ v.field.upperFour ∧ S v := by
    rcases c.reflect_upper hf with hm | hm
    · exact ⟨c,hc,hm,hs⟩
    exact ⟨c.reflect,c.reflect_regular hc,hm,hr _ hs⟩
  obtain ⟨b,hp,hs',h₄⟩ := ht
  have ht : v.field.upperFour := ⟨b,hp,hs',h₄⟩
  rcases Chart.classify_roots (Chart.strong_mark h₄) hp
    hv.2.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
  · exact ⟨v,hh,w,w.reduced hv ht (hu _ hh),w.upperFour ht⟩
  exact (w.params.reduced_not_upperFour (w.reduced hv (hu _ hh)) (w.upperFour ht)).elim

theorem one_root (hf : c.field.strongFour) (hg : c.gap < 0) :
    ∃ p : Params, p.reduced ∧ 1+4*p.k*p.C<0 ∧ p.field.upperFour := by
  have hc : Continuous (fun t => (c.line t).gap) := by unfold Chart.gap Chart.line; fun_prop
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (c.line t).gap < 0 :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hg)
  obtain ⟨t,hr,h₄,hs⟩ := (c.regular_frequently.and_eventually ((c.line_persists hf).and hn)).exists
  obtain ⟨v,hg,w,hp,hh⟩ := opposite (S := fun u => u.gap < 0) h₄ hr hs
    (fun _ h => Or.inl h) (by simp [Chart.gap,Chart.reflect])
  have he : (1+4*w.params.k*w.params.C)*v.B^2 = v.gap := by
    have hb := w.B_ne
    dsimp [Chart.Roots.params, Params.k,Chart.gap]; field_simp
  exact ⟨w.params,hp,neg_of_mul_neg_left (he.trans_lt hg) (sq_nonneg _),hh⟩

def strict (d e : ℝ) (c : Chart) : Prop :=
  -(1/2) < c.q ∧ c.q < 1 ∧ 0 < c.score ∧ 0 < d*c.q ∧ 0 < e*c.C

theorem perturb (hf : c.field.strongFour) (hq : -(1/2)<c.q) (hk : c.q < 1) (hs : 0 ≤ c.score)
    (hd : 0 < d*c.q) (he : 0 < e*c.C) : ∃ v : Chart, v.field.strongFour ∧ strict d e v := by
  let u := fun t : ℝ => { c with C := c.C+t }
  have hz : u 0 = c := by simp [u]
  have hc : Continuous (fun t => Flow.coefficients (u t).field) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Flow.coefficients,u,Chart.field] <;> (try apply And.intro) <;> fun_prop
  have hev := Retention.eventually_strongFour (X := fun t => (u t).field) hf
    (congrArg Chart.field hz) hc.continuousAt
  have hec : Continuous (fun t => e*(u t).C) := by unfold u; fun_prop
  have he' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < e*(u t).C :=
    continuousAt_const.eventually_lt hec.continuousAt (by simpa only [hz] using he)
  obtain ⟨t,ht,h₄,he⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually (hev.and he')).exists
  refine ⟨u t,h₄,hq,hk,?_,hd,he⟩
  have hp : 0 < 1+2*c.q := by linarith
  have hinc : 0 < (1-c.q)*(1+2*c.q)^2*t := by positivity
  dsimp only [u,Chart.score] at hs ⊢
  linarith only [hs,hinc]

theorem near (h : strict d e c) : ∀ᶠ t in 𝓝 (0:ℝ), strict d e (c.line t) := by
  have hq : Continuous (fun t => (c.line t).q) := by unfold Chart.line; fun_prop
  have hs : Continuous (fun t => (c.line t).score) := by unfold Chart.score Chart.line; fun_prop
  have hd : Continuous (fun t => d*(c.line t).q) := by unfold Chart.line; fun_prop
  have he : Continuous (fun t => e*(c.line t).C) := by unfold Chart.line; fun_prop
  rw [← c.line_zero] at h
  filter_upwards [continuousAt_const.eventually_lt hq.continuousAt h.1,
    hq.continuousAt.eventually_lt continuousAt_const h.2.1,
    continuousAt_const.eventually_lt hs.continuousAt h.2.2.1,
    continuousAt_const.eventually_lt hd.continuousAt h.2.2.2.1,
    continuousAt_const.eventually_lt he.continuousAt h.2.2.2.2] with t hq hk hs hd he
  exact ⟨hq,hk,hs,hd,he⟩

theorem three_roots (hf : c.field.strongFour) (hq : -(1/2)<c.q) (hk : c.q < 1)
    (hs : 0 ≤ c.score) (hd : 0 < d*c.q) (he : 0 < e*c.C) :
    ∃ p : Params, p.reduced ∧ 0<p.θ ∧ 0<d*p.q ∧ 0<e*p.C ∧ p.field.upperFour := by
  obtain ⟨u,hu,hs⟩ := perturb hf hq hk hs hd he
  obtain ⟨t,hr,h₄,hs⟩ := (u.regular_frequently.and_eventually ((u.line_persists hu).and (near hs))).exists
  obtain ⟨v,⟨hl,hm,hv,hd,he⟩,w,hp,hh⟩ := opposite h₄ hr hs
    (fun _ h => Or.inr ⟨h.1,h.2.1,h.2.2.1⟩) (by simp [strict,Chart.score,Chart.reflect])
  have hB := w.B_ne
  have ha : 0 < 1+2*v.q := by linarith
  have hpos : 0 < v.B^2 * ((1-v.q)*(1+2*v.q)^2) := by positivity
  have hid : w.params.θ * (v.B^2 * ((1-v.q)*(1+2*v.q)^2)) = v.score := by
    dsimp only [Params.θ,Params.k,Chart.Roots.params,Chart.score]
    have hn := (sub_pos.mpr hm).ne'
    have hn' : 1+v.q*2 ≠ 0 := by linarith
    field_simp
  refine ⟨w.params,hp,pos_of_mul_pos_left (hv.trans_eq hid.symm) hpos.le,hd,?_,hh⟩
  change 0 < e*(v.C/v.B^2)
  rw [←mul_div_assoc]
  exact div_pos he (sq_pos_of_ne_zero hB)

end
end FourCycles.Signed
