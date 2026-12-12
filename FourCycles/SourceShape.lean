module

public import FourCycles.HighReduction

@[expose] public section

/-!
# Necessary source coefficients (§11)

The smooth part of the restoring force has its maximum to the
right of the damping root. This follows from the height-pair
comparison at a single force contact.
-/
noncomputable section
open Set
namespace FourCycles.Saddle

structure Source (p : Params) where
  hp : p.indefinite
  α : p.α < 0
  β : p.θ < p.β
  w : Shape p
  c : 1 < w.c
  eqn : p.f w.b = p.θ/p.β
  below : p.p < w.b
  upper : p.p < 2/3

variable {p : Params}

theorem source_of_match (hp : p.indefinite) (ha : p.α < 0) (hm : matched p)
    (hu : 1/3 ≤ p.q ∨ p.p < 2/3) : Nonempty (Source p) := by
  have ht := theta_pos p hp
  have hb := (source_test p hp ha.le hm).1
  have hb' := ht.trans hb
  have hk := k_pos p hp
  obtain ⟨w,hc,he⟩ := Shape.exists_level hk (div_pos ht hb') ((div_lt_one hb').mpr hb)
  obtain ⟨l,n,hl,hlA,hAn,hh,hw⟩ := hm.1
  have hn := hp.1.trans hAn
  have hln := hlA.trans hAn
  have hs := sub_pos.mpr (S_mono p hp hl hln)
  have hg := gap p hp hl hlA hAn hh
  rw [hw,sub_self] at hg
  have hg' := (mul_eq_zero.mp hg.symm).resolve_left hs.ne'
  have hT := (one_div_pos.mpr (sub_pos.mpr hAn)).trans (paired_bounds p hp hl hlA hAn).2.2
  have hd : p.θ/p.β < D p l n := by
    rw [div_lt_iff₀ hb']
    linarith only [hg',mul_neg_of_neg_of_pos ha hT]
  have hd' : D p l n < 1 := (paired_bounds p hp hl hlA hAn).1.trans
    ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨v,hv,he'⟩ := Shape.exists_level hk ((div_pos ht hb').trans hd) hd'
  have hvw : v.b < w.b := by
    by_contra! h
    have hf : p.f v.b ≤ p.f w.b :=
      div_le_div_of_nonneg_right (mul_le_mul (sub_le_sub_left h 1)
        (sub_le_sub_left h p.k) (sub_nonneg.mpr v.kin) (sub_pos.mpr w.one).le) hk.le
    rw [he',he] at hf
    exact hd.not_ge hf
  have hU : v.U l = v.U n := by
    unfold Shape.U
    rw [he']
    have h := div_mul_cancel₀ (J p n-J p l) hs.ne'
    change D p l n*(S p n-S p l) = _ at h
    linarith only [h]
  have hpv : p.p < v.b := by
    by_contra! h
    have h₁ : v.b ≤ 2/3 := by
      rcases hu with hq | hq
      · have hk' : p.k ≤ 2/3 := by unfold Params.k; linarith
        exact v.kin.trans hk'
      exact h.trans hq.le
    obtain ⟨s,hp'⟩ := v.peak.pair_of_eq hl hln hU
    have hf := v.small (p.saddleRange_of_cases (.inl hp)) s hv (by linarith) h
    rw [Shape.Δ,hp',hh,sub_self] at hf
    exact lt_irrefl _ hf
  have h₁ : p.p < 2/3 := by
    rcases hu with hq | hq
    · have hk' : p.k ≤ 2/3 := by unfold Params.k; linarith
      exact hpv.trans_le (v.kin.trans hk')
    exact hq
  exact ⟨⟨hp,ha,hb,w,hc,he,hpv.trans hvw,h₁⟩⟩

theorem source_of_four (hp : p.indefinite) (ha : p.α < 0) (hm : p.field.upperFour)
    (hu : 1/3 ≤ p.q ∨ p.p < 2/3) : Nonempty (Source p) := by
  obtain ⟨a,hy,_,h₄⟩ := hm
  have h := regular_nest (p.saddleRange_of_cases (.inl hp)) hy
  exact source_of_match hp ha (h.matched (Perko.Chart.strong_mark h₄)) hu

namespace Source
variable (s : Source p)
include s
theorem pos : 0 < p.p := (z_mem s.hp.1).1
theorem one : p.p < 1 := (z_mem s.hp.1).2
theorem hk : 0 < p.k := k_pos p s.hp
theorem hq : 0 < p.q := s.hp.2.2.1
theorem hβ : 0 < p.β := (theta_pos p s.hp).trans s.β
theorem b_lt : s.w.b < p.k := by have := s.c; unfold Shape.c at this; linarith
theorem radius : p.A < p.k/p.q := by
  have h := s.below.trans s.b_lt
  unfold Params.p Params.k at h
  rw [div_lt_iff₀ (by linarith [s.hp.1])] at h
  rw [lt_div_iff₀ s.hq,Params.k]
  linarith only [h]
theorem small : p.A < 2 := by
  have h := (div_lt_iff₀ (show 0 < 1+p.A by linarith [s.hp.1])).mp s.upper
  linarith only [h]
theorem level : p.β*p.f s.w.b = p.θ := by rw [s.eqn,mul_div_cancel₀ _ s.hβ.ne']

def N := (1-s.w.b)*(p.k-s.w.b)
theorem N_pos : 0 < s.N := mul_pos (sub_pos.mpr s.w.one) (sub_pos.mpr s.b_lt)
theorem N_upper : s.N < (1-p.p)*(p.k-p.p) :=
  mul_lt_mul (sub_lt_sub_left s.below 1) (sub_le_sub_left s.below.le p.k)
    (sub_pos.mpr s.b_lt) (sub_pos.mpr s.one).le
theorem N_eq : p.β*s.N = p.k*p.C + p.γ := by
  have h := s.level
  rw [Params.f,theta_eq] at h
  have hk := s.hk.ne'
  field_simp at h
  unfold N
  linarith only [h]

end Source

theorem source_high_no_four (hp : p.indefinite) (ha : p.α < 0)
    (hq : 1/3 ≤ p.q) (hA : p.k/p.q ≤ p.A) : ¬ p.field.upperFour := by
  intro hf
  obtain ⟨s⟩ := source_of_four hp ha hf (.inl hq)
  exact s.radius.not_ge hA

end FourCycles.Saddle
