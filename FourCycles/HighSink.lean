module

public import FourCycles.UpperPair
public import FourCycles.CommonWidths

@[expose] public section

/-!
# Larger direction at an indefinite sink (§10.5)

With oblique index below minus one, the reference-slope test excludes
the large root ratios forced by the original high angular index.
-/

noncomputable section
open Set
namespace FourCycles.Oblique

variable {p : Params}

theorem high_range (hp : p.indefinite) (hq : 1/3 ≤ p.q) (hq' : p.q < 1/2)
    (hA : 2 < p.A) (hα : 0 < p.α) (hβ : p.θ < p.β) : chartRange p (1/2) := by
  have hq₀ := hp.2.2.1
  have hk : 0 < p.k := sub_pos.mpr hp.2.2.2
  have hC := hp.2.1
  have hθ : 0 < p.θ := by unfold Params.θ; positivity
  have hβ₀ := hθ.trans hβ
  have ht : 2/3 < p.p := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have ht' : p.p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h₁ : p.pStar < p.p := by unfold Params.pStar Params.k; linarith
  have h₂ : p.f p.p < 0 := by
    apply div_neg_of_neg_of_pos _ hk
    apply mul_neg_of_pos_of_neg (sub_pos.mpr ht')
    unfold Params.k
    linarith
  exact ⟨hp.1,⟨hq₀,hq',hC.ne',hθ⟩,hα,hβ,h₁,h₂.trans (div_pos hθ hβ₀)⟩

theorem large_root (hp : p.indefinite) :
    p.k*(plus p)^2-plus p = p.C ∧ 1 < p.k*plus p := by
  have hk : 0 < p.k := sub_pos.mpr hp.2.2.2
  have hd : 1 < disc p := by unfold disc; linarith only [mul_pos hk hp.2.1]
  have hr := Real.sq_sqrt (zero_lt_one.trans hd).le
  have hs : 1 < Real.sqrt (disc p) := by nlinarith only [hd,hr,Real.sqrt_nonneg (disc p)]
  unfold plus
  constructor
  · field_simp
    change Real.sqrt (disc p)^2 = 1+4*p.k*p.C at hr
    linarith only [hr]
  field_simp
  linarith only [hs]

theorem large_root_sign (hp : p.indefinite) (hq : p.q < 1/2) :
    (crit p < p.C → c p (plus p) < 0) ∧ (p.C < crit p → 0 < c p (plus p)) := by
  obtain ⟨hr,hp'⟩ := large_root hp
  have hq' : 0 < 1-2*p.q := by linarith
  have h₀ : 0 < p.k*plus p*(1-2*p.q)+p.q :=
    add_pos (mul_pos (zero_lt_one.trans hp') hq') hp.2.2.1
  have he : c p (plus p)*(p.k*plus p*(1-2*p.q)+p.q) = p.q-p.C*(1-2*p.q)^2 := by
    rw [←hr]
    unfold c Params.k; ring
  constructor
  · intro h
    apply neg_of_mul_neg_left _ h₀.le
    rw [he]
    exact sub_neg.mpr ((div_lt_iff₀ (sq_pos_of_pos hq')).mp h)
  intro h
  apply pos_of_mul_pos_left _ h₀.le
  rw [he]
  exact sub_pos.mpr ((lt_div_iff₀ (sq_pos_of_pos hq')).mp h)

theorem high_upper_exists (hp : p.indefinite) (hs : chartRange p (1/2)) (hC : crit p < p.C) :
    ∃ u : Upper (1/2), u.p = p ∧ u.r = plus p ∧ 0 < u.w := by
  obtain ⟨hr,hr'⟩ := large_root hp
  have hk : 0 < p.k := sub_pos.mpr hp.2.2.2
  have hx := pos_of_mul_pos_right (zero_lt_one.trans hr') hk.le
  have hn := (large_root_sign hp hs.2.1.2.1).1 hC
  have hQ : Q p (plus p) < -1 := by
    apply (div_lt_iff_of_neg hn).mpr
    unfold c
    linarith only [mul_pos hx hp.2.2.1]
  have hσ : σ p (plus p) = -1 := ite_eq_left hn
  have hB : 0 < (1+2*Q p (plus p))*σ p (plus p)*mixed p (plus p) := by
    unfold mixed
    rw [hσ]
    have h₁ : 1+2*Q p (plus p) < 0 := by linarith
    have h₂ : 2*p.q*Q p (plus p)-1-p.q < 0 := by
      linarith only [hp.2.2.1,mul_lt_mul_of_pos_left hQ hp.2.2.1]
    linarith only [mul_pos_of_neg_of_neg h₁ h₂]
  obtain ⟨v,l,hv,hv',hl,hfac⟩ := damping_roots_of_signs p (plus p) hp.1 hp.2.2.1 hs.2.2.1
    (hs.2.1.2.2.2.trans hs.2.2.2.1) hr hn.ne hB
  let u : Upper (1/2) := ⟨p,plus p,v,l,hs,le_rfl,hr,hn.ne,hQ,hv,hv',hl,hfac⟩
  refine ⟨u,rfl,rfl,?_⟩
  change 0 < w p (-Q p (plus p))
  rw [w_eq _ hn.ne]
  exact div_pos_of_neg_of_neg (by norm_num) hn

theorem Upper.unique_of_large {cut : ℝ} (u : Upper cut)
    (hb : 0 < u.b) (hbig : u.P/5 ≤ u.b) (hw : 0 < u.w)
    {m : Plane} (hm : m ∈ u.p.field.good) (hm' : 0 < m.2) :
    (u.p.field.nest m).encard ≤ 1 := by
  let v := u.params hb
  let e := u.change hb
  have hm₀ : 0 < (e.map m).2 := by
    rw [u.change_ordinate hb]
    exact div_pos (ordinate_mark_pos _ _ u.hr u.hc hm hm') (u.small_pos hb)
  have hq : v.q < 0 := by rw [u.q_eq hb]; linarith [u.a_gt]
  have hs := u.residues hb (ε := 1) (by simpa)
  simp only [one_mul] at hs
  have hu : (v.field.nest (e.map m)).Subsingleton := by
    apply v.unique_of_sign (u.regular hb) hm₀ (-1)
    intro g hg
    rw [neg_one_mul,neg_pos]
    by_contra! hn
    have hh := hg hq
    change -(u.params hb).q*g.h < (1-(u.params hb).q)*(u.params hb).K at hh
    rw [u.q_eq hb,neg_neg,sub_neg_eq_add] at hh
    obtain ⟨c,_,_⟩ := g.contact_of_nonneg (u.regular hb) (hq.trans zero_lt_one)
      hs.1 hs.2.1 hs.2.2.1 hn (by
        intro y hy
        have hy' := zero_lt_one.trans ((u.regular hb).1.trans hy.1)
        have hcap := (mul_lt_mul_of_pos_left hy.2 (zero_lt_one.trans u.a_gt)).trans hh
        exact (u.exterior_slope hb hw hy' (.inr hy.1) hcap).trans (v.gamma_lt (u.regular hb)))
    obtain ⟨t,_,_,he,hd⟩ := UpperMean.contact_pair v (u.regular hb) u.a_gt
      (u.q_eq hb) hb (u.K_eq hb) c
    simp only [one_mul] at he hd
    exact hbig.not_gt (t.at_gap u.a_gt hs.2.1 hs.2.2.1 he hd).1
  rw [e.nest_count m]
  exact encard_le_one_iff_subsingleton.mpr hu

theorem high_negative_no_four (hp : p.indefinite) (hq : 1/3 ≤ p.q) (hq' : p.q < 1/2)
    (hA : 2 < p.A) (hα : 0 < p.α) (hβ : p.θ < p.β) (hC : crit p < p.C) : ¬p.four := by
  intro hf
  have hs := high_range hp hq hq' hA hα hβ
  have hr := p.saddleRange_of_positive hp.1 hp.2.2.1 hp.2.2.2
  obtain ⟨z,hz⟩ := Saddle.short_of_four p hr hf
  have hg := z.gap_of_short hr (by linarith) (sub_pos.mpr hp.2.2.2) hα hz
  obtain ⟨u,rfl,hr',hw⟩ := high_upper_exists hp hs hC
  have hbig : u.P/5 < u.b := by
    have h₀ : 1/5 ≤ u.p.t*u.p.q := by
      linarith only [mul_le_mul_of_nonneg_left hq u.t_pos.le,u.p.t_mul u.q_den.ne']
    have hi := u.b_gt hw (u.y_lt hg)
    unfold Upper.b₀ at hi
    linarith only [hi,mul_le_mul_of_nonneg_right h₀ u.P_pos.le]
  have hb := (div_pos u.P_pos (show (0:ℝ)<5 by norm_num)).trans hbig
  obtain ⟨m,hm,hm',hc⟩ := hf
  have hh := u.unique_of_large hb hbig.le hw hm'.1 hm
  have ht : u.p.field.cyclesIn m upperHalfPlane ⊆ u.p.field.nest m := fun _ h => h.1.1
  exact (by norm_num : ¬ (4:ℕ∞) ≤ 1) (hc.trans ((encard_mono ht).trans hh))

end FourCycles.Oblique
