module

public import FourCycles.SinhHeight

@[expose] public section

/-! # Growth of J(l)/J(n) in the higher-index sink comparison -/

namespace FourCycles.SinhPair
open Real FourCycles.Saddle Set Filter
open scoped Topology
noncomputable section
variable {p : Params}

theorem j_gain {l n : ℝ → ℝ} {a dl dn : ℝ}
    (hp : SinkRange p) (hq : 1/3 < p.q) (hcase : 1/2 ≤ p.q ∨ p.A ≤ 2)
    (hl : HasDerivAt l dl a) (hn : HasDerivAt n dn a) (hl' : dl < 0) (hn' : 0 < dn)
    (hv : ∀ᶠ t in 𝓝 a, 0 < l t ∧ l t < n t ∧ height p (l t) = height p (n t))
    (hj : J p (n a) ≤ J p (l a)) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => J p (l t) / J p (n t)) d a := by
  obtain ⟨h₁,hln,_⟩ := hv.self_of_nhds
  have h₂ := h₁.trans hln
  let x := fun t => X p (l t) (n t)
  let y := fun t => Y (l t) (n t)
  let dx := p.q * ((dn/n a - dl/l a)/2)
  have hx : HasDerivAt x dx a := (((hn.log h₂.ne').sub (hl.log h₁.ne')).div_const 2).const_mul p.q
  have hy := (((hn.log h₂.ne').add (hl.log h₁.ne')).div_const 2).exp
  have hx' : 0 < dx := mul_pos hp.q (div_pos (sub_pos.mpr
    ((div_neg_of_neg_of_pos hl' h₁).trans (div_pos hn' h₂))) (by norm_num))
  have hx₀ : 0 < x a := X_pos hp.q h₁ hln
  have hm : 0 < m p := div_pos hp.k hp.q
  have hm' : m p < 2 := (div_lt_iff₀ hp.q).mpr (by unfold Params.k; linarith)
  have hc : m p ≤ 1 ∨ p.A ≤ 2 := hcase.imp_left
    (fun h => (div_le_one hp.q).mpr (by unfold Params.k; linarith))
  have heq : ∀ᶠ t in 𝓝 a, R (m p) (x t)*(y t)^2 = c (m p) p.A (y t)+b (m p) p.A (x t) := by
    filter_upwards [hv] with t ht
    exact quadratic hp.q hp.k ht.1 ht.2.1 ht.2.2
  obtain ⟨g,hg,hd⟩ := scaled_increases (Y := y) hm hm' hp.A hc hx₀ (exp_pos _) hx hy hx' heq
  let u := fun t => y t / R (m p) (x t) - 1
  let w := fun t => 1 - exp (-(2*m p*x t))
  have hw : 0 < w a := sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity)))
  have hv' : (fun t => J p (l t)/J p (n t)) =ᶠ[𝓝 a] (fun t => 1+u t*w t/(1+l t)) :=
    hv.mono (fun t ht => formula hp.q hp.k ht.1 ht.2.1)
  have hJ : 0 < J p (n a) := div_pos (S_pos _ h₂) (by linarith)
  have hu : 0 ≤ u a := by
    have hratio : 1 ≤ 1 + u a * w a/(1+l a) :=
      ((one_le_div₀ hJ).mpr hj).trans_eq hv'.self_of_nhds
    by_contra! h
    have hn := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hw) (show 0<1+l a by linarith)
    linarith
  have du : HasDerivAt u g a := hd.sub_const 1
  let dw := exp (-(2*m p*x a))*(2*m p*dx)
  have dwp : 0 < dw := by unfold dw; positivity
  have hw' : HasDerivAt w dw a := by
    convert! ((hx.const_mul (2*m p)).neg.exp).const_sub 1 using 1
    unfold dw; simp
  have hD := (((du.mul hw').div (hl.const_add 1) (show 1+l a ≠ 0 by positivity)).const_add 1)
  refine ⟨_,?_,hD.congr_of_eventuallyEq hv'⟩
  change 0 < ((g*w a + u a*dw)*(1+l a) - u a*w a*dl)/(1+l a)^2
  exact div_pos (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hu hw.le) hl'.le).trans_lt
    (mul_pos (add_pos_of_pos_of_nonneg (mul_pos hg hw) (mul_nonneg hu dwp.le)) (by linarith)))) (by positivity)

theorem j_order (hp : SinkRange p) (hq : 1/3 < p.q) (hcase : 1/2 ≤ p.q ∨ p.A ≤ 2)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    (hj : J p n ≤ J p l) :
    J p l * (Jd p n / heightD p n) < J p n * (Jd p l / heightD p l) := by
  have hn := hp.A.trans hAn
  let t := height p n
  have ht := height_pos p hp.regular hn hAn.ne'
  have hl' := left_inv p hp.regular hl hlA.le
  rw [he] at hl'
  have hn' := right_inv p hp.regular hAn.le
  have hd := left_deriv p hp.regular hl hlA
  rw [he] at hd
  have hd' := right_deriv p hp.regular hAn
  have h₂ : t < height p (l/2) := by
    change height p n < _
    rw [← he]
    exact height_anti p hp.regular ⟨by linarith, by linarith⟩ ⟨hl,hlA.le⟩ (by linarith)
  have h₃ : t < height p (n+1) :=
    height_mono p hp.regular hAn.le (by change p.A ≤ _; linarith) (by linarith)
  have hev : ∀ᶠ s in 𝓝 t, 0 < left p s ∧ left p s < right p s ∧
      height p (left p s) = height p (right p s) := by
    filter_upwards [eventually_gt_nhds ht,eventually_lt_nhds h₂,eventually_lt_nhds h₃] with x hx hx₂ hx₃
    obtain ⟨h₄,h₅,h₆,_⟩ := left_spec p hp.regular (show 0<l/2 by linarith) (by linarith) ⟨hx,hx₂.le⟩
    obtain ⟨h₇,_,h₈,_⟩ := right_spec p hp.regular (show p.A < n+1 by linarith) ⟨hx,hx₃.le⟩
    exact ⟨(by linarith), h₅.trans h₇, h₆.trans h₈.symm⟩
  obtain ⟨d,hpos,hg⟩ := j_gain hp hq hcase hd hd'
    (by rw [← one_div]; exact one_div_neg.mpr (heightD_left p hl hlA)) (inv_pos.mpr (heightD_right p hn hAn))
    hev (by rwa [hl',hn'])
  have hv : 0 < J p n := div_pos (S_pos _ hn) (by linarith)
  have hi := (J_deriv p hl).comp_of_eq _ hd hl'.symm
  have ho := (J_deriv p hn).comp_of_eq _ hd' hn'.symm
  have hh := hg.unique (hi.div ho (by simpa only [Function.comp_apply,hn'] using hv.ne'))
  simp only [Function.comp_apply,hl',hn',← div_eq_mul_inv] at hh
  have hz := (div_pos_iff_of_pos_right (sq_pos_of_pos hv)).mp (hpos.trans_eq hh)
  linarith only [hz]

end
end FourCycles.SinhPair
