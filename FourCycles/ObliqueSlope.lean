module

public import FourCycles.ObliqueResidues
public import FourCycles.ProjectionCap

@[expose] public section

/-!
# Unmarked force slopes in the oblique charts (Lemma 12.5)

The exterior estimate uses the projection cap only above the larger
damping root. In the reflected direction the unmarked side lies
between the two roots.
-/

noncomputable section
open Set

namespace FourCycles.Oblique.Upper
variable {cut : ℝ} (u : Upper cut) (hb : 0 < u.b)

theorem gamma_eq : (u.params hb).γ = 1/4 - 1/(4*u.P^2) := by
  rw [DoubleParams.γ,q_eq,show 1+2*(-u.a) = -u.P by unfold P; ring,neg_sq]
  have hP := u.P_pos.ne'
  field_simp
  unfold P
  ring

theorem b_unit {y : ℝ} (h : y ≠ 1) :
    (u.params hb).b 1 y = 1/(y-1)*(1/(y-1)-u.a) := by
  unfold DoubleParams.b DoubleParams.k
  rw [q_eq]
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem b_large {y : ℝ} (hy : y ≠ (u.params hb).K)
    (hc : u.a*y < (1+u.a)*(u.params hb).K) :
    0 < (u.params hb).b (u.params hb).K y := by
  unfold DoubleParams.b DoubleParams.k
  rw [q_eq]
  exact div_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))

private theorem sum_bound (h : u.a/2 ≤ u.b) :
    u.a^2*(1+u.x-u.y) < 4*u.b*u.H := by
  let r := u.P/5
  have ha := u.a_gt
  have ha' : 0 < u.a := by linarith
  have ht : 2/5 < u.p.t := by
    linarith only [u.p.t_mul u.q_den.ne',mul_lt_mul_of_pos_left u.wide.2.1.2.1 u.t_pos]
  have h₁ : 0 < u.a-2*r := by unfold r P; linarith
  have h₂ : 0 < 2*u.H-u.a := by
    have he := congrArg (fun x => u.a*x) (u.p.t_mul u.q_den.ne')
    unfold H
    linarith only [he,mul_pos u.t_pos u.q_pos,
      mul_pos (mul_pos ha' u.t_pos) (show 0 < 1-2*u.p.q by linarith [u.wide.2.1.2.1])]
  have h₃ : 0 < u.a-r := by linarith
  have hj : (u.a-r)*(1+u.x-u.y) < u.b+u.H-r := by
    have hh := congrArg (fun x => x*u.y) u.identities.2.1
    unfold r
    linarith only [u.b_eq,u.identities.1,hh,
      mul_lt_mul_of_pos_right u.S_lt (add_pos u.x_pos u.y_pos),
      mul_lt_mul_of_pos_right ht (mul_pos u.P_pos u.y_pos)]
  have h₄ : 0 < 4*u.H*(u.a-r)-u.a^2 := by
    linarith only [mul_pos h₂ h₃,mul_pos ha' h₁]
  apply lt_of_mul_lt_mul_left _ h₃.le
  linarith only [mul_lt_mul_of_pos_left hj (sq_pos_of_pos ha'),
    mul_pos (mul_pos ha' h₁) h₂,mul_nonneg h₄.le (sub_nonneg.mpr h)]

private theorem large_residues (hw : 0 < u.w) (h : u.a/2 ≤ u.b) :
    u.a^2*((u.params hb).U+(u.params hb).V) < 4*(u.params hb).L := by
  have hL := (u.residues hb (ε := 1) (by simpa)).1
  rw [one_mul] at hL
  have hH := u.H_pos
  rw [u.U_eq hb,u.V_eq hb]
  generalize (u.params hb).L = L at hL ⊢
  field_simp
  linarith only [u.sum_bound h]

theorem exterior_slope (hw : 0 < u.w) {y : ℝ} (hy : 0 < y)
    (he : y < 1 ∨ (u.params hb).K < y)
    (hc : u.a*y < (1+u.a)*(u.params hb).K) :
    (u.params hb).slope y < (u.params hb).γ := by
  let p := u.params hb
  have hK : 1 < p.K := (u.regular hb).1
  have hrs := u.residues hb (ε := 1) (by simpa)
  simp only [one_mul] at hrs
  obtain ⟨hL,hU,hV,hP⟩ := hrs
  change y < 1 ∨ p.K < y at he
  have hA : 0 < p.A y := by
    rcases he with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hK))
    · exact mul_pos (sub_pos.mpr (hK.trans h)) (sub_pos.mpr h)
  have hB : 0 < p.B y := by
    let z := 1/(y-1)
    have hyK : y ≠ p.K := he.elim (fun h => (h.trans hK).ne) (fun h => h.ne')
    have hₖ := mul_pos hV (u.b_large hb hyK hc)
    have hy₁ : y ≠ 1 := he.elim (fun h => h.ne) (fun h => (hK.trans h).ne')
    change 0 < (u.params hb).L+(u.params hb).U*(u.params hb).b 1 y +
      (u.params hb).V*(u.params hb).b (u.params hb).K y
    rw [u.b_unit hb hy₁]
    change 0 < (u.params hb).L+(u.params hb).U*(z*(z-u.a)) + _
    rcases he with h | h
    · have hz : z < 0 := one_div_neg.mpr (sub_neg.mpr h)
      have hd := mul_pos hU (mul_pos_of_neg_of_neg hz (show z-u.a < 0 by linarith [u.a_gt]))
      linarith only [hL,hₖ,hd]
    by_cases hb' : u.a/2 ≤ u.b
    · linarith only [u.large_residues hb hw hb',hₖ,mul_nonneg (sq_nonneg u.a) hV.le,
        mul_nonneg hU.le (sq_nonneg (2*z-u.a))]
    have hh : 1/u.b < y-1 := by
      change (u.params hb).K < y at h
      rw [u.K_eq hb] at h
      linarith
    have hz : z < u.b := by
      have hn := one_div_lt_one_div_of_lt (one_div_pos.mpr hb) hh
      simpa only [one_div_one_div] using hn
    have he' : 0 < (u.b-z)*(u.a-u.b-z) := by
      apply mul_pos (sub_pos.mpr hz)
      linarith
    have hu : 0 < u.a-u.b := by linarith
    linarith only [hP,hₖ,mul_pos hU he',mul_pos (mul_pos hb hu) hV]
  exact sub_lt_self _ (mul_pos (div_pos (sq_pos_of_pos hy) hA) hB)

variable (u : Upper) (hb : 0 < u.b)

private theorem L_lower :
    4*u.P^2*(-(u.params hb).L)*(u.a+2)^2 < (3*u.a+1)*(3-u.a) := by
  have hB := u.B_pos
  have ha := u.a_gt
  have hP := u.P_pos
  have he : 4*u.P^2*(-(u.params hb).L)*u.B^2 = u.B^2-((1-u.p.q)*u.P)^2 := by
    rw [u.L_eq hb]
    field_simp
    unfold w Oblique.w B Oblique.B P
    ring
  have hh : u.B < (1-u.p.q)*(u.a+2) := by
    unfold B Oblique.B
    linarith only [mul_pos (show 0 < u.a+1 by linarith) (show 0 < 1-3*u.p.q by linarith [u.ha.2.1.2.1])]
  have hh' := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hh hB.le (n := 2) (by decide))
    (sq_pos_of_pos hP)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg u.B)
  have hf := congrArg (fun x => x*(u.a+2)^2) he
  unfold P at hh' hf ⊢
  linarith only [hh',hf]

private theorem cubic_estimate {a v : ℝ} (ha : 1 < a) (ha' : a < 3)
    (hv : 1/2 < v) (hv' : v < a-(2*a-1)/8) :
    4*(3*a+1)*(3-a)*(v+1)^3 < 27*v*(a+2)^2 := by
  let u := a-(2*a-1)/8
  change v < u at hv'
  have hu : 0 < u := by linarith
  have hv₀ : 0 < v := by linarith
  have he : 128*(27*u*(a+2)^2-4*(3*a+1)*(3-a)*(u+1)^3) =
      216+2322*(a-1)+7641*(a-1)^2+9774*(a-1)^3+4428*(a-1)^4+648*(a-1)^5 := by
    unfold u
    ring
  have hm : 4*(3*a+1)*(3-a)*(u+1)^3 < 27*u*(a+2)^2 := by
    have hp : 0 < a-1 := sub_pos.mpr ha
    have h₀ : 0 < 128*(27*u*(a+2)^2-4*(3*a+1)*(3-a)*(u+1)^3) := by rw [he]; positivity
    linarith only [h₀]
  have hh : 0 < u*v*(u+v+3)-1 := by
    have h₁ : (1:ℝ)/4 < u*v := by
      linarith only [mul_lt_mul_of_pos_right (hv.trans hv') hv₀,hv]
    have h₂ : 4 < u+v+3 := by linarith
    linarith only [mul_lt_mul_of_pos_left h₂ (mul_pos hu hv₀), h₁]
  have hd : u*(v+1)^3 < v*(u+1)^3 := by
    linarith only [mul_pos (sub_pos.mpr hv') hh]
  have h₃ : 0 < (3*a+1)*(3-a) := mul_pos (by linarith) (by linarith)
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [mul_lt_mul_of_pos_left hd h₃,mul_lt_mul_of_pos_right hm hv₀]

private theorem reflected_estimate (hw : u.w < 0) (ha : u.a < 3) (hr : u.P/8 < u.b)
    (hba : u.b < u.a) {z : ℝ} (hz : u.b < z) :
    u.b*(-(u.params hb).U)*(1+z)^2*(u.a-u.b-z) < 1/(4*u.P^2) := by
  have hrs := u.residues hb (ε := -1) (by simpa)
  simp only [neg_one_mul] at hrs
  obtain ⟨hL,hU,hV,hp⟩ := hrs
  have hP := u.P_pos
  have hU' := mul_pos hb hU
  have hA := u.a_gt
  by_cases hz' : u.a-u.b-z ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hU'.le (sq_nonneg _)) hz').trans_lt (by positivity)
  let v := u.a-u.b
  have hv : 1/2 < v := by unfold v; linarith
  have hv' : v < u.a-(2*u.a-1)/8 := by unfold P at hr; unfold v; linarith
  have hv₀ : 0 < v := sub_pos.mpr hba
  have hlb : u.b*(-(u.params hb).U)*v < -(u.params hb).L := by
    change u.b*v*(_+_) < _ at hp
    linarith only [hp,mul_pos (mul_pos hb hv₀) hV]
  have hmax : 27*(1+z)^2*(v-z) ≤ 4*(v+1)^3 := by
    have hh := mul_nonneg (sq_nonneg (2*(v+1)-3*(1+z))) (show 0 ≤ v+1+3*(1+z) by linarith)
    linarith only [hh]
  change u.b*(-(u.params hb).U)*(1+z)^2*(v-z) < _
  apply (lt_div_iff₀ (show 0 < 4*u.P^2 by positivity)).mpr
  have hC := cubic_estimate hA ha hv hv'
  have hR := u.L_lower hb
  have hunit : 0 < v*(u.a+2)^2 := by positivity
  have hcube : 0 < (v+1)^3 := by positivity
  apply lt_of_mul_lt_mul_left _ hunit.le
  linarith only [hC,mul_lt_mul_of_pos_right hR hcube,
    mul_lt_mul_of_pos_right hlb (show 0 < u.P^2*(u.a+2)^2*(v+1)^3 by positivity),
    mul_le_mul_of_nonneg_right hmax (mul_pos hunit (mul_pos (sq_pos_of_pos hP) hU')).le]

theorem reflected_slope (hw : u.w < 0) (ha : u.a < 3) (hr : u.P/8 < u.b)
    (hba : u.b < u.a) {y : ℝ} (hy : 1 < y) (hy' : y < (u.params hb).K) :
    (u.params hb).slope y < 1/4 := by
  let p := u.params hb
  let z := 1/(y-1)
  have hK := (u.regular hb).1
  have h₁ : 0 < y-1 := sub_pos.mpr hy
  have h₂ : 0 < p.K-y := sub_pos.mpr hy'
  have hz : u.b < z := by
    have hh : y-1 < 1/u.b := by rw [u.K_eq hb] at hy'; linarith
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt h₁ hh
  have hcap : u.a*y < (1+u.a)*p.K := by
    change u.a*y < (1+u.a)*(u.params hb).K
    linarith only [mul_lt_mul_of_pos_left hy' (zero_lt_one.trans u.a_gt),hK]
  have hrs := u.residues hb (ε := -1) (by simpa)
  simp only [neg_one_mul] at hrs
  obtain ⟨hL,hU,hV,hP⟩ := hrs
  have hB : p.B y < (-p.U)*(z-u.b)*(u.a-u.b-z) := by
    have h := mul_pos hV (u.b_large hb hy'.ne hcap)
    have hh := mul_pos (mul_pos hb (sub_pos.mpr hba)) hV
    unfold DoubleParams.B p
    rw [u.b_unit hb hy.ne']
    change (u.params hb).L+(u.params hb).U*(z*(z-u.a))+_ < _
    linarith only [hP,h,hh]
  have hA : 0 < -(y^2 / p.A y) := neg_pos.mpr (div_neg_of_pos_of_neg
    (sq_pos_of_pos (zero_lt_one.trans hy)) (mul_neg_of_pos_of_neg h₁ (sub_neg.mpr hy')))
  have he : -(y^2 / p.A y)*(z-u.b) = u.b*(1+z)^2 := by
    have hh : p.K*u.b = 1+u.b := by unfold p; rw [u.K_eq hb]; field_simp; ring
    have hn : y-p.K ≠ 0 := (sub_neg.mpr hy').ne
    unfold DoubleParams.A z
    field_simp
    linear_combination y^2*hh
  have hsl : p.slope y < p.γ + u.b*(-p.U)*(1+z)^2*(u.a-u.b-z) := by
    unfold DoubleParams.slope
    have he' := congrArg (fun x => x*(-p.U)*(u.a-u.b-z)) he
    linarith only [mul_lt_mul_of_pos_left hB hA,he']
  unfold p at hsl
  rw [u.gamma_eq hb] at hsl
  linarith only [hsl,u.reflected_estimate hb hw ha hr hba hz]

end FourCycles.Oblique.Upper
