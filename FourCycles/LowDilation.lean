module

public import FourCycles.LowWork

@[expose] public section

/-!
# Dilation for a small reference radius, Lemma 7.8

For q ≤ 1/3 the cubed power weight controls the possible drop of
the smooth factor beyond the reference radius. This gives the
dilation even when F(A) is positive at the section.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params} {b : Positive.Profile}

theorem weight_cube {x : ℝ} (hx : 0 < x) (hq : p.q ≤ 1/3) :
    (1 ≤ x → x^2 ≤ (S p x)^3) ∧ (x ≤ 1 → (S p x)^3 ≤ x^2) := by
  have he : (S p x)^3 = x^(p.k*(3:ℝ)) := by
    rw [S, Real.rpow_mul hx.le]
    norm_num
  have hk : (2:ℝ) ≤ p.k*3 := by unfold Params.k; linarith
  rw [he, ← Real.rpow_two]
  exact ⟨fun h => Real.rpow_le_rpow_of_exponent_le h hk,
    fun h => Real.rpow_le_rpow_of_exponent_ge hx h hk⟩

def smooth (p : Params) (B y : ℝ) := J p y*(y+B)

theorem smooth_low {y B : ℝ} (hy : 2 ≤ y) (hb : 0 < B) (hq : p.q ≤ 1/3) :
    2*B^2 ≤ (smooth p B y)^3 := by
  have hy' : 0 < y := by linarith
  have hs := (weight_cube hy' hq).1 (by linarith)
  have hP : 27/4*y*B^2 ≤ (y+B)^3 := by
    linarith only [mul_nonneg (sq_nonneg (y-B/2)) (show 0 ≤ y+4*B by positivity)]
  have h₁ : (1+y)^3 ≤ (3*y/2)^3 := by gcongr; linarith
  unfold smooth J
  rw [div_mul_eq_mul_div,div_pow,le_div_iff₀ (by positivity),mul_pow]
  calc
    _ ≤ 2*B^2*(3*y/2)^3 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = y^2*(27/4*y*B^2) := by ring
    _ ≤ _ := mul_le_mul hs hP (by positivity) (pow_nonneg (S_pos p hy').le 3)

theorem smooth_split {x y B : ℝ} (hx : 0 < x) (hy : 2 ≤ y) (hb : 25 ≤ B)
    (hq : 0 < p.q) (hq' : p.q ≤ 1/3) :
    smooth p B x ≤ smooth p B y ∨ 6*S p x/x ≤ smooth p B y := by
  have hB : 0 < B := by linarith
  have hs := S_pos p hx
  have hP := smooth_low hy hB hq'
  have hq₁ : 0 < smooth p B y := mul_pos (J_pos p (by linarith)) (by linarith)
  by_contra! hneg
  obtain ⟨h₁,h₂⟩ := hneg
  rcases le_or_gt x 1 with h | h
  · have hu : smooth p B x ≤ B*S p x := by
      unfold smooth J
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+x)]
      linarith only [mul_nonneg (mul_pos hs hx).le (show 0 ≤ B-1 by linarith)]
    have hh : (smooth p B y)^3 ≤ (B*S p x)*(6*S p x/x)^2 := by
      rw [show (smooth p B y)^3 = smooth p B y*(smooth p B y)^2 by ring]
      gcongr
      exact h₁.le.trans hu
    have h₃ := (weight_cube hx hq').2 h
    have ho : (B*S p x)*(6*S p x/x)^2 ≤ 36*B := by
      field_simp
      linarith only [h₃]
    nlinarith only [ho,hh,hP,hb]
  have hS : S p x ≤ x := by
    have h' : p.k ≤ 1 := by unfold Params.k; linarith
    simpa only [S,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h.le h'
  have h₂' : smooth p B y ≤ 6 := h₂.le.trans ((div_le_iff₀ hx).mpr (by linarith))
  have h₃ := pow_le_pow_left₀ hq₁.le h₂' 3
  nlinarith only [h₃,hP,hb]

theorem smooth_below {x y B : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ index p)
    (hb : 0 < B) (hq : 0 < p.q) : smooth p B x < smooth p B y := by
  have hm : J p x < J p y := by
    apply rises hxy (fun t ht => (J_deriv p (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := hx.trans ht.1
    have h₁ : p.q*t < p.k := by
      have := (lt_div_iff₀ hq).mp (ht.2.trans_le hy)
      linarith
    rw [(J_deriv p ht').deriv]
    exact div_pos (mul_pos (S_pos p ht') (sub_pos.mpr h₁)) (by positivity)
  exact (mul_lt_mul_of_pos_right hm (add_pos hx hb)).trans
    (mul_lt_mul_of_pos_left (by linarith) (J_pos p (hx.trans hxy)))

theorem force_wing (h : Positive.Represents p b) {y : ℝ} (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = -p.γ*F p y+b.u*wing p b.ρ b.S y := by
  rw [represented_force h hy hne, Positive.Profile.Q,h.A]
  rfl

theorem wing_eq (h : Positive.Represents p b) (y : ℝ) :
    wing p b.ρ b.S y = smooth p b.S y * b.Q y := by
  unfold Positive.Profile.Q wing smooth
  rw [h.A]

theorem gamma_bound (h : Positive.Represents p b) (hp : p.saddleRange)
    (hc : 1+4*p.k*p.C < 0) : p.γ ≤ 6*b.u*p.q := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have he := (scale_bounds hp hk hc).2
  rw [← h.u_eq,scale,div_lt_iff₀ (by positivity : 0 < 4*p.k)] at he
  have hs : 4*p.k*(1+p.q) ≤ 6 := by unfold Params.k; nlinarith only [sq_nonneg p.q]
  unfold Params.γ
  linarith only [mul_lt_mul_of_pos_left he (show 0 < p.q*(1+p.q) by positivity),
    mul_le_mul_of_nonneg_left hs (mul_pos b.u_pos hq).le]

private theorem cap (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k) {x : ℝ} (hx : 0 < x) :
    p.q*F p x < (1-x/index p)*(S p x/x) := by
  have hA := hp.1
  have hm : 0 < index p := div_pos hk hq
  have hs := S_pos p hx
  apply sub_pos.mp
  rw [show (1-x/index p)*(S p x/x)-p.q*F p x =
    p.A*(S p x/x)*(1+p.q/((1+p.q)*x)) by unfold F K index; field_simp; ring]
  positivity

private theorem wing_after (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (hq' : p.q ≤ 1/3) (hb : 25 ≤ b.S) (hγ : p.γ ≤ 6*b.u*p.q)
    {x y : ℝ} (hx : b.ρ < x) (hxy : x < y) (hw : 0 < W p x) :
    p.γ*F p x < b.u*wing p b.ρ b.S y := by
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 0 < index p := div_pos hk hq
  have hm' : 2 ≤ index p := by rw [index,le_div_iff₀ hq,Params.k]; linarith
  have hγ' : 0 < p.γ := by rw [← Positive.gamma_eq]; exact (Positive.gamma_bounds hq).1
  have hAx : b.A < x := (sub_pos.mp hd).trans hx
  have hx' := b.A_pos.trans hAx
  have hy' := hx'.trans hxy
  have hQ : 0 < b.Q x := div_pos (sub_pos.mpr hx) (sub_pos.mpr hAx)
  have hQ' : b.Q x < b.Q y := by
    rw [b.Q_right hAx,b.Q_right (hAx.trans hxy)]
    linarith only [div_lt_div_of_pos_left hd (sub_pos.mpr hAx) (sub_lt_sub_right hxy b.A)]
  have hyS : 0 < smooth p b.S y := mul_pos (J_pos p hy') (add_pos hy' b.S_pos)
  rw [wing_eq h]
  have hwin (hv : smooth p b.S x ≤ smooth p b.S y) :
      p.γ*F p x < b.u*(smooth p b.S y*b.Q y) := by
    have hA' : p.A < x := h.A ▸ hAx
    rw [force_wing h hx' hA'.ne',wing_eq h] at hw
    have hineq := (mul_le_mul_of_nonneg_right hv hQ.le).trans_lt (mul_lt_mul_of_pos_left hQ' hyS)
    linarith only [hw,mul_lt_mul_of_pos_left hineq b.u_pos]
  rcases le_or_gt y (index p) with hy | hy
  · exact hwin (smooth_below hx' hxy hy b.S_pos hq).le
  rcases smooth_split hx' (hm'.trans hy.le) hb hq hq' with hs | hs
  · exact hwin hs
  have hpos := mul_pos b.u_pos (mul_pos hyS (hQ.trans hQ'))
  rcases le_or_gt (F p x) 0 with hF | hF
  · exact (mul_nonpos_of_nonneg_of_nonpos hγ'.le hF).trans_lt hpos
  have hcap := cap hp hq hk hx'
  have hc : 0 < 1-x/index p :=
    pos_of_mul_pos_left ((mul_pos hq hF).trans hcap) (div_pos (S_pos p hx') hx').le
  have hc' : 1-x/index p ≤ b.Q y := by
    have h₁ : x/y ≤ x/index p := div_le_div_of_nonneg_left hx'.le hm hy.le
    have h₂ : 1-x/y ≤ b.Q y := by
      unfold Positive.Profile.Q
      rw [show 1-x/y = (y-x)/y by field_simp]
      exact div_le_div₀ (sub_pos.mpr (hx.trans hxy)).le (by linarith)
        (sub_pos.mpr (hAx.trans hxy)) (by linarith [b.A_pos])
    linarith only [h₁,h₂]
  have h₁ := mul_le_mul_of_nonneg_right hγ hF.le
  have h₂ := mul_lt_mul_of_pos_left hcap (show 0 < 6*b.u by exact mul_pos (by norm_num) b.u_pos)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul hs hc' hc.le hyS.le) b.u_pos.le
  simp only [div_eq_mul_inv] at h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem wing_left (h : Positive.Represents p b) (hd : 0 < b.d) (hA : p.A ≤ index p)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < p.A) :
    wing p b.ρ b.S x < wing p b.ρ b.S y := by
  have hy' : y < b.A := h.A.symm ▸ hy
  have hv := smooth_below hx hxy (hy.le.trans hA) b.S_pos (h.q ▸ b.q_pos)
  have hp : 0 < smooth p b.S y := mul_pos (J_pos p (hx.trans hxy)) (add_pos (hx.trans hxy) b.S_pos)
  rw [wing_eq h,wing_eq h]
  exact (mul_lt_mul_of_pos_right hv (zero_lt_one.trans (b.Q_left_gt (hxy.trans hy') hd))).trans
    (mul_lt_mul_of_pos_left (b.Q_left_inc hxy hy' hd) hp)

theorem shift_duration (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (hq' : p.q ≤ 1/3) (hA : p.A ≤ index p)
    (hb : 25 ≤ b.S) (hγ : p.γ ≤ 6*b.u*p.q) (z : Flights p) :
    z.e.duration < z.i.duration := by
  have hi := work_low hp h hd hq' hA
  obtain ⟨c,hc,⟨u⟩,he,ha⟩ := work_cut h hp hd hi z
  have hq := h.q ▸ b.q_pos
  have hci : c ∈ Ioc 0 z.i.h := ⟨hc.1,hc.2.le.trans (min_le_left _ _)⟩
  have hce : c ∈ Ioc 0 z.e.h := ⟨hc.1,hc.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hl,hlA,hlh⟩ := z.left c hci
  obtain ⟨hAn,hnh⟩ := z.right c hce
  have hn := hp.1.trans hAn
  have hWc : W p (z.l c) < W p (z.n c) := by
    apply hi _ _ hl hlA hAn (hlh.trans hnh.symm)
    obtain ⟨hL,hR⟩ := net_at hp z ⟨hc.1,hc.2.le⟩
    change work p b (right p c)-work p b (left p c) = 0 at he
    rw [hL,hR] at he
    linarith only [he]
  have hpos := (z.restoring_left (shift_residue h hd).le _ hci).trans hWc
  have hr : b.ρ < z.n c :=
    ((Positive.Flights.of_saddle z).wings h).beyond_root ⟨hc.1,hc.2.le⟩ hd hWc.le
  apply u.duration z.common.symm hc.1 (fun x hx => (ha x hx).le)
  intro k hk x hx hy
  let y := stretch c k x
  have hxy : x < y := by unfold y stretch; nlinarith [hx.1]
  have hxe : x ∈ Ioc 0 z.e.h := ⟨hc.1.trans hx.1,hx.2.le⟩
  have hxi : x ∈ Ioc 0 z.i.h := ⟨hc.1.trans hx.1,(hxy.trans hy).le⟩
  have hyi : y ∈ Ioc 0 z.i.h := ⟨hxi.1.trans hxy,hy.le⟩
  obtain ⟨hy₀,hy₁,hy₂⟩ := z.left y hyi
  obtain ⟨hx₀,hx₁,hx₂⟩ := z.left x hxi
  obtain ⟨hx₃,hx₄⟩ := z.right x hxe
  have hnx := hp.1.trans hx₃
  let a := (Positive.Flights.of_saddle z).wings h
  have hly : z.l y < z.l x := a.l_dec hxi.1 hxy hyi.2
  have hnc : z.n c < z.n x := a.r_inc hc.1 hx.1 hxe.2
  have h₁ := wing_after h hp hd hq' hb hγ hr hnc hpos
  have h₂ := mul_lt_mul_of_pos_left (wing_left h hd hA hy₀ hly hx₁) b.u_pos
  rw [height_eq p (by linarith)] at hnh hx₂ hx₄ hy₂
  have hE : p.γ*(x-c) < W p (z.n x) := by
    rw [force_wing h hnx hx₃.ne']
    have he' : x-c = F p (z.n c)-F p (z.n x) := by linarith only [hnh,hx₄]
    rw [he']
    linarith only [h₁]
  have hI : W p (z.l y) - W p (z.l x) < p.γ*(y-x) := by
    rw [force_wing h hy₀ hy₁.ne,force_wing h hx₀ hx₁.ne]
    have he' : y-x = F p (z.l x)-F p (z.l y) := by linarith only [hx₂,hy₂]
    rw [he']
    linarith only [h₂]
  have h₃ := ha x ⟨hx.1,lt_min (hxy.trans hy) hx.2⟩
  have he' : y-x = (k-1)*(x-c) := by unfold y stretch; ring
  rw [he'] at hI
  change W p (z.l y)/k < W p (z.n x)
  rw [div_lt_iff₀ (by linarith)]
  linarith only [hI,h₃,mul_lt_mul_of_pos_left hE (sub_pos.mpr hk)]

theorem low_shift_unique (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (hq' : p.q ≤ 1/3) (hA : p.A ≤ index p)
    (hh : p.k/(1+p.q) ≤ p.A ∨ p.γ ≤ 6*b.u*p.q)
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton := by
  rcases hh with hA' | hγ
  · exact low_work_unique h hp hd hq' hA hA' hr
  rcases le_or_gt b.S (b.cutoff^2) with hS | hS
  · exact (Positive.Side.of_regular hr).unique_of_smooth h (b.smooth_inc hS)
  have hk : 5 ≤ b.cutoff := by
    have hq := h.q ▸ b.q_pos
    have hh : 2 ≤ index p := by rw [index,le_div_iff₀ hq,Params.k]; linarith
    unfold Positive.Profile.cutoff Positive.Profile.k
    rw [h.q]
    change 5 ≤ 2*index p+1
    linarith
  exact hr.of_duration (.inr (shift_duration h hp hd hq' hA (by nlinarith only [hk,hS]) hγ))

end
end FourCycles.One
