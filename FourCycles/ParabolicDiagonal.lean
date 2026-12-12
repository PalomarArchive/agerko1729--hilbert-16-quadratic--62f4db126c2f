module

public import FourCycles.ParabolicEndpoint

@[expose] public section

/-!
# Variation of the Green diagonal

All primitives are explicit Wronskians. The comparison of
the two endpoint variations therefore uses only derivatives
on a finite closed interval.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {u w : Data} {s : ℝ} {a : Phase}

theorem at_start {f : Fun} (h : ContDiffAt ℝ ω f (0,u)) :
    ContDiffAt ℝ ω (fun u => f (0,u)) u :=
  h.comp u (contDiffAt_const.prodMk contDiffAt_id)

theorem at_end {f : Fun} (h : ContDiffAt ℝ ω f (u.1,u)) :
    ContDiffAt ℝ ω (fun u => f (u.1,u)) u :=
  h.comp_of_eq u (contDiffAt_fst.prodMk contDiffAt_id) (mapsTo_univ _ _) rfl

theorem end_var {f : Fun} (h : ContDiffAt ℝ ω f (u.1,u)) (hw : w.1=0) :
    HasDerivAt (fun r => f ((move u w r).1,move u w r)) (δ w f (u.1,u)) 0 := by
  simpa only [move_fst _ _ _ hw] using diff h w

theorem speed_eq {a b : Fun} (h : Good u)
    (A : ∀ p, Valid p → ContDiffAt ℝ ω a p) (B : ∀ p, Valid p → ContDiffAt ℝ ω b p)
    (C : ∀ p, Valid p → HasDerivAt (eval a p.2) (b p) p.1)
    (D : ∀ p, Valid p → HasDerivAt (eval b p.2) (-b p-point p*a p) p.1) (w : Data) :
    Law u (eval (δ w a) u) (eval (δ w b) u) (fun s => δ w point (s,u)*a (s,u)) := by
  refine ⟨fun s hs => mixed w (A _ (h.yes hs)) ((h.yes hs).near.mono fun p h => C _ h),?_⟩
  intro s hs
  have hv := h.yes hs
  let c := fun p => -b p-point p*a p
  have hc : ContDiffAt ℝ ω c (s,u) := (B _ hv).neg.sub (hv.pos_s.mul (A _ hv))
  have hd := mixed (g := c) w (B _ hv) (hv.near.mono fun p h => D _ h)
  have he := (diff hc w).unique ((diff (B _ hv) w).neg.sub ((diff hv.pos_s w).mul (diff (A _ hv) w)))
  simp only [move_start] at he
  rw [he] at hd
  convert! hd using 1
  unfold eval
  ring

theorem Good.leftVar (h : Good u) (w : Data) : Law u (eval (δ w l) u) (eval (δ w ld) u)
    (fun s => δ w point (s,u)*l (s,u)) :=
  speed_eq h (fun _ h => h.l_s) (fun _ h => h.ld_s) (fun _ h => h.lx) (fun _ h => h.lv) w
theorem Good.rightVar (h : Good u) (w : Data) : Law u (eval (δ w m) u) (eval (δ w md) u)
    (fun s => δ w point (s,u)*m (s,u)) :=
  speed_eq h (fun _ h => h.m_s) (fun _ h => h.md_s) (fun _ h => h.mx) (fun _ h => h.mv) w

def B₀ (u w : Data) := bracket (eval (δ w l) u) (eval (δ w ld) u) (eval l u) (eval ld u)
def B₁ (u w : Data) := bracket (eval (δ w m) u) (eval (δ w md) u) (eval m u) (eval md u)
def J₀ (u w : Data) (s : ℝ) :=
  d u * bracket (eval (δ w l) u) (eval (δ w ld) u) (eval m u) (eval md u) s
def J (u w : Data) := J₀ u w u.1
def I₀ (u w : Data) := -B₀ u w 0
def I₁ (u w : Data) := B₁ u w u.1

namespace Good
variable (h : Good u)
include h

theorem c₀_s : ContDiffAt ℝ ω c₀ u := (at_start h.first.ld_s).neg.sub contDiffAt_const
theorem d₀_s : ContDiffAt ℝ ω d₀ u := (at_end h.last.md_s).add contDiffAt_const
theorem H_smooth : ContDiffAt ℝ ω H u :=
  (at_end (h.last.H_s h.2.2.ne')).sub (at_start (h.first.H_s h.2.2.ne'))
theorem K_smooth : ContDiffAt ℝ ω K u :=
  (at_end (h.last.K_s h.2.2)).sub (at_start (h.first.K_s h.2.2))

theorem c₀_diff (w : Data) : vary c₀ w u = -δ w ld (0,u) :=
  (variation h.c₀_s w).unique ((diff h.first.ld_s w).neg.sub_const (1/2))
theorem d₀_diff (hw : w.1=0) : vary d₀ w u = δ w md (u.1,u) :=
  (variation h.d₀_s w).unique ((end_var h.last.md_s hw).add_const (1/2))
theorem H_diff (hw : w.1=0) : vary H w u = δ w Hs (u.1,u)-δ w Hs (0,u) :=
  (variation h.H_smooth w).unique ((end_var (h.last.H_s h.2.2.ne') hw).sub (diff (h.first.H_s h.2.2.ne') w))
theorem K_diff (hw : w.1=0) : vary K w u = δ w Ks (u.1,u)-δ w Ks (0,u) :=
  (variation h.K_smooth w).unique ((end_var (h.last.K_s h.2.2) hw).sub (diff (h.first.K_s h.2.2) w))

theorem B₀_rate (w : Data) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (B₀ u w) (Real.exp s * l (s,u)^2 * δ w point (s,u)) s := by
  convert! (h.leftVar w).green h.left hs using 1
  simp only [eval,Pi.zero_apply]
  ring
theorem B₁_rate (w : Data) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (B₁ u w) (Real.exp s * m (s,u)^2 * δ w point (s,u)) s := by
  convert! (h.rightVar w).green h.right hs using 1
  simp only [eval,Pi.zero_apply]
  ring
theorem J₀_rate (w : Data) (hs : s ∈ Icc 0 u.1) :
    HasDerivAt (J₀ u w) (g (s,u) * δ w point (s,u)) s := by
  convert! ((h.leftVar w).green h.right hs).const_mul (d u) using 1
  simp only [g,eval,Pi.zero_apply]
  ring

theorem fixed (hw : w.1=0) {f : Fun} {c : ℝ} (hh : ContDiffAt ℝ ω f (s,u))
    (he : ∀ u', Good u' → u'.1=u.1 → f (s,u')=c) : δ w f (s,u)=0 := by
  have hi := h.vary_at w hh (contDiffAt_const (c := c)) he hw
  simpa [vary] using hi

theorem start_l (hw : w.1=0) : δ w l (0,u) = 0 := h.fixed hw h.first.l_s fun _ h _ => h.left0
theorem end_l (hw : w.1=0) : δ w l (u.1,u) = 0 := h.fixed hw h.last.l_s fun _ h e => e ▸ h.left1
theorem start_m (hw : w.1=0) : δ w m (0,u) = 0 := h.fixed hw h.first.m_s fun _ h _ => h.right0
theorem end_m (hw : w.1=0) : δ w m (u.1,u) = 0 := h.fixed hw h.last.m_s fun _ h e => e ▸ h.right1

theorem B₀_end (hw : w.1=0) : B₀ u w u.1=0 := by simp [B₀,bracket,eval,h.end_l hw,h.left1]
theorem B₁_start (hw : w.1=0) : B₁ u w 0=0 := by simp [B₁,bracket,eval,h.start_m hw,h.right0]
theorem J₀_start (hw : w.1=0) : J₀ u w 0=0 := by simp [J₀,bracket,eval,h.start_l hw,h.right0]
theorem I₀_eq (hw : w.1=0) : I₀ u w = -vary c₀ w u := by
  simp [I₀,B₀,bracket,eval,h.start_l hw,h.left0,h.c₀_diff w]
theorem I₁_eq (hw : w.1=0) : I₁ u w = -Real.exp u.1*vary d₀ w u := by
  simp [I₁,B₁,bracket,eval,h.end_m hw,h.right1,h.d₀_diff hw]

theorem wronskian (w : Data) (hs : s ∈ Icc 0 u.1) :
    J₀ u w s + d u*Real.exp s*(δ w md (s,u)*l (s,u)-δ w m (s,u)*ld (s,u)) = -vary d w u/d u := by
  have hv := h.yes hs
  have he := ((variation (d_smooth h.1.1) w).mul_const (Real.exp s)).mul
    (((diff hv.md_s w).mul (diff hv.l_s w)).sub ((diff hv.ld_s w).mul (diff hv.m_s w)))
  have hp : ∀ᶠ x in 𝓝 (0:ℝ), Valid (s,move u w x) := (before (s,u) w).eventually hv.near
  have he := (he.congr_of_eventuallyEq (f₁ := fun _ => 1) (hp.mono fun _ hv => hv.identity.symm)).unique
    (hasDerivAt_const 0 (1:ℝ))
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,move_start] at he
  rw [eq_div_iff h.dpos.ne']
  have hb := hv.identity
  unfold J₀ bracket eval
  linear_combination d u * he - vary d w u * hb

theorem J_eq (hw : w.1=0) : J u w = -vary d w u/d u := by
  have hh := h.wronskian w (right_mem_Icc.mpr h.Tpos.le)
  rw [h.left1,h.end_m hw,mul_zero,zero_mul,sub_zero,mul_zero,add_zero] at hh
  exact hh

theorem J_mono (hw : Rising u w) : StrictMonoOn (J₀ u w) (Icc 0 u.1) :=
  rising (fun _ hs => (h.J₀_rate w hs).continuousAt.continuousWithinAt) (fun _ hs =>
    (h.J₀_rate w (Ioo_subset_Icc_self hs)).deriv.symm ▸ mul_pos (h.gpos hs) (hw.2 _ hs))

theorem J_pos (hw : Rising u w) : 0 < J u w := by
  have hh := h.J_mono hw (left_mem_Icc.mpr h.Tpos.le) (right_mem_Icc.mpr h.Tpos.le) h.Tpos
  rwa [h.J₀_start hw.1] at hh

theorem B₀_mono (hw : Rising u w) : StrictMonoOn (B₀ u w) (Icc 0 u.1) :=
  rising (fun _ hs => (h.B₀_rate w hs).continuousAt.continuousWithinAt) (fun _ hs =>
    (h.B₀_rate w (Ioo_subset_Icc_self hs)).deriv.symm ▸
      mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (h.pair hs).1)) (hw.2 _ hs))

theorem B₁_mono (hw : Rising u w) : StrictMonoOn (B₁ u w) (Icc 0 u.1) :=
  rising (fun _ hs => (h.B₁_rate w hs).continuousAt.continuousWithinAt) (fun _ hs =>
    (h.B₁_rate w (Ioo_subset_Icc_self hs)).deriv.symm ▸
      mul_pos (mul_pos (Real.exp_pos _) (sq_pos_of_pos (h.pair hs).2)) (hw.2 _ hs))

theorem left_estimate (hw : Rising u w) (hs : s ∈ Ioo 0 u.1) : J₀ u w s*l (s,u) < δ w l (s,u) := by
  have he := Ioo_subset_Icc_self hs
  have hh := h.B₀_mono hw he (right_mem_Icc.mpr h.Tpos.le) hs.2
  rw [h.B₀_end hw.1] at hh
  have hi : δ w l (s,u) = J₀ u w s*l (s,u) - d u*B₀ u w s*m (s,u) := by
    unfold J₀ B₀ bracket eval
    linear_combination -δ w l (s,u)*(h.yes he).identity
  rw [hi]
  exact lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg h.dpos hh) (h.pair hs).2))

theorem right_estimate (hw : Rising u w) (hs : s ∈ Ioo 0 u.1) :
    (J u w - J₀ u w s)*m (s,u) < δ w m (s,u) := by
  have he := Ioo_subset_Icc_self hs
  have hh := h.B₁_mono hw (left_mem_Icc.mpr h.Tpos.le) he hs.1
  rw [h.B₁_start hw.1] at hh
  have hi : δ w m (s,u) = (J u w - J₀ u w s)*m (s,u) + d u*B₁ u w s*l (s,u) := by
    rw [h.J_eq hw.1,←h.wronskian w he,add_sub_cancel_left]
    unfold B₁ bracket eval
    linear_combination -δ w m (s,u)*(h.yes he).identity
  rw [hi]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos h.dpos hh) (h.pair hs).1)

theorem diagonal (hw : Rising u w) (hs : s ∈ Ioo 0 u.1) : 0 < δ w g (s,u) := by
  have hv := h.yes (Ioo_subset_Icc_self hs)
  have he := (diff hv.g_s w).unique
    ((((variation (d_smooth h.1.1) w).mul_const (Real.exp s)).mul (diff hv.l_s w)).mul (diff hv.m_s w))
  simp only [Pi.mul_apply,Function.comp_apply,move_start] at he
  have ha : vary d w u = -d u * J u w := by
    rw [h.J_eq hw.1]
    have hn := h.dpos.ne'
    field_simp
  rw [he,ha]
  obtain ⟨hl,hr⟩ := h.pair hs
  have hd := mul_pos h.dpos (Real.exp_pos s)
  nlinarith only [mul_lt_mul_of_pos_right (h.left_estimate hw hs) (mul_pos hd hr),
    mul_lt_mul_of_pos_right (h.right_estimate hw hs) (mul_pos hd hl)]

end Good

end
end FourCycles.Quarter.Parabolic.Dirichlet
