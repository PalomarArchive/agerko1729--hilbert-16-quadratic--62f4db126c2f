module

public import FourCycles.ParabolicExponentials

@[expose] public section

/-!
# Estimates on a whole duration interval

Bounds evaluated at two rational endpoints suffice to verify
the speed, Green impulse and endpoint cost inequalities.
The inequalities are uniform in the sampled curvature.
-/

namespace FourCycles.Quarter.Parabolic.Dirichlet

open Set

noncomputable section

variable {u : Data} {l b s B C Q V R : ℝ}

namespace Cell

def floor (l : ℝ) := 23/25*Pade.bot (l/3)
def force (l B : ℝ) := (1/l+B+1/2)/floor l+1/(Pade.bot (l/2)*l)
def speed (l B s : ℝ) := s/Pade.top (s/2)-force l B*(4-2*(s+2)/Pade.top (s/2))
def imp (b : ℝ) := 4-32/b+96/b^2-(16/b+96/b^2)/Pade.top (b/2)
def inv (l : ℝ) := quot (l/2) (Pade.top (l/2))
def cost (l b : ℝ) :=
  let v := 1-(inv l)^2
  (1-v/2)*(1/b)+v/2*(1/2+1/(inv l*Pade.top (b/2))*(1/2+1/b))

theorem floor_pos (l : ℝ) : 0<floor l := mul_pos (by norm_num) (Pade.bot_pos _)
theorem force_pos (hl : 0<l) (hb : 0≤B) : 0<force l B := by
  have hp := floor_pos l
  have he := Pade.bot_pos (l/2)
  unfold force
  positivity

theorem floor_le (h : Good u) (hh : large u) (hl : 0≤l) (ht : l≤u.1) : floor l≤r u := by
  refine le_trans ?_ (large_data h.1 hh).2.1.le
  unfold floor low
  gcongr
  exact (Pade.lower (by positivity)).trans (Real.exp_le_exp.mpr (by linarith only [ht]))

theorem force_le (h : Good u) (hh : large u) (hl : 0<l) (ht : l≤u.1)
    (hb : 0≤B) (hq : deficit u≤B^2) : W₀ u/P u ≤ force l B := by
  have he : Pade.bot (l/2)≤E u := (Pade.lower (half_pos hl).le).trans
    (Real.exp_le_exp.mpr (by linarith only [ht]))
  have hi := floor_le h hh hl.le ht
  have hp := floor_pos l
  have hc := Pade.bot_pos (l/2)
  refine (h.force_max hb hq).trans ?_
  unfold force
  gcongr
  exact (Real.exp_pos _).le

theorem top_decay (hs : 0≤s) (ht : s≤32) : 1/Pade.top (s/2) ≤ decay s := by
  rw [decay,Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (Pade.upper (by positivity) (by linarith only [ht]))

theorem speed_lt (h : Good u) (hh : large u) (hl : 0<l) (ht : l≤u.1)
    (hb : 0≤B) (hq : deficit u≤B^2) (hs : 0≤s) (hs' : s≤l) (hv : s≤32) :
    P u*speed l B s < deficit u := by
  have hp := h.speed_cap ⟨hs,hs'.trans ht⟩ (force_le h hh hl ht hb hq)
  have hd := top_decay hs hv
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ h.Ppos.le) hp
  unfold speed load
  simp only [div_eq_mul_inv,one_mul] at hd ⊢
  have hi := force_pos hl hb
  gcongr

theorem imp_le (h : Good u) (ht : u.1≤b) (hb : b≤32) : K u≤ imp b := by
  have ha := h.Tpos.trans_le ht
  have hd := top_decay ha.le hb
  refine (h.Kmax ht).trans ?_
  unfold M imp
  rw [div_eq_mul_inv (16/b+96/b^2),←one_div]
  gcongr

theorem cost_le (h : Good u) (hl : 0<l) (ht : l≤u.1) (hv : u.1≤b) (hb : b≤32)
    (hp : 0<1+(l/2-1)*Pade.top (l/2)) (hi : inv l≤1) :
    cost l b ≤ c₀ u+(k u-j u)/2 := by
  have hU := half_pos hl
  have he := h.inverse_le.trans (qStar_anti hU (by linarith only [ht]))
  have hx : 1/f u≤ inv l := he.trans (quot_le hU (Pade.upper hU.le (by linarith only [ht,hv,hb])) hp)
  have hf := one_div_pos.mpr (zero_lt_one.trans (hf h.1))
  have ho := hf.trans_le hx
  have hd := h.Tpos.trans_le hv
  have ha : E u≤Pade.top (b/2) := (Real.exp_le_exp.mpr (show u.1/2≤b/2 by linarith only [hv])).trans
    (Pade.upper (half_pos hd).le (by linarith only [hb]))
  have hE : 0<E u := Real.exp_pos _
  have hR : r u≤ inv l*Pade.top (b/2) := by
    rw [f,one_div_div,div_le_iff₀ hE] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left ha ho.le)
  have hA := one_div_le_one_div_of_le h.rpos hR
  have hB : 0 ≤ 1-inv l^2 := by nlinarith only [hi,ho]
  have hC : 1-inv l^2 ≤ 1-1/f u^2 := by
    rw [←one_div_pow]
    exact sub_le_sub_left (pow_le_pow_left₀ hf.le hx 2) _
  have hD := one_div_le_one_div_of_le h.Tpos hv
  refine le_trans ?_ (h.cost (hD.trans h.cmin) hB hC hA)
  have hP := h.rpos.trans_le hR
  dsimp only [cost]
  gcongr

structure Criterion (l s a Q B : ℝ) : Prop where
  pos : 0<l
  tick : 0≤s
  near : s≤l
  short : s≤32
  above : 0≤B
  square : Q≤B^2
  slope : a^2≤Q
  small : Q<1
  move : 0<speed l B s
  test : 3*a^2≤Q ∨ a≤1/4 ∧ 4*Q+4*a^2*(floor l*speed l B s) ≤ 2*Q*(floor l*speed l B s)

theorem Criterion.cap {a : Ref} (c : Criterion l s a.k Q B) (h : Good u) (hh : large u)
    (ht : l≤u.1) (hr : Reject a u.1) : deficit u < Q ∧ P u*speed l B s < Q := by
  have hp : deficit u < Q := by
    apply h.prescribed hh hr c.slope c.small
    rcases c.test with hi|⟨hi,ha⟩
    · exact Or.inl hi
    refine Or.inr ⟨hi,?_⟩
    intro v hv he hu hd
    have hl := ht.trans_eq he.symm
    have hq := speed_lt hv hu c.pos hl c.above (hd.trans_le c.square) c.tick c.near c.short
    rw [hd,hv.divide] at hq
    have hb := floor_le hv hu c.pos.le hl
    have hc := mul_le_mul_of_nonneg_right hb (mul_pos hv.Npos c.move).le
    apply le_of_mul_le_mul_right _ (mul_pos (floor_pos l) c.move)
    nlinarith only [ha,hq,hc]
  exact ⟨hp,(speed_lt h hh c.pos ht c.above (hp.le.trans c.square) c.tick c.near c.short).trans hp⟩

structure Pass (l b s a Q B : ℝ) : Prop extends Criterion l s a Q B where
  finite : b≤32
  den : 0<1+(l/2-1)*Pade.top (l/2)
  below : inv l≤1
  bound : Q*imp b < speed l B s*cost l b

theorem Pass.apply {a : Ref} (c : Pass l b s a.k Q B) (h : Good u) (hh : large u)
    (ht : l≤u.1) (hv : u.1≤b) (hr : Reject a u.1) : 0<X u+(k u-j u)/2 := by
  have hp := (c.toCriterion.cap h hh ht hr).2
  have hi := imp_le h hv c.finite
  have he := mul_le_mul hp.le hi h.K_pos.le ((sq_nonneg a.k).trans c.slope)
  refine h.complete (cost_le h c.pos ht hv c.finite c.den c.below) ?_
  apply lt_of_mul_lt_mul_left _ c.move.le
  nlinarith only [c.bound,he]

end Cell

end
end FourCycles.Quarter.Parabolic.Dirichlet
