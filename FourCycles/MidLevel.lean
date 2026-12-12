module

public import FourCycles.MidMean
public import FourCycles.AfterCrossing

@[expose] public section

/-! # Propagation of the middle secant inequality over a height interval -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Saddle.Middle
variable {p : Params}
theorem secant_deriv (hp : p.saddleRange) (hk : p.k < 0) {l n : ℝ} (hl : 0 < l)
    (hlA : l < p.A) (hAn : p.A < n) (he : height p l = height p n)
    {G g : ℝ → ℝ} (h₁ : HasDerivAt G (g l) l) (h₂ : HasDerivAt G (g n) n) :
    HasDerivAt (secant p G)
      (test p g l n ((G n - G l) / (S p n - S p l)) / (S p n - S p l)) (height p n) := by
  have hn := hp.1.trans hAn
  have hs : S p n - S p l < 0 := sub_neg.mpr (Real.rpow_lt_rpow_of_neg hl (hlA.trans hAn) hk)
  have hi := left_deriv p hp hl hlA
  rw [he] at hi
  have ho := right_deriv p hp hAn
  have hi' := left_inv p hp hl hlA.le
  rw [he] at hi'
  have ho' := right_inv p hp hAn.le
  have hG := (h₂.comp_of_eq _ ho ho'.symm).sub (h₁.comp_of_eq _ hi hi'.symm)
  have hS := ((S_deriv p hn).comp_of_eq _ ho ho'.symm).sub ((S_deriv p hl).comp_of_eq _ hi hi'.symm)
  have hd := hG.div hS (by simp only [Pi.sub_apply,Function.comp_apply,hi',ho']; exact hs.ne)
  simp only [Pi.sub_apply,Function.comp_apply,hi',ho'] at hd
  convert! hd using 1
  have hi'' := (heightD_left p hl hlA).ne
  have ho'' := (heightD_right p hn hAn).ne'
  unfold test
  field_simp [hs.ne]
  ring

def baseD (p : Params) (d y : ℝ) := Sd p y-(1-d)*Jd p y
def base (p : Params) (d y : ℝ) := baseD p d y/heightD p y

namespace Pair
variable (s : Pair p)
def top := height p s.r
include s
theorem hpos : 0 < s.top := height_pos p s.reg s.rpos s.rhs.ne'
theorem secant_eq : secant p (J p) s.top = s.level := by
  unfold secant top
  rw [right_inv p s.reg s.rhs.le,←s.eqn,left_inv p s.reg s.pos s.lhs.le]
  rfl

theorem derivative : HasDerivAt (secant p (J p))
    (test p (Jd p) s.l s.r s.level/(S p s.r-S p s.l)) s.top :=
  secant_deriv s.reg s.neg s.pos s.lhs s.rhs s.eqn (J_deriv p s.pos) (J_deriv p s.rpos)

theorem lift {x : ℝ} (hx : x ∈ Ioc 0 s.top) : ∃ t : Pair p, t.top=x ∧ s.l≤t.l ∧ t.r≤s.r := by
  have he : x ∈ Ioc 0 (height p s.l) := by rw [s.eqn];exact hx
  obtain ⟨hl,h₁,he,_⟩ := left_spec p s.reg s.pos s.lhs he
  obtain ⟨h₂,hr,hf,_⟩ := right_spec p s.reg s.rhs hx
  exact ⟨⟨s.reg,s.high,_,_,s.pos.trans_le hl,h₁,h₂,he.trans hf.symm⟩,hf,hl,hr⟩

theorem before (t : Pair p) (hl : s.top < t.top) (h : s.level ≤ p.f p.p ∨ p.pStar ≤ p.p) :
    t.level < s.level := by
  let f (x : ℝ) := s.level-secant p (J p) x
  have hd (x : ℝ) (hx : x ∈ Icc s.top t.top) : DifferentiableAt ℝ f x ∧
      (f x = 0 → 0 < deriv f x) := by
    obtain ⟨u,rfl,_⟩ := t.lift ⟨s.hpos.trans_le hx.1,hx.2⟩
    have ha := u.derivative.const_sub s.level
    refine ⟨ha.differentiableAt,fun he => ?_⟩
    unfold f at he
    rw [u.secant_eq,sub_eq_zero] at he
    rw [ha.deriv]
    exact neg_pos.mpr (div_neg_of_pos_of_neg (u.drop (he ▸ h)) (sub_neg.mpr u.slt))
  have h₀ : 0 ≤ f s.top := by simp only [f,s.secant_eq,sub_self,le_refl]
  have hh := Excursion.upcross hl (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) h₀
  unfold f at hh
  rw [t.secant_eq,sub_pos] at hh
  exact hh

theorem later (t : Pair p) (hl : s.top ≤ t.top) (h : s.level ≤ p.f p.p ∨ p.pStar ≤ p.p) :
    t.level ≤ s.level := by
  rcases hl.eq_or_lt with he|he
  · rw [←s.secant_eq,←t.secant_eq,he]
  exact (s.before t he h).le

theorem value : ∃ x ∈ Ioo s.l s.r, s.level = p.f (z x) := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope s.U s.UD s.lt
    (fun y hy => (s.Ud (s.pos.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => s.Ud (s.pos.trans hy.1))
  have hp := s.pos.trans hx.1
  rw [s.equal,sub_self,zero_div,s.UD_eq hp,div_eq_zero_iff] at he
  have ha := (mul_eq_zero.mp (he.resolve_right hp.ne')).resolve_right (S_pos p hp).ne'
  unfold poly at ha
  exact ⟨x,hx,(eq_div_iff s.neg.ne).mpr (by linarith only [ha])⟩

theorem cap (h : p.pStar ≤ p.p) : s.level ≤ p.f p.p := by
  by_contra! hg
  have hf : ContinuousAt (fun y => p.f (z y)) p.A := by
    have hc := (z_deriv s.reg.1).continuousAt
    unfold Params.f
    fun_prop
  obtain ⟨a,b,hm,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hf.eventually_lt continuousAt_const hg)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hm.1 s.lhs)
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hm.2 s.rhs)
  have hL := (le_max_right _ _).trans_lt hu
  have hR := hv'.trans_le (min_le_right _ _)
  have hp := s.pos.trans hL
  let t := min (height p u) (height p v)
  have ht := lt_min (height_pos p s.reg hp hu'.ne) (height_pos p s.reg (s.reg.1.trans hv) hv.ne')
  obtain ⟨hl,h₁,he,_⟩ := left_spec p s.reg hp hu' (show t ∈ Ioc 0 (height p u) from ⟨ht,min_le_left _ _⟩)
  obtain ⟨h₂,hh,hf,_⟩ := right_spec p s.reg hv (show t ∈ Ioc 0 (height p v) from ⟨ht,min_le_right _ _⟩)
  let d : Pair p := ⟨s.reg,s.high,_,_,hp.trans_le hl,h₁,h₂,he.trans hf.symm⟩
  have hs : d.top < s.top := height_mono p s.reg h₂.le s.rhs.le (hh.trans_lt hR)
  obtain ⟨x,hx,he⟩ := d.value
  have ht : x ∈ Ioo a b :=
    ⟨(((le_max_left _ _).trans_lt hu).trans_le hl).trans hx.1,(hx.2.trans_le hh).trans (hv'.trans_le (min_le_left _ _))⟩
  exact ((d.before s hs (.inr h)).trans_eq he).not_gt (hr ht)

theorem slope {d : ℝ} (hd : d < 1) (h : s.level ≤ p.f p.p ∨ p.pStar ≤ p.p)
    (hc : (1-d)*s.level ≤ 1) : base p d s.r < base p d s.l := by
  have he := s.drop h
  have hS {y : ℝ} (hy : 0 < y) : Sd p y < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos s.neg (S_pos p hy)) hy
  have hg : Sd p s.r/heightD p s.r-Sd p s.l/heightD p s.l < 0 := sub_neg.mpr
    ((div_neg_of_neg_of_pos (hS s.rpos) (heightD_right p s.rpos s.rhs)).trans
      (div_pos_of_neg_of_neg (hS s.pos) (heightD_left p s.pos s.lhs)))
  have hh : base p d s.r-base p d s.l =
      (1-(1-d)*s.level)*(Sd p s.r/heightD p s.r-Sd p s.l/heightD p s.l)-
        (1-d)*test p (Jd p) s.l s.r s.level := by
    unfold base baseD test
    ring
  exact sub_neg.mp (hh.trans_lt (sub_neg.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hg.le).trans_lt (mul_pos (sub_pos.mpr hd) he))))

end Pair
end FourCycles.Saddle.Middle
