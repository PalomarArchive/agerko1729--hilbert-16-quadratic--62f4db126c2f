module

public import FourCycles.SourceProxyOrder
public import FourCycles.WeakPower

@[expose] public section

/-! # Comparing logarithmic derivatives of the cubic (§11.4) -/

noncomputable section
open Set
namespace FourCycles.Saddle.CommonSource
open WeakPower
variable {p : Params} (s : CommonSource p)

def H (x : ℝ) := x^2*(s.w.c-x)
def logH (y : ℝ) := g s.w (z y)/B p y

theorem div_le_div_of_nonpos_right {a b d : ℝ} (h : a ≤ b) (hd : d ≤ 0) : b/d ≤ a/d := by
  simp only [div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right h (inv_nonpos.mpr hd)

include s
theorem H_pos {x : ℝ} (hx : x ∈ Ioo 0 1) : 0 < s.H x :=
  mul_pos (sq_pos_of_pos hx.1) (sub_pos.mpr (hx.2.trans s.c))

theorem H_before {x y : ℝ} (hx : 0 < x) (hxy : x < y) (he : s.H x ≤ s.H y) :
    3*x < 2*s.w.c := by
  by_contra! hn
  have ht : (x+y)*s.w.c < x^2+x*y+y^2 := by
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ x+y by linarith),
      mul_pos (sub_pos.mpr hxy) (show 0 < 2*y+x by linarith)]
  unfold H at he
  linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr hxy),he]

theorem eta_le : eta p ≤ p.k := by unfold eta Params.k;linarith [s.h.hi]

theorem proxy (hp : eta p ≤ p.p) (h : 3*p.p ≤ 2*s.w.c) :
    ∃ f : SourceProxy p, f.c ≤ s.w.c ∧ f.a = p.A := by
  have hA := s.h.reg.1
  have hpk : p.p*(1+p.A)=p.A := div_mul_cancel₀ _ (by linarith)
  rcases le_total p.p (2/3) with ht | ht
  · have hu : 1 ≤ 2/p.A := by
      rw [le_div_iff₀ hA]
      linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+p.A by linarith),hpk]
    have hk : 2/p.A*eta p ≤ p.k := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hA]
      have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ 1+p.A by linarith)
      unfold eta Params.k at *
      linarith only [he,hpk]
    exact ⟨⟨s.h,1,2/p.A,p.A,le_rfl,hu,hk,hA,le_rfl,by field_simp;ring⟩,s.c.le,rfl⟩
  have hk : 1*eta p ≤ p.k := by simpa only [one_mul] using s.eta_le
  exact ⟨⟨s.h,3*p.p/2,1,p.A,by linarith,le_rfl,hk,hA,le_rfl,by linarith only [hpk]⟩,by linarith,rfl⟩

theorem proxy_bound (f : SourceProxy p) (hc : f.c ≤ s.w.c) {y : ℝ} (hy : 0 < y) :
    -g s.w (z y)/(1+y)^2 ≤ f.T y := by
  have hh := sub_pos.mpr ((z_mem hy).2.trans_le f.one)
  have hu : 1/(s.w.c-z y) ≤ f.u/(f.c-z y) := (one_div_le_one_div_of_le hh (sub_le_sub_right hc _)).trans
    (div_le_div_of_nonneg_right f.pow hh.le)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold g
  linarith only [hu]

theorem log_order (hp : eta p ≤ p.p) {x y ν : ℝ} (hx : x ∈ Ioo 0 p.A) (hy : p.A < y)
    (hν : ν ∈ Ioo 0 1) (hh : ν*height p x < height p y) (he : s.H (z x) ≤ s.H (z y)) :
    s.logH x < ν*s.logH y := by
  have hy' := s.h.reg.1.trans hy
  have hx' := z_mem hx.1
  have hyz := z_mem hy'
  have hv := s.H_before hx'.1 (z_order hx.1 (hx.2.trans hy)) he
  have hs : ∃ f : SourceProxy p, f.c ≤ s.w.c ∧ x < f.a ∧ (f.F y ≤ f.F x ∨ f.a = p.A) := by
    rcases le_or_gt (3*p.p) (2*s.w.c) with h | h
    · obtain ⟨f,hf,ha⟩ := s.proxy hp h
      exact ⟨f,hf,hx.2.trans_eq ha.symm,.inr ha⟩
    have hu : 0 < 3-2*s.w.c := by linarith [s.one]
    let a := 2*s.w.c/(3-2*s.w.c)
    have ha : 0 < a := div_pos (by linarith [s.c]) hu
    have hA : a ≤ p.A := by
      rw [show a=2*s.w.c/(3-2*s.w.c) from rfl,div_le_iff₀ hu]
      have ht : p.p*(1+p.A)=p.A := div_mul_cancel₀ _ (by linarith [s.h.reg.1])
      linarith only [mul_lt_mul_of_pos_right h (show 0 < 1+p.A by linarith [s.h.reg.1]),ht]
    have hk : 1*eta p ≤ p.k := by simpa only [one_mul] using s.eta_le
    let f : SourceProxy p := ⟨s.h,s.w.c,1,a,s.c.le,le_rfl,hk,ha,hA,by
      have hm : (3-2*s.w.c)*a=2*s.w.c := mul_div_cancel₀ _ hu.ne'
      linarith only [hm]⟩
    have hxa : x < a := by
      rw [show a=2*s.w.c/(3-2*s.w.c) from rfl,lt_div_iff₀ hu]
      have ht : z x*(1+x)=x := div_mul_cancel₀ _ (by linarith [hx.1])
      linarith only [mul_lt_mul_of_pos_right hv (show 0 < 1+x by linarith [hx.1]),ht]
    refine ⟨f,le_rfl,hxa,.inl ?_⟩
    have hf {u : ℝ} (hu : 0 < u) : f.F u = Real.exp (-eta p*Real.log (s.H (z u))) := by
      have := (z_mem hu).1
      have := sub_pos.mpr ((z_mem hu).2.trans s.c)
      rw [H,Real.log_mul (by positivity) (by positivity),Real.log_pow]
      simp [SourceProxy.F,f]
    rw [hf hx.1,hf hy',Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (Real.log_le_log (s.H_pos hx') he) (neg_nonpos.mpr f.eta_pos.le)
  obtain ⟨f,hc,hxa,hF⟩ := hs
  have h := f.compare hx.1 hxa hy hν hh hF
  have hl := div_le_div_of_nonpos_right (s.proxy_bound f hc hx.1) (heightD_left p hx.1 hx.2).le
  have hr := div_le_div_of_nonneg_right (s.proxy_bound f hc hy') (heightD_right p hy' hy).le
  have ht := ((mul_le_mul_of_nonneg_left hr hν.1.le).trans_lt h).trans_le hl
  unfold logH B
  simp only [div_div,neg_div] at ht
  linarith only [ht]

end FourCycles.Saddle.CommonSource
