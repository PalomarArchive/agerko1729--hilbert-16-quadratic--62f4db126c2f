module

public import FourCycles.BandDeformation
public import FourCycles.SmallResidues
public import FourCycles.BelowExpansion

@[expose] public section

/-!
# Physical continuation for a small negative index (§6)

At a source we contract radially up to the zero-trace mark.
This preserves the two homogeneous parameters. At an upper sink
we rotate clockwise up to the zero-trace mark. This increases
the positive homogeneous coefficient. Both paths stay in L > 0.
-/

open Set
noncomputable section
namespace FourCycles.DoubleParams
variable {p : DoubleParams} {a : Plane} {s t x y : ℝ}

structure SmallRegion (p : DoubleParams) : Prop where
  hp : p.regular
  hq : -(1/2) < p.q
  hQ : p.q < 0
  hL : 0 < p.L

def SmallSigns : Prop :=
  ∀ (p : DoubleParams), p.SmallRegion → ∀ {a : Plane}, p.field.eval a=0 → 0<a.2 →
    ∀ {x}, 0<x → SelfHit p.field a x → deriv (rayReturn p.field a) x=1 →
      (a.2 ∈ Ioo 1 p.K → 0 < iteratedDeriv 2 (rayReturn p.field a) x) ∧
      (p.K < a.2 → iteratedDeriv 2 (rayReturn p.field a) x < 0)

namespace SmallRegion

variable (z : p.SmallRegion)
include z

theorem terminal (he : p.field.eval a=0) (ha : 0<a.2) (hm : a.2=1 ∨ a.2=p.K)
    (hx : 0<x) (hy : 0<y) (hh : SelfHit p.field a x) (hh' : SelfHit p.field a y) :
    0 < (deriv (rayReturn p.field a) x-1)*(deriv (rayReturn p.field a) y-1) := by
  have hf (v : ℝ) (hv : 0<v) (h : SelfHit p.field a v) :
      if 0 ≤ p.U ∧ 0 ≤ p.V then deriv (rayReturn p.field a) v-1 < 0
      else 0 < deriv (rayReturn p.field a) v-1 := by
    obtain ⟨_,g,_,hd⟩ := graph_of_hit z.hp he ha hv h
    have hg := g.small_terminal z.hp z.hq z.hQ z.hL hm
    rw [hd,←Real.exp_zero]
    split_ifs at hg ⊢
    · exact sub_neg.mpr (Real.exp_lt_exp.mpr hg)
    exact sub_pos.mpr (Real.exp_lt_exp.mpr hg)
  have h₁ := hf x hx hh
  have h₂ := hf y hy hh'
  split_ifs at h₁ h₂
  · exact mul_pos_of_neg_of_neg h₁ h₂
  exact mul_pos h₁ h₂

theorem twist_region (w : (p.twist t).BothRoots) (ht : t ∈ Ico 0 1) : w.params.SmallRegion := by
  refine ⟨p.twist_regular w z.hp,z.hq,z.hQ,?_⟩
  have hC := p.small_C z.hp z.hq z.hQ z.hL
  have hk : 0 < 1-p.q := by linarith only [z.hQ]
  have hd := sq_pos_of_neg (sub_neg.mpr ht.2)
  have hb : (t-1)^2 ≤ 1 := by nlinarith only [ht.1,ht.2]
  have hc : p.C ≤ p.C/(t-1)^2 := (le_div_iff₀ hd).mpr (by simpa using (mul_le_mul_of_nonneg_left hb hC.le))
  change 0 < (1-p.q)*(p.C/(t-1)^2)+p.γ
  exact z.hL.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left hc hk.le) p.γ)

theorem upper (H : SmallSigns) (he : p.field.eval a=0) (hm : p.K < a.2) :
    (p.field.nest a).encard ≤ 2 := by
  have ha := zero_lt_one.trans (z.hp.1.trans hm)
  have ht := p.reach_bound z.hp hm.le
  apply (p.twistMotion a).count ha (s := 1) one_ne_zero ht.1
  unfold Deformation.test
  simp only [one_mul]
  constructor
  · intro t ht' x hx hh hn
    obtain ⟨v,hv,rfl⟩ := p.exists_reach z.hp hm.le (Ico_subset_Icc_self ht')
    obtain ⟨w,hw,_⟩ := p.both_reach z.hp hv.1
    have hz := z.twist_region w (p.reach_bound z.hp hv.1)
    have hb := (p.twist_stationary (p.reach v) a).mpr he
    have hs : 0 < w.change.scale :=
      inv_pos.mpr (mul_pos (neg_pos.mpr (sub_neg.mpr (ht'.2.trans ht.2))) w.hr)
    have hm' : w.params.K < (w.change.map a).2 := by
      rw [w.ordinate]
      apply (div_lt_div_iff_of_pos_right w.hr).mpr
      rw [hw]
      exact hv.2.lt_of_ne (fun h => ht'.2.ne (congrArg p.reach h))
    obtain ⟨hd,hdd⟩ := ray_derivs w hs hb ha hx hh
    change deriv (rayReturn (p.twist (p.reach v)).field a) x=1 at hn
    change iteratedDeriv 2 (rayReturn (p.twist (p.reach v)).field a) x < 0
    rw [hdd]
    exact mul_neg_of_pos_of_neg hs ((H _ hz (w.change.equilibrium hb)
      (zero_lt_one.trans (hz.hp.1.trans hm')) (mul_pos hs hx) (w.hit_map hs hh) (hd ▸ hn)).2 hm')
  intro x hx y hy h₁ h₂
  obtain ⟨w,hw,_⟩ := p.both_reach z.hp hm.le
  have hz := z.twist_region w ht
  have hb := (p.twist_stationary (p.reach a.2) a).mpr he
  have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr (sub_neg.mpr ht.2)) w.hr)
  have hm' : (w.change.map a).2=w.params.K := by rw [w.ordinate]; exact congrArg (·/w.r) hw.symm
  change 0 < (deriv (rayReturn (p.twist (p.reach a.2)).field a) x-1)*
    (deriv (rayReturn (p.twist (p.reach a.2)).field a) y-1)
  rw [(ray_derivs w hs hb ha hx h₁).1,(ray_derivs w hs hb ha hy h₂).1]
  exact hz.terminal (w.change.equilibrium hb) (hm'.symm ▸ zero_lt_one.trans hz.hp.1) (.inr hm')
    (mul_pos hs hx) (mul_pos hs hy) (w.hit_map hs h₁) (w.hit_map hs h₂)

theorem contract_roots (he : p.field.eval a=0) (ha : 0<a.2) (ht : t ≤ 0) (hx : 0<x)
    (hh : SelfHit (p.expand a t) a x) : Nonempty (p.expanded a t).BothRoots := by
  have hs := (p.recenter a t).equilibrium ((p.expand_stationary a t).mpr he)
  have hy : 0 < ((p.recenter a t).map a).2 := by change 0<a.2+0; linarith
  have hk : 0 < (1+2*(p.expanded a t).q)*(p.expanded a t).g := by
    change 0 < (1+2*p.q)*(p.K/(1+2*p.q)-t*a.2)
    have h : 0 < 1+2*p.q := by linarith only [z.hq]
    exact mul_pos h (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg ht ha.le).trans_lt
      (div_pos (zero_lt_one.trans z.hp.1) h)))
  obtain ⟨L,⟨u,hu⟩,_⟩ := Perko.Chart.hit_loop hs hy hx (recenter_hit hh)
  rcases Perko.Chart.half_plane L with hl | hl
  · exact Perko.Chart.positive_pair L hl neg_one_lt_zero hk
  have hn := hl u
  rw [Perko.Chart.y,hu] at hn
  simp only [launch,Prod.snd_add,add_zero] at hn
  exact (hy.not_gt hn).elim

variable (w : (p.expanded a t).BothRoots)

theorem contract_region : w.params.SmallRegion :=
  ⟨⟨(one_lt_div w.hr).mpr w.hrs,z.hp.2⟩,z.hq,z.hQ,(Below.Disk.score w).symm ▸ z.hL⟩

theorem contract_location (ha : 0 < a.2) :
    (w.r-a.2)*(w.s-a.2)=2*a.2*(p.weakTime a-t) := by
  have he : (p.expanded a t).d = w.r+w.s := by rw [w.sum]; change -(-1)*(w.r+w.s) = _; ring
  have hsum : 1+p.K+(1-2*p.q)*t = w.r+w.s := he
  have hprod : p.K-(1+2*p.q)*t*a.2 = w.r*w.s := by
    have hv := w.prod
    change (1+2*p.q)*(p.K/(1+2*p.q)-t*a.2) = -(-1)*w.r*w.s at hv
    rw [mul_sub,mul_div_cancel₀ _ z.hp.2.2.2.2] at hv
    linarith only [hv]
  have htime : 2*a.2*p.weakTime a = (a.2-1)*(a.2-p.K) :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha.ne')
  linear_combination a.2*hsum - hprod - htime

omit z in
theorem contract_transport (he : p.field.eval a=0) (ha : 0<a.2) (hx : 0<x)
    (hh : SelfHit (p.expand a t) a x) :
    let v := w.params
    let m := w.change.map ((p.recenter a t).map a)
    let r := w.change.scale*x
    v.field.eval m = 0 ∧ m.2=a.2/w.r ∧ 0 < w.change.scale ∧ SelfHit v.field m r ∧
      deriv (rayReturn (p.expand a t) a) x = deriv (rayReturn v.field m) r ∧
      iteratedDeriv 2 (rayReturn (p.expand a t) a) x = w.change.scale*iteratedDeriv 2 (rayReturn v.field m) r := by
  have hs : 0 < w.change.scale := inv_pos.mpr (mul_pos (neg_pos.mpr neg_one_lt_zero) w.hr)
  have he' := (p.expand_stationary a t).mpr he
  have hm := (p.recenter a t).equilibrium he'
  have hy : ((p.recenter a t).map a).2=a.2 := add_zero _
  have hh' := recenter_hit hh
  obtain ⟨hd,hdd⟩ := recenter_deriv he' ha hx hh
  obtain ⟨hd',hdd'⟩ := ray_derivs w hs hm (hy.symm ▸ ha) hx hh'
  exact ⟨w.change.equilibrium hm,by rw [w.ordinate,hy],hs,w.hit_map hs hh',hd.trans hd',hdd.trans hdd'⟩

theorem source (H : SmallSigns) (he : p.field.eval a=0) (hm : a.2 ∈ Ioo 1 p.K) :
    (p.field.nest a).encard ≤ 2 := by
  have ha := zero_lt_one.trans hm.1
  have ht : p.weakTime a < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hm.1) (sub_neg.mpr hm.2))
      (mul_pos zero_lt_two ha)
  apply (p.radialMotion a).count ha (s := -1) (by norm_num) (neg_pos.mpr ht).le
  unfold Deformation.test
  simp only [radialMotion,neg_one_mul,neg_neg,neg_neg_iff_pos]
  constructor
  · intro t ht' x hx hh hn
    obtain ⟨w⟩ := z.contract_roots he ha (neg_nonpos.mpr ht'.1) hx hh
    obtain ⟨he',hm',hs,hh',hd,hdd⟩ := contract_transport w he ha hx hh
    have hg := z.contract_location w ha
    have hj : (w.r-a.2)*(w.s-a.2) < 0 := by
      rw [hg]
      exact mul_neg_of_pos_of_neg (mul_pos zero_lt_two ha) (by linarith only [ht'.2])
    obtain ⟨h₁,h₂⟩ := (mul_neg_iff.mp hj).resolve_left (fun h => by linarith only [h.1,h.2,w.hrs])
    have h : (w.change.map ((p.recenter a (-t)).map a)).2 ∈ Ioo 1 w.params.K := by
      rw [hm']
      exact ⟨(one_lt_div w.hr).mpr (sub_neg.mp h₁),
        (div_lt_div_iff_of_pos_right w.hr).mpr (sub_pos.mp h₂)⟩
    rw [hdd]
    exact mul_pos hs ((H _ (z.contract_region w) he' (zero_lt_one.trans h.1)
      (mul_pos hs hx) hh' (hd ▸ hn)).1 h)
  intro x hx y hy h₁ h₂
  obtain ⟨w⟩ := z.contract_roots he ha ht.le hx h₁
  obtain ⟨he',hm',hs,hh',hd,_⟩ := contract_transport w he ha hx h₁
  obtain ⟨_,_,_,hh'',hd',_⟩ := contract_transport w he ha hy h₂
  have hg := z.contract_location w ha
  rw [sub_self,mul_zero] at hg
  let m := w.change.map ((p.recenter a (p.weakTime a)).map a)
  have hm'' : m.2=1 ∨ m.2=w.params.K := by
    rw [show m.2=a.2/w.r from hm']
    rcases mul_eq_zero.mp hg with h | h
    · exact .inl ((div_eq_one_iff_eq w.hr.ne').mpr (sub_eq_zero.mp h).symm)
    exact .inr (congrArg (·/w.r) (sub_eq_zero.mp h).symm)
  rw [hd,hd']
  exact (z.contract_region w).terminal he' (hm'.symm ▸ div_pos ha w.hr) hm''
    (mul_pos hs hx) (mul_pos hs hy) hh' hh''

theorem bound (H : SmallSigns) (ha : 0<a.2) :
    (p.field.nest a).encard ≤ 2 := by
  by_cases he : p.field.eval a=0
  swap
  · have hn : (p.field.nest a).Subsingleton := fun _ hx _ _ => (he hx.2.1).elim
    exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  by_cases hm : a.2=1 ∨ a.2=p.K
  · apply le_trans _ (by norm_num : (1 : ℕ∞) ≤ 2)
    apply encard_le_one_iff_subsingleton.mpr
    by_cases hr : 0 ≤ p.U ∧ 0 ≤ p.V
    · apply p.unique_of_sign z.hp ha (-1)
      intro g _
      simpa only [ite_eq_left hr,neg_one_mul,neg_pos] using g.small_terminal z.hp z.hq z.hQ z.hL hm
    apply p.unique_of_sign z.hp ha 1
    intro g _
    simpa only [ite_eq_right hr,one_mul] using g.small_terminal z.hp z.hq z.hQ z.hL hm
  obtain ⟨h₁,h₂⟩ := not_or.mp hm
  rcases lt_or_gt_of_ne h₁ with h | h
  · have hn := p.unique_of_sign z.hp ha 1 (fun g _ => by
      rw [one_mul]; exact g.small_below z.hp z.hQ z.hL h)
    exact (encard_le_one_iff_subsingleton.mpr hn).trans (by norm_num)
  rcases lt_or_gt_of_ne h₂ with h' | h'
  · exact z.source H he ⟨h,h'⟩
  exact z.upper H he h'

end SmallRegion

end FourCycles.DoubleParams
