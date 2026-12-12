module

public import FourCycles.StableWideFar
public import FourCycles.StableWideTable
public import FourCycles.StableTilt

@[expose] public section

/-! # Excluding a maximum at widely separated abscissas (§9) -/

namespace FourCycles.One.Stable
open Set Saddle
noncomputable section
variable {p : Params} {ν x y : ℝ} {b : Positive.Profile}

theorem Mix.right_pos (w : Mix p) (hy : p.A < y) : 0 < H p y := by
  have hp := w.A.trans hy
  have := w.theta
  have := w.beta
  have := w.alpha
  have := sub_pos.mpr hy
  rw [w.Hval hp hy.ne']
  apply mul_pos (S_pos p hp)
  unfold U
  positivity

namespace Peak
variable (s : Peak p ν x y) (w : Mix p) (h : Positive.Represents p b) (hd : b.d < 0)
    (r : TailRates (index p) p.A x y (kr p x) (kr p y))
    (t : TailRates.Wide (index p) p.A x y (kr p x) (kr p y))
include s w h hd r t

theorem far : (Wide.rowR p b y).Far := by
  let d := Wide.rowR p b y
  have ha := w.A
  have hp := w.A.trans s.right
  have hρ := b.ρ_pos
  have hS := b.S_pos
  have ha' := sub_pos.mpr s.right
  have hl : b.ρ < p.A := (sub_neg.mp hd).trans_eq h.A
  have hρ' := sub_pos.mpr (hl.trans s.right)
  have ha₂ := r.base
  have hh := t.2.1
  have hM : 1 < index p := by linarith [r.idx.1]
  have he := (s.signs w ha₂.le).2.2.2
  have hv : 0 < D1 p y := sub_pos.mpr (s.eqn.symm.trans_lt he)
  have hI := Wide.identitiesR w h hM hp s.right (hl.trans s.right) (w.right_pos s.right) hv
  refine ⟨r.idx,⟨div_pos ha ha',?_⟩,⟨by unfold Wide.rowR;dsimp;positivity,?_⟩,
    ⟨div_pos hρ hρ',?_⟩,⟨div_pos hp (add_pos hp hS),?_⟩,?_,hI.first,?_⟩
  · exact (div_lt_iff₀ ha').mpr (by linarith only [hh])
  · exact (div_lt_iff₀ (by positivity : 0 < 1+y)).mpr (by linarith only [ha₂,hh])
  · exact (div_lt_div_iff₀ hρ' ha').mpr (by linarith only [mul_lt_mul_of_pos_right hl hp])
  · exact (div_lt_one (add_pos hp hS)).mpr (lt_add_of_pos_right _ hS)
  · unfold Wide.rowR;dsimp only
    field_simp
    linarith only [mul_lt_mul_of_pos_right ha₂ hp]
  have hi : d.k = p.k := w.frac_index.2.symm
  change d.k*d.BR*d.TR < 107/100
  rw [hi]
  exact (hI.rate hv).symm.trans_lt t.2.2.1

theorem table_order :
    (Wide.rowL p b x).JL*(Wide.rowL p b x).TL <
    (Wide.rowR p b y).JR*(Wide.rowR p b y).TR := by
  let f := Wide.rowL p b x
  let d := Wide.rowR p b y
  let m := index p
  have hr : d.Far := s.far w h hd r t
  have hx := s.left.1
  have ha := w.A
  have hy := w.A.trans s.right
  have hρ := b.ρ_pos
  have hS := b.S_pos
  have hl : b.ρ < p.A := (sub_neg.mp hd).trans_eq h.A
  have hM : 1 < index p := by linarith [r.idx.1]
  have he := (s.signs w r.base.le).2.2.2
  have hv : 0 < D1 p x := sub_pos.mpr he
  have hxl := w.left_below h s.left hv.le
  have hI := Wide.identitiesL w h hM hx s.left.2 hxl (w.left_pos s.left hv.le) hv
  have hlarge : 23*y < b.S := by
    have hh : y/(y+b.S) < 1/24 := hr.size
    rw [div_lt_iff₀ (add_pos hy hS)] at hh
    linarith only [hh]
  have hh : 60 < y := by linarith [r.base,t.2.1]
  have hau : 0 < max 2 m-x := by linarith [le_max_left 2 m,t.1]
  have hal : f.a ∈ Ioo 0 (x/(max 2 f.m-x)) :=
    ⟨div_pos hx (sub_pos.mpr s.left.2),div_lt_div_of_pos_left hx hau (sub_lt_sub_right r.radius x)⟩
  have heq : f.a < f.p := div_lt_div_of_pos_left hx (sub_pos.mpr hxl) (sub_lt_sub_right hl x)
  have hc : f.c ∈ Ioo 0 (x/1000) :=
    ⟨div_pos hx (add_pos hx hS),div_lt_div_of_pos_left hx (by norm_num) (by linarith)⟩
  have hleft := f.left_bound r.idx ⟨hx,t.1⟩ rfl hal heq hc hI.first
  have hd₁ : 0 < d.a := hr.alpha.1
  have hd₂ : 0 < max 2 d.m := by linarith [le_max_left 2 d.m]
  have hu : d.l < d.a/(max 2 d.m*(1+d.a)+d.a) := by
    have hg : d.l = d.a/(p.A*(1+d.a)+d.a) := by
      have := sub_pos.mpr s.right
      unfold d Wide.rowR;dsimp only;field_simp;ring
    rw [hg]
    apply div_lt_div_of_pos_left hd₁ (by positivity)
    exact add_lt_add_left (mul_lt_mul_of_pos_right r.radius (by positivity)) _
  have hright := d.right_bound r.idx ⟨hd₁,by linarith [hr.alpha.2]⟩
    ⟨hr.ell.1,hu⟩ hr.pole ⟨hr.scale.1,by linarith [hr.size]⟩ hr.sign
  have hscale : 50*f.c < d.c := by
    change 50*(x/(x+b.S)) < y/(y+b.S)
    rw [←mul_div_assoc,div_lt_div_iff₀ (add_pos hx hS) (add_pos hy hS)]
    linarith only [mul_lt_mul_of_pos_right t.1 (add_pos hy hS),mul_lt_mul_of_pos_right hh hS,
      hlarge,mul_pos hx hy,hS]
  have hbeta : 0 < Wide.Data.beta m := by
    have : 0 < m-1 := sub_pos.mpr hM
    have : 0 < m := w.idx
    unfold Wide.Data.beta;positivity
  have hβ := Wide.Data.beta_bound r.idx
  rw [←w.frac_index.2] at hβ
  change p.k*(Wide.Data.top m-Wide.Data.bot m) ≤ Wide.Data.beta m*(max 2 m-1) at hβ
  have hrate : max 2 m-1 < kr p x := by
    have hratio := t.2.2.2.2.trans_le r.ratio
    change max 2 m-2 < _ at hratio
    linarith only [hratio,r.one]
  rw [hI.rate hv] at hrate
  change max 2 m-1 < p.k*f.BL*f.TL at hrate
  have hb : Wide.Data.top m-Wide.Data.bot m < Wide.Data.beta m*f.BL*f.TL := by
    apply lt_of_mul_lt_mul_left _ w.k.le
    linarith only [hβ,mul_lt_mul_of_pos_left hrate hbeta]
  change (f.JL+Wide.Data.beta m*f.BL)*f.TL < Wide.Data.top m+50*f.c at hleft
  change Wide.Data.bot m+d.c < d.JR*d.TR at hright
  change f.JL*f.TL < d.JR*d.TR
  linarith only [hb,hleft,hright,hscale]

theorem wide_work (v : Flights p) :
    (ν*H p y-H p x)*(-F p x-ν*F p y)/2 < ν^2*One.work p b y-One.work p b x := by
  have hm : 1 < index p := by linarith [r.idx.1]
  have hy := w.A.trans s.right
  have ha : b.ρ < p.A := (sub_neg.mp hd).trans_eq h.A
  have hsig := s.signs w r.base.le
  have hx : 0 < D1 p x := sub_pos.mpr hsig.2.2.2
  have he : D1 p y = D1 p x := by unfold D1;rw [s.eqn]
  have hH := w.left_pos s.left hx.le
  have hJ := w.right_pos s.right
  have hi := Wide.identitiesL w h hm s.left.1 s.left.2 (w.left_below h s.left hx.le) hH hx
  have ho := Wide.identitiesR w h hm hy s.right (ha.trans s.right) hJ (he.symm ▸ hx)
  have hN := w.work_pos h hd v hm hy
  have hν := s.nu.1
  have hY := neg_pos.mpr (w.negative hy s.right.ne')
  have h₁ : One.work p b x*H p y < ν*One.work p b y*H p x := by
    have hc : D2 p y ≤ ν*D2 p x := s.curvature
    have hl := s.table_order w h hd r t
    have hj := mul_lt_mul_of_pos_right hl (show 0 < H p x*H p y*D1 p x by positivity)
    have hh := ho.curvature
    rw [he] at hh
    apply lt_of_mul_lt_mul_right _ hsig.2.1.le
    linarith only [hj,congrArg (H p y*·) hi.curvature,congrArg (H p x*·) hh,
      mul_le_mul_of_nonneg_left hc (mul_pos hN hH).le]
  have h₂ : (3/2)*(-F p y)*H p y < One.work p b y := by
    have hh := mul_lt_mul_of_pos_left (s.far w h hd r t).weight (mul_pos ho.scale hJ)
    linarith only [hh,congrArg (H p y*·) ho.weight,ho.work]
  have h₃ : -F p x < 2*(ν*(-F p y)) :=
    (div_lt_iff₀ (mul_pos hν hY)).mp ((s.rates w r.base.le).2.trans_lt t.2.2.2.1)
  have hz := mul_lt_mul_of_pos_left (s.excess_F w) w.gamma
  have h₄ : 0 < ν*H p y-H p x := by unfold H;linarith only [hz,s.order]
  have he' : (ν*H p y-H p x)*(-F p x-ν*F p y)/2 <
      (3/2)*ν*(-F p y)*(ν*H p y-H p x) := by
    linarith only [mul_lt_mul_of_pos_left h₃ h₄]
  refine he'.trans ?_
  apply lt_of_mul_lt_mul_right _ hJ.le
  linarith only [h₁,mul_lt_mul_of_pos_left h₂ (mul_pos hν h₄)]

end Peak

/-- The displaced-line and equal-slope tests together give
strict negative physical curvature at every neutral match in the
large range with the indicated tilt. -/
theorem large_curvature (h : Positive.Represents p b) (hd : b.d < 0)
    (ht : p.q ≤ 1/3 ∨ threshold p ≤ p.p) (hs : tilt p)
    {m : Plane} {r : ℝ} {H : p.saddleRange} (d : Saddle.RayData p H m r)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  obtain ⟨v⟩ := flights d hm hy
  have hp : threshold p ≤ p.p := by
    rcases ht with ht | ht
    · have hu := (sink_occupation h hd v).2.2.2 (.inl ht)
      exact le_trans (by unfold threshold Params.k; linarith)
        ((station_index H (h.q ▸ b.q_pos)).mpr hu.1.le)
    exact ht
  have w := Mix.of_match h hd v hp
  by_cases hf : Cert.First (index p) p.A
  · exact first_curvature h hd hp hf d hm hy hn
  have hidx : 9/5 < index p := lt_of_not_ge fun hz => hf (.inl hz)
  have ha : 2 < p.A := lt_of_not_ge fun hz => hf (.inr ⟨w.station.trans_le hz,hz⟩)
  have hq : p.q ≠ -1 := by linarith [w.q]
  let a := d.waves hq hn
  have hrows := rows d hm hy w.alpha
  apply curvature w.toConditions d hm hy hn hq
  apply ordered_large a hrows w.toConditions h hd hp
  intro l ν i j hc
  have hpk := peak a hrows w.toConditions hc
  rcases hpk.alternatives w hidx ha with ⟨hr,hwide⟩ | ⟨hi,_,hshift⟩
  · exact (hpk.wide_work w h hd hr hwide v).not_ge
      (crest_work w h hd v (by linarith) a hrows hc).le
  exact crest_shift w h hd v hi.le a hrows hc (hpk.below_roof w hs hi hshift)

theorem single_large_curvature (h : Positive.Represents p b) (hd : b.d < 0)
    (ht : p.q ≤ 1/3 ∨ threshold p ≤ p.p) (hc : 1+4*p.k*p.C ≤ 0)
    {m : Plane} {r : ℝ} {H : p.saddleRange} (d : Saddle.RayData p H m r)
    (hm : p.field.eval m = 0) (hy : 0 < m.2) (hn : deriv (rayReturn p.field m) r = 1) :
    iteratedDeriv 2 (rayReturn p.field m) r < 0 := by
  apply large_curvature h hd ht _ d hm hy hn
  obtain ⟨v⟩ := flights d hm hy
  have hs := (sink_occupation h hd v).2.2.2 ht
  have hv : threshold p ≤ p.p := by
    rcases ht with ht | ht
    · exact le_trans (by unfold threshold Params.k; linarith)
        ((station_index H (h.q ▸ b.q_pos)).mpr hs.1.le)
    exact ht
  exact (Mix.of_match h hd v hv).tilt_of_single hc

end
end FourCycles.One.Stable
