module

public import FourCycles.MomentRates

@[expose] public section

/-!
# Large shifts at higher indices (§7, Lemma 7.8, parts 2 and 3)

A nonnegative accumulated force difference has strictly positive
derivative. Dilation after its first zero excludes a second orbit.
-/

namespace FourCycles.One
open Set Saddle Excursion
open scoped Topology
noncomputable section
variable {p : Params} {l n : ℝ} {b : Positive.Profile}

def largeShift (p : Params) (b : Positive.Profile) : Prop :=
  (p.A ≤ index p ∧ 3/2*Real.sqrt (index p*p.A) ≤ b.ρ) ∨
  (index p ≤ p.A ∧ 2*p.A ≤ b.ρ ∧ SinhPair.Narrow (index p) p.A)

def bracket (p : Params) (b : Positive.Profile) (l n : ℝ) :=
  SinhPair.E p l n + (b.S-b.ρ)*SinhPair.w p l n - b.ρ*b.S

theorem bracket_eq (hq : 0 < p.q) (hk : 0 < p.k) (hl : 0 < l) (hln : l < n) :
    work p b n-work p b l = b.u*(I₀ p n-I₀ p l)*bracket p b l n := by
  obtain ⟨_,_,_,he,hf⟩ := SinhPair.normalized hq hk hl hln
  unfold work bracket
  linear_combination b.u*(b.S-b.ρ)*he + b.u*hf

private theorem moment_pos {w E S ρ f g : ℝ} (hw : 0 < w) (hE : 0 < E) (hS : 0 < S)
    (hh : 0 ≤ E+(S-ρ)*w-ρ*S) (hup : 2*f < g)
    (h : (3/2*w ≤ ρ ∧ -2*f < g) ∨ (2*w ≤ ρ ∧ -f < g)) :
    0 < E*g+(S-ρ)*w*f := by
  have hr : w ≤ ρ := by rcases h with ⟨ha,_⟩|⟨ha,_⟩ <;> linarith
  rcases le_or_gt 0 f with hf|hf
  · have he : 0 ≤ 2*E+(S-ρ)*w := by
      linarith only [hh,hE,mul_pos (hw.trans_le hr) hS]
    linarith only [mul_nonneg he hf,mul_lt_mul_of_pos_left hup hE]
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · have he : (S-ρ)*w ≤ 2*E := by
      linarith only [hh,mul_le_mul_of_nonneg_right ha hS.le,mul_pos (hw.trans_le hr) hw]
    linarith only [mul_le_mul_of_nonpos_right he hf.le,mul_lt_mul_of_pos_left hb hE]
  have he : (S-ρ)*w ≤ E := by
    linarith only [hh,mul_le_mul_of_nonneg_right ha hS.le,mul_pos (hw.trans_le hr) hw]
  linarith only [mul_le_mul_of_nonpos_right he hf.le,mul_lt_mul_of_pos_left hb hE]

theorem bracket_deriv (hp : p.saddleRange) (hq : 1/3 < p.q) (hk : 0 < p.k)
    (h : Pair p l n) (hshift : largeShift p b) (hb : 0 ≤ bracket p b l n) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => bracket p b (left p t) (right p t)) d (height p l) := by
  have hq' : 0 < p.q := by linarith
  have hm : SinhPair.m p < 2 := by rw [SinhPair.m,div_lt_iff₀ hq',Params.k]; linarith
  obtain ⟨u,d,hd,h₁,h₂⟩ := SinhPair.log_derivatives hp hq' hk hm h
  obtain ⟨_,hw,hE,_⟩ := SinhPair.normalized hq' hk h.pos (h.lower.trans h.upper)
  have he := moment_pos hw hE b.S_pos hb u.rates.1 (by
    rcases hshift with ⟨hA,hr⟩ | ⟨hA,hr,hn⟩
    · have hv : SinhPair.w p l n ≤ Real.sqrt (index p*p.A) := SinhPair.w_sqrt hp hq hk hA h
      exact .inl ⟨by linarith only [hv,hr],u.rates.2.1 hA⟩
    have hv := SinhPair.w_le hp hq hk hA h
    exact .inr ⟨by linarith only [hv,hr],u.rates.2.2 hn⟩)
  refine ⟨_,?_,(h₂.add (h₁.const_mul (b.S-b.ρ))).sub_const (b.ρ*b.S)⟩
  linarith only [mul_pos hd he]

theorem work_grows_of_bracket (hp : p.saddleRange) (h : Positive.Represents p b)
    (hder : ∀ {l n}, Pair p l n → 0 ≤ bracket p b l n → ∃ d, 0 < d ∧
      HasDerivAt (fun t => bracket p b (left p t) (right p t)) d (height p l)) :
    workIncreasing p b := by
  intro l n hl hlA hAn he hf
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have z : Pair p l n := ⟨hl,hlA,hAn,he⟩
  let t := height p l
  have hL : left p t=l := (z.final hp).1
  have hN : right p t=n := (z.final hp).2
  have h₀ := (SinhPair.normalized hq' hk hl (hlA.trans hAn)).1
  have hb : 0 ≤ bracket p b l n := by
    have hh := sub_nonneg.mpr hf
    rw [bracket_eq hq' hk hl (hlA.trans hAn)] at hh
    exact nonneg_of_mul_nonneg_right hh (mul_pos b.u_pos h₀)
  obtain ⟨d,hd,hB⟩ := hder z hb
  have h₁ : HasDerivAt (left p) (heightD p l)⁻¹ t := Saddle.left_deriv p hp hl hlA
  have h₂ : HasDerivAt (right p) (heightD p n)⁻¹ t := by
    rw [show t=height p n from he]; exact Saddle.right_deriv p hp hAn
  have hx := heightD_left p hl hlA
  have hy := heightD_right p z.high hAn
  have hW : HasDerivAt (netWork p b) (W p n-W p l) t := by
    have hwl := work_force h hp hl hlA.ne
    have hwn := work_force h hp z.high hAn.ne'
    have hv := (hwn.comp_of_eq t h₂ hN.symm).sub (hwl.comp_of_eq t h₁ hL.symm)
    rw [mul_inv_cancel_right₀ hy.ne',mul_inv_cancel_right₀ hx.ne,z.values (by linarith)] at hv
    convert! hv using 1
    ring
  have hm : ∃ f, 0 < f ∧ HasDerivAt (fun u => I₀ p (right p u)-I₀ p (left p u)) f t := by
    have hwl := I₀_deriv hp hl
    have hwn := I₀_deriv hp z.high
    have hv := (hwn.comp_of_eq t h₂ hN.symm).sub (hwl.comp_of_eq t h₁ hL.symm)
    refine ⟨_,?_,hv⟩
    have hxi : (heightD p l)⁻¹ < 0 := by rw [← one_div]; exact one_div_neg.mpr hx
    have hn := z.high
    have hn' := S_pos p hn
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hxi.le).trans_lt
      (mul_pos (by positivity) (inv_pos.mpr hy)))
  obtain ⟨f,hf',hm⟩ := hm
  have hv := hW.unique (((hm.const_mul b.u).mul hB).congr_of_eventuallyEq (by
    filter_upwards [SinhPair.local_pair hp z] with u hu
    exact bracket_eq hq' hk hu.pos (hu.lower.trans hu.upper)))
  rw [hL,hN] at hv
  linarith only [hv,mul_nonneg (mul_pos b.u_pos hf').le hb,mul_pos (mul_pos b.u_pos h₀) hd]

theorem work_high (hp : p.saddleRange) (h : Positive.Represents p b) (hq : 1/3 < p.q)
    (hshift : largeShift p b) : workIncreasing p b :=
  work_grows_of_bracket hp h (fun z hb => bracket_deriv hp hq
    (sub_pos.mpr (h.q ▸ b.q_lt)) z hshift hb)

theorem energy_upper (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hl : 0 < l) (hln : l < n) : SinhPair.E p l n < n*SinhPair.w p l n := by
  let f := fun t => n*I₁ p t-I₂ p t
  have he {t : ℝ} (ht : 0 < t) : HasDerivAt f ((n-t)*(S p t)^2/t^2) t := by
    convert! ((I₁_deriv ht).const_mul n).sub (I₂_deriv hp ht) using 1
    field_simp
  have hv := rises hln (fun t ht => (he (hl.trans_le ht.1)).continuousAt.continuousWithinAt) (by
    intro t ht
    have ht' := hl.trans ht.1
    have hS := S_pos p ht'
    have hn := sub_pos.mpr ht.2
    rw [(he ht').deriv]
    positivity)
  obtain ⟨hd,_,_,h₁,h₂⟩ := SinhPair.normalized hq hk hl hln
  unfold f at hv
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [mul_assoc,← h₁,← h₂]
  linarith only [hv]

theorem cutoff_eq (h : Positive.Represents p b) : b.cutoff = 1+2*index p := by
  unfold Positive.Profile.cutoff Positive.Profile.k
  rw [h.q]
  change 2*index p+1=_
  ring

theorem work_beyond (hp : p.saddleRange) (h : Positive.Represents p b) (hq : 1/3 < p.q)
    (hS : b.cutoff^2 ≤ b.S) (hA : p.A ≤ index p) (hr : 3/2*Real.sqrt (index p*p.A) ≤ b.ρ)
    (z : Pair p l n) (he : work p b l ≤ work p b n) : index p < n := by
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hh := z.lower.trans z.upper
  obtain ⟨h₀,hw,hE,_⟩ := SinhPair.normalized hq' hk z.pos hh
  have hb := sub_nonneg.mpr he
  rw [bracket_eq hq' hk z.pos hh] at hb
  have hv := nonneg_of_mul_nonneg_right hb (mul_pos b.u_pos h₀)
  unfold bracket at hv
  have hv' : SinhPair.w p l n ≤ Real.sqrt (index p*p.A) := SinhPair.w_sqrt hp hq hk hA z
  have hr' : 3/2*SinhPair.w p l n ≤ b.ρ := by linarith only [hv',hr]
  rw [cutoff_eq h] at hS
  have hM : 2*index p ≤ b.S := by linarith only [hS,sq_nonneg (2*index p+1/2)]
  apply lt_of_mul_lt_mul_right _ hw.le
  linarith only [energy_upper hp hq' hk z.pos hh,hv,mul_le_mul_of_nonneg_right hr' b.S_pos.le,
    mul_le_mul_of_nonneg_right hM hw.le,mul_pos b.ρ_pos hw]

theorem F_after (hp : p.saddleRange) (hq : 0 < p.q) (hk : 0 < p.k)
    (hn : index p < n) : F p n < 0 := by
  have hn' := (div_pos hk hq).trans hn
  have hA := hp.1
  have hh : (1-p.A)/(p.q*n) < 1/p.k :=
    (div_lt_div_iff₀ (mul_pos hq hn') hk).mpr (by
      linarith only [(div_lt_iff₀ hq).mp hn,mul_pos hA hk])
  apply mul_neg_of_pos_of_neg (S_pos p hn')
  unfold K
  rw [neg_div]
  linarith only [hh,show 0 < p.A/((1+p.q)*n^2) by positivity]

theorem high_shift_duration (h : Positive.Represents p b) (hp : p.saddleRange)
    (hd : 0 < b.d) (hq' : 1/3 < p.q) (hS : b.cutoff^2 ≤ b.S)
    (hshift : largeShift p b) (z : Flights p) : z.e.duration < z.i.duration := by
  have hi := work_high hp h hq' hshift
  have hq := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  rcases hshift with ⟨hA,hr⟩|⟨hA,_,_⟩
  swap
  · exact work_duration h hp (initial_nonpos hp hq hk
      ((div_le_div_of_nonneg_left hk.le hq (by linarith)).trans hA)) hd hi z
  obtain ⟨c,hc,⟨u⟩,he,ha⟩ := work_cut h hp hd hi z
  have hci : c ∈ Ioc 0 z.i.h := ⟨hc.1,hc.2.le.trans (min_le_left _ _)⟩
  have hce : c ∈ Ioc 0 z.e.h := ⟨hc.1,hc.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hl,hlA,hlh⟩ := z.left c hci
  obtain ⟨hAn,hnh⟩ := z.right c hce
  have hFc : F p (z.n c) < 0 := by
    apply F_after hp hq hk
    apply work_beyond hp h hq' hS hA hr ⟨hl,hlA,hAn,hlh.trans hnh.symm⟩
    obtain ⟨hL,hR⟩ := net_at hp z ⟨hc.1,hc.2.le⟩
    change work p b (right p c)-work p b (left p c) = 0 at he
    rw [hL,hR] at he
    linarith only [he]
  apply u.duration z.common.symm hc.1 (fun x hx => (ha x hx).le)
  intro k hk' x hx hy
  let y := stretch c k x
  have hxy : x < y := by unfold y stretch; nlinarith [hx.1]
  have hxi : x ∈ Ioc 0 z.i.h := ⟨hc.1.trans hx.1,(hxy.trans hy).le⟩
  have hyi : y ∈ Ioc 0 z.i.h := ⟨hxi.1.trans hxy,hy.le⟩
  obtain ⟨hy₀,hy₁,hy₂⟩ := z.left y hyi
  obtain ⟨hx₀,hx₁,hx₂⟩ := z.left x hxi
  let a := (Positive.Flights.of_saddle z).wings h
  have hly : z.l y < z.l x := a.l_dec hxi.1 hxy hyi.2
  have h₂ := mul_lt_mul_of_pos_left (wing_left h hd hA hy₀ hly hx₁) b.u_pos
  rw [height_eq p (by linarith)] at hnh hx₂ hy₂
  have hE : p.γ*(x-c) < W p (z.l x) := by
    have hγ : 0 < p.γ := by rw [← Positive.gamma_eq]; exact (Positive.gamma_bounds hq).1
    have hw : 0 < wing p b.ρ b.S (z.l x) := by
      rw [wing_eq h]
      exact mul_pos (mul_pos (J_pos p hx₀) (add_pos hx₀ b.S_pos))
        (zero_lt_one.trans (b.Q_left_gt (h.A.symm ▸ hx₁) hd))
    rw [force_wing h hx₀ hx₁.ne]
    have he' : x-c = F p (z.n c)-F p (z.l x) := by linarith only [hnh,hx₂]
    rw [he']
    linarith only [mul_neg_of_pos_of_neg hγ hFc,mul_pos b.u_pos hw]
  have hI : W p (z.l y) - W p (z.l x) < p.γ*(y-x) := by
    rw [force_wing h hy₀ hy₁.ne,force_wing h hx₀ hx₁.ne]
    have he' : y-x = F p (z.l x)-F p (z.l y) := by linarith only [hx₂,hy₂]
    rw [he']
    linarith only [h₂]
  change W p (z.l y)/k < W p (z.n x)
  apply lt_trans _ (ha x ⟨hx.1,lt_min (hxy.trans hy) hx.2⟩)
  rw [div_lt_iff₀ (by linarith)]
  have he' : y-x = (k-1)*(x-c) := by unfold y stretch; ring
  rw [he'] at hI
  linarith only [hI,mul_lt_mul_of_pos_left hE (sub_pos.mpr hk')]

theorem narrow_of_large (hp : p.saddleRange) (h : Positive.Represents p b)
    (hq : 1/3 < p.q) (hi : index p < p.A) (hA : p.A < largeRadius p)
    (hS : b.cutoff^2 ≤ b.S) (hr : 2*p.A ≤ b.ρ) (hu : b.ρ*b.S/p.A < 1+1/level p) :
    SinhPair.Narrow (index p) p.A := by
  have hq' := h.q ▸ b.q_pos
  have hk : 0 < p.k := sub_pos.mpr (h.q ▸ b.q_lt)
  have hm : 0 < index p := div_pos hk hq'
  have hm' : index p < 2 := by rw [index,div_lt_iff₀ hq',Params.k]; linarith
  have ha := hp.1
  refine ⟨hm,hm',ha,(lt_div_iff₀ (by positivity)).mp hA,?_⟩
  have hd := sub_pos.mpr hi
  have hv : 2*b.S ≤ b.ρ*b.S/p.A :=
    (le_div_iff₀ ha).mpr (by linarith only [mul_le_mul_of_nonneg_right hr b.S_pos.le])
  rw [cutoff_eq h] at hS
  have hh : 2*(1+2*index p)^2-1 < 1/level p := by linarith only [hu,hv,hS]
  rw [level_eq hp hq' hk,one_div,inv_div,lt_div_iff₀ hd] at hh
  linarith only [hh]

theorem high_shift_unique (hp : p.saddleRange) (h : Positive.Represents p b)
    (hd : 0 < b.d) (hq : 1/3 < p.q)
    (hshift : (p.A ≤ index p ∧ 3/2*Real.sqrt (index p*p.A) ≤ b.ρ) ∨
      (index p < p.A ∧ 2*p.A ≤ b.ρ))
    {m : Plane} (hr : RegularNest p m) : (p.field.nest m).Subsingleton := by
  rcases le_or_gt b.S (b.cutoff^2) with hS|hS
  · exact (Positive.Side.of_regular hr).unique_of_smooth h (b.smooth_inc hS)
  rcases hshift with ht|⟨hi,hρ⟩
  · exact hr.of_duration (.inr (high_shift_duration h hp hd hq hS.le (.inl ht)))
  rcases le_or_gt (largeRadius p) p.A with ha|ha
  · exact high_unique hp h hd hq (.inl ha) hr
  rcases le_or_gt (1+1/level p) (b.ρ*b.S/p.A) with hu|hu
  · exact high_unique hp h hd hq (.inr ⟨hi,hu⟩) hr
  exact hr.of_duration (.inr (high_shift_duration h hp hd hq hS.le
    (.inr ⟨hi.le,hρ,narrow_of_large hp h hq hi ha hS.le hρ hu⟩)))

/-- The basic restrictions of Lemma 7.9 in the source branch. -/
structure SourceDomain (p : Params) (b : Positive.Profile) : Prop where
  q : 1/3 < p.q
  radius : p.A < largeRadius p
  cutoff : b.cutoff^2 < b.S
  criterion : ¬ b.criterion
  lower : p.A ≤ index p → b.ρ < 3/2*Real.sqrt (index p*p.A)
  upper : index p < p.A → b.ρ < 2*p.A
  product : index p < p.A → b.ρ*b.S/p.A < 1+1/level p

theorem source_domain (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    (h : Positive.Represents p b) (hd : 0 < b.d) {m : Plane} (hr : RegularNest p m)
    (hn : ¬ (p.field.nest m).Subsingleton) : SourceDomain p b := by
  have hq : 1/3 < p.q := lt_of_not_ge (fun hh => hn (low_unique hp h hd hh (.inr (gamma_bound h hp hc)) hr))
  let side := Positive.Side.of_regular hr
  exact ⟨hq,lt_of_not_ge (fun hh => hn (high_unique hp h hd hq (.inl hh) hr)),
    lt_of_not_ge (fun hh => hn (side.unique_of_smooth h (b.smooth_inc hh))),
    fun hh => hn (side.unique_of_criterion h hd hh),
    fun hi => lt_of_not_ge (fun hh => hn (high_shift_unique hp h hd hq (.inl ⟨hi,hh⟩) hr)),
    fun hi => lt_of_not_ge (fun hh => hn (high_shift_unique hp h hd hq (.inr ⟨hi,hh⟩) hr)),
    fun hi => lt_of_not_ge (fun hh => hn (high_unique hp h hd hq (.inr ⟨hi,hh⟩) hr))⟩

theorem opposite_domain (hp : p.saddleRange) (hc : 1+4*p.k*p.C < 0)
    {m : Plane} (hr : RegularNest p m) (hn : ¬ (p.field.nest m).Subsingleton) :
    ∃ b : Positive.Profile, Positive.Represents p b ∧ b.cutoff^2 < b.S ∧
      (0 < b.d → SourceDomain p b) := by
  obtain ⟨b,h,hS,_⟩ := Positive.remaining hp hc hr hn
  exact ⟨b,h,hS,fun hd => source_domain hp hc h hd hr hn⟩

end
end FourCycles.One
