module

public import FourCycles.IndexCompare
public import FourCycles.OneShellCertificate

@[expose] public section

/-!
# Equal-height comparisons, Lemma 7.3

The two parameter bounds normally deduced from hyperbolic functions
are proved here by subtracting a primitive whose endpoint values agree.
The sign of its derivative against the power weight on either side of
the geometric mean gives the required moment bounds.
-/

namespace FourCycles.One
open Set Saddle Excursion
noncomputable section
variable {p : Params}

def mass (p : Params) (x : ℝ) := S p x / p.k
def rate (p : Params) (x : ℝ) := S p x / x

theorem massD (hk : p.k ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mass p) (rate p x) x := by
  convert! (S_deriv p hx).div_const p.k using 1
  unfold Sd rate
  field_simp

private theorem weight (hq : p.q ≠ 0) {x : ℝ} (hx : 0 < x) :
    rate p x = -p.q * moment p x := by unfold rate moment; field_simp

private theorem rate_order {l n : ℝ} (hl : 0 < l) (hn : l < n)
    (hq : -1 < p.q) (hq' : p.q ≠ 0) : p.q * rate p n < p.q * rate p l := by
  obtain ⟨h, h', _⟩ := moment_bounds hl hn hq hq'
  have hh := mul_pos (sq_pos_of_ne_zero hq') ((mul_pos hl h).trans h')
  rw [weight hq' hl, weight hq' (hl.trans hn)]
  linarith only [hh]

private def mirror (Y x : ℝ) := x+Y^2/x

private theorem mirrorD {x : ℝ} (hx : 0 < x) (Y : ℝ) :
    HasDerivAt (mirror Y) (1-Y^2/x^2) x := by
  convert! (hasDerivAt_id x).add ((hasDerivAt_const x (Y^2)).div (hasDerivAt_id x) hx.ne') using 1
  simp only [id_eq]; ring

private theorem mirror_eq {l n Y : ℝ} (hl : 0 < l) (hn : 0 < n) (h : Y^2=l*n) :
    mirror Y l = mirror Y n := by unfold mirror; rw [h]; field_simp; ring

private theorem rise_split {f : ℝ → ℝ} {l Y n : ℝ} (hl : l < Y) (hn : Y < n)
    (hc : ∀ x ∈ Icc l n, ContinuousAt f x)
    (hd : ∀ x ∈ Ioo l n, x ≠ Y → 0 < deriv f x) : f l < f n := by
  exact (rises hl (fun x hx => (hc x ⟨hx.1,hx.2.trans hn.le⟩).continuousWithinAt)
    (fun x hx => hd x ⟨hx.1,hx.2.trans hn⟩ hx.2.ne)).trans
    (rises hn (fun x hx => (hc x ⟨hl.le.trans hx.1,hx.2⟩).continuousWithinAt)
    (fun x hx => hd x ⟨hl.trans hx.1,hx.2⟩ hx.1.ne'))

theorem mass_compare (hk : p.k ≠ 0) (hq : -1 < p.q) (hq' : p.q ≠ 0)
    {l n Y : ℝ} (hl : 0 < l) (hY : l < Y) (hn : Y < n) (hYY : Y^2=l*n) :
    p.q*(mass p n-mass p l) < p.q*(l*n*(moment' p n-moment' p l)) := by
  have hq₁ : 1+p.q ≠ 0 := by linarith
  have hY' := hl.trans hY
  let f := fun x => p.q*(Y^2*moment' p x-mass p x+rate p Y*mirror Y x)
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt f ((Y^2/x^2-1)*(p.q*rate p x-p.q*rate p Y)) x := by
    convert! ((((momentD' hq₁ hx).const_mul (Y^2)).sub (massD hk hx)).add
      ((mirrorD hx Y).const_mul (rate p Y))).const_mul p.q using 1
    unfold rate; field_simp; ring
  have h : f l < f n := by
    apply rise_split hY hn (fun x hx => (hd (hl.trans_le hx.1)).continuousAt)
    intro x hx he
    have hx' := hl.trans hx.1
    rw [(hd hx').deriv]
    rcases he.lt_or_gt with h | h
    · exact mul_pos (sub_pos.mpr ((one_lt_div (sq_pos_of_pos hx')).mpr (by nlinarith)))
        (sub_pos.mpr (rate_order hx' h hq hq'))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((div_lt_one (sq_pos_of_pos hx')).mpr (by nlinarith)))
        (sub_neg.mpr (rate_order hY' h hq hq'))
  unfold f at h
  rw [mirror_eq hl (hY'.trans hn) hYY, hYY] at h
  linarith only [h]

theorem mean_compare (hk : p.k ≠ 0) (hq : -1 < p.q) (hq' : p.q < 0)
    {l n Y : ℝ} (hl : 0 < l) (hY : l < Y) (hn : Y < n) (hYY : Y^2=l*n) :
    Y*(moment p n-moment p l) < mass p n-mass p l := by
  have hY' := hl.trans hY
  let f := fun x => mass p x-Y*moment p x - (rate p Y/2)*mirror Y x
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt f ((1-Y/x)*(rate p x-rate p Y) + rate p Y/2*(1-Y/x)^2) x := by
    convert! ((massD hk hx).sub ((momentD hq'.ne hx).const_mul Y)).sub
      ((mirrorD hx Y).const_mul (rate p Y/2)) using 1
    unfold rate; field_simp; ring
  have h : f l < f n := by
    apply rise_split hY hn (fun x hx => (hd (hl.trans_le hx.1)).continuousAt)
    intro x hx he
    have hx' := hl.trans hx.1
    rw [(hd hx').deriv]
    have hyR : 0 < rate p Y := div_pos (S_pos p hY') hY'
    refine add_pos_of_pos_of_nonneg ?_ (by positivity)
    rcases he.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_div hx').mpr h))
        (sub_neg.mpr ((mul_lt_mul_left_of_neg hq').mp (rate_order hx' h hq hq'.ne)))
    · exact mul_pos (sub_pos.mpr ((div_lt_one hx').mpr h))
        (sub_pos.mpr ((mul_lt_mul_left_of_neg hq').mp (rate_order hY' h hq hq'.ne)))
  unfold f at h
  rw [mirror_eq hl (hY'.trans hn) hYY] at h
  linarith only [h]

def bary (p : Params) (l n : ℝ) := (n*J p n-l*J p l)/(J p n-J p l)
def probe (p : Params) (l n : ℝ) :=
  p.A + (J p n-J p l)/(J p n/(n-p.A)+J p l/(p.A-l))

theorem probe_spec {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n) (hJ : J p l < J p n) :
    p.A < probe p l n ∧ probe p l n < n ∧ n < bary p l n ∧
      probe p l n * (bary p l n+p.A-(l+n)) = p.A*bary p l n-l*n := by
  have hN := sub_pos.mpr hAn
  have hL := sub_pos.mpr hlA
  have hd := sub_pos.mpr hJ
  have hJl := J_pos p hl
  have hJn := hJl.trans hJ
  have he : 0 < J p n/(n-p.A)+J p l/(p.A-l) := by positivity
  refine ⟨lt_add_of_pos_right _ (div_pos hd he), ?_, ?_, ?_⟩
  · have h : (J p n-J p l)/(J p n/(n-p.A)+J p l/(p.A-l)) < n-p.A := by
      rw [div_lt_iff₀ he, mul_add, mul_div_cancel₀ _ hN.ne']
      linarith [mul_pos hN (div_pos hJl hL)]
    unfold probe
    linarith
  · rw [bary, lt_div_iff₀ hd]
    linarith only [mul_lt_mul_of_pos_right (hlA.trans hAn) hJl]
  · unfold probe bary
    field_simp
    ring

private theorem parametrize (hp : p.saddleRange) (hq : -(1/2) < p.q) (hk : 0 < p.k)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) (hJ : J p l < J p n) :
    ∃ z L M, z ≠ 0 ∧ 0 < Certificate.target (p.k/p.q) z L M ∧
      p.A*(M+p.k/p.q*z) = p.k/p.q*z*(1+L) ∧
      bary p l n*(1-z) = z + Certificate.K (p.k/p.q) z L M - 1 ∧
      l+n = ((p.k/p.q+2)*M - p.k/p.q)*L ∧ l*n = p.k/p.q*z*L := by
  have hln := hlA.trans hAn
  have hn := hl.trans hln
  have hq' := hp.2.2.1
  have hq₁ : -1 < p.q := by linarith
  have hq₂ : 0 < 1+p.q := by linarith
  let Y := Real.sqrt (l*n)
  have hY : 0 < Y := Real.sqrt_pos.mpr (mul_pos hl hn)
  have hYY : Y^2 = l*n := Real.sq_sqrt (mul_pos hl hn).le
  have hlY : l < Y := by nlinarith only [hYY,hY,hl,mul_lt_mul_of_pos_left hln hl]
  have hYn : Y < n := by nlinarith only [hYY,hY,hn,mul_lt_mul_of_pos_right hln hn]
  let a := mass p n-mass p l
  let b := moment p n-moment p l
  let c := moment' p n-moment' p l
  have ha : 0 < a := sub_pos.mpr (div_lt_div_of_pos_right
    (Real.rpow_lt_rpow hl.le hln hk) hk)
  obtain ⟨hc, hbc, _⟩ := moment_bounds hl hln hq₁ hq'
  change 0 < c at hc
  have hb : 0 < b := (mul_pos hl hc).trans hbc
  let m := p.k/p.q
  let L := a/b
  let M := l*n*c/a
  let z := l*n*b/(a*m)
  have hm : m ≠ 0 := div_ne_zero hk.ne' hq'
  have hL : 0 < L := div_pos ha hb
  have hM : 0 < M := div_pos (mul_pos (mul_pos hl hn) hc) ha
  have hz : z ≠ 0 := by unfold z; positivity
  have hT : l*n = m*z*L := by unfold z L; field_simp
  have hs' : p.q*(l+n)*b = (1+p.q)*l*n*c-p.k*a := by
    unfold b c a moment moment' mass
    field_simp
    ring
  have hS : l+n = ((m+2)*M-m)*L := by
    unfold m M L; field_simp
    unfold Params.k at hs' ⊢
    linarith only [hs']
  have hK : Certificate.K m z L M = (1+l)*(1+n) := by
    unfold Certificate.K
    rw [← hS, ← hT]
    ring
  have hA' : p.A*(b+c) = a+b := by
    rw [height_eq p hq₁.ne'] at he
    have hh : p.A*(b+c) - (a+b) = F p n - F p l := by
      unfold F K a b c mass moment moment'
      field_simp
      ring
    linarith only [hh,he]
  have hA : p.A*(M+m*z) = m*z*(1+L) := by
    unfold M L z
    field_simp
    linarith only [hA']
  have hJ' : (1+l)*(1+n)*(J p n-J p l) = p.k*a*(1-z) := by
    have hu : p.k*a*(1-z) = p.k*a-p.q*l*n*b := by
      unfold z m; field_simp
    rw [hu]
    unfold J a b mass moment
    field_simp
    ring
  have hz' : z < 1 := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (mul_pos hk ha).le
    rw [← hJ']
    exact mul_pos (by positivity) (sub_pos.mpr hJ)
  have hB : bary p l n*(1-z) = z + Certificate.K m z L M - 1 := by
    have hd := sub_pos.mpr hJ
    have hU : (bary p l n + 1)*(J p n-J p l) = p.k*a := by
      unfold bary; field_simp
      unfold a mass J; field_simp; ring
    rw [hK]
    apply mul_right_cancel₀ hd.ne'
    linear_combination (1-z)*hU - hJ'
  refine ⟨z,L,M,hz,?_,hA,hB,hS,hT⟩
  have hu := mass_compare hk.ne' hq₁ hq' hl hlY hYn hYY
  change p.q*a < p.q*(l*n*c) at hu
  rcases hq'.lt_or_gt with h | h
  · have hm' : m < -3 := by
      unfold m
      rw [div_lt_iff_of_neg h, Params.k]
      linarith
    have hnz : z < 0 := div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ha (by linarith))
    have hM' : M < 1 := (div_lt_one ha).mpr ((mul_lt_mul_left_of_neg h).mp hu)
    apply Certificate.negative hm' hnz _ hM hM'
    have hyL : Y < L := (lt_div_iff₀ hb).mpr (mean_compare hk.ne' hq₁ h hl hlY hYn hYY)
    have hlt : m*z*L < L*L := by rw [← hT, ← hYY]; nlinarith only [hY,hL,hyL]
    exact (lt_of_mul_lt_mul_right hlt hL.le).le
  · have hm' : 0 < m := div_pos hk h
    have hpz : 0 < z := div_pos (by positivity) (mul_pos ha hm')
    have hM' : 1 < M := (one_lt_div ha).mpr (lt_of_mul_lt_mul_left hu h.le)
    exact Certificate.positive hm' hpz hz' hL hM'

/-- Equation (7.9) at the intermediate position. -/
theorem shell (hp : p.saddleRange) (hq : -(1/2) < p.q) (hk : 0 < p.k)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) (hJ : J p l < J p n) :
    0 < scale p*(bary p l n - probe p l n) + p.γ * F p (probe p l n) / J p (probe p l n) := by
  obtain ⟨z,L,M,hz,hpos,hA,hb,hS,hT⟩ := parametrize hp hq hk hl hlA hAn he hJ
  obtain ⟨hAx,hxn,hnb,hxe⟩ := probe_spec hl hlA hAn hJ
  have hx := hp.1.trans hAx
  let x := probe p l n
  let b := bary p l n
  let m := p.k/p.q
  have hq' := hp.2.2.1
  have hm : m ≠ 0 := div_ne_zero hk.ne' hq'
  have hh := Certificate.rational hm hz (hxn.trans hnb) hpos hA hb (by rwa [← hS, ← hT])
  have ht : p.t ≠ 0 := inv_ne_zero hp.2.2.2
  have hscale : 0 < scale p := by unfold scale; positivity
  change 0 < x at hx
  have hs := S_pos p hx
  have hq₂ : 0 < 1+p.q := by linarith
  have hi : scale p*(b-x) + p.γ*F p x/J p x = scale p*p.q^2/x^2 *
      ((b-x)*(m+1)^2*x^2 - 4*(1+x)*((m+2)*x^2+m*(m+2)*(p.A-1)*x+p.A*m)) := by
    unfold scale Params.γ F K J m
    field_simp
    unfold Params.k
    ring
  rw [hi]
  exact mul_pos (by positivity) (sub_pos.mpr hh)

def offset (p : Params) := p.β+p.α-p.θ
def residue (p : Params) := (1+p.A)*p.α
def corrected (p : Params) (y : ℝ) := offset p-p.θ*y+residue p/(y-p.A)

theorem force_corrected (hp : p.saddleRange) (hq : -1 < p.q) {y : ℝ}
    (hy : 0 < y) (hne : y ≠ p.A) :
    W p y = J p y * corrected p y - p.γ * F p y := by
  rw [force_regular p hp.1 hp.2.1 hp.2.2.1 (by linarith) hp.2.2.2 hy hne]
  unfold J corrected offset residue pole
  field_simp
  ring

theorem mean_force (hp : p.saddleRange) (hq : -(1/2) < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0)
    {l n : ℝ} (hl : 0 < l) (hlA : l < p.A) (hAn : p.A < n)
    (he : height p l = height p n) (hJ : J p l < J p n)
    (hw : 0 ≤ W p (probe p l n)) : W p l < W p n := by
  let x := probe p l n
  let b := bary p l n
  obtain ⟨hAx,hxn,hnb,_⟩ := probe_spec hl hlA hAn hJ
  have hx := hp.1.trans hAx
  have hn := hp.1.trans hAn
  have hq' : -1 < p.q := by linarith
  have hh := shell hp hq hk hl hlA hAn he hJ
  have hb : 0 < corrected p x - p.θ*(b-x) := by
    rw [force_corrected hp hq' hx hAx.ne'] at hw
    have hu : p.γ * F p x / J p x ≤ corrected p x :=
      (div_le_iff₀ (J_pos p hx)).mpr (by linarith only [hw])
    have hv := mul_lt_mul_of_pos_right (scale_bounds hp hk hc).2 (sub_pos.mpr (hxn.trans hnb))
    linarith only [hu,hv,hh]
  have hd := sub_pos.mpr hJ
  have h₁ := (sub_pos.mpr hAn).ne'
  have h₂ := (sub_neg.mpr hlA).ne
  have hi : (J p n-J p l)/(x-p.A) = J p n/(n-p.A)-J p l/(l-p.A) := by
    unfold x probe
    rw [add_sub_cancel_left, div_div_eq_mul_div, mul_div_cancel_left₀ _ hd.ne',
      show p.A-l = -(l-p.A) by ring, div_neg]
    ring
  have hb' : (J p n-J p l)*b = n*J p n-l*J p l := mul_div_cancel₀ _ hd.ne'
  have hv : F p l = F p n := by
    rw [height_eq p hq'.ne'] at he
    linarith only [he]
  apply sub_pos.mp
  rw [force_corrected hp hq' hl hlA.ne, force_corrected hp hq' hn hAn.ne', hv,
    show J p n*corrected p n - p.γ*F p n - (J p l*corrected p l - p.γ*F p n) =
      (J p n-J p l)*(corrected p x - p.θ*(b-x)) by
        unfold corrected; linear_combination p.θ*hb' - residue p*hi]
  exact mul_pos hd hb

theorem positive_probe (hp : p.saddleRange) (ha : 0 < p.α) (z : Flights p)
    {t x : ℝ} (ht : t ∈ Ioc 0 z.e.h) (hAx : p.A < x) (hxn : x ≤ z.n t) : 0 < W p x := by
  obtain ⟨hn,he⟩ := z.right t ht
  have hx := hp.1.trans hAx
  have hu := height_mono p hp
  have hh : height p x ∈ Ioc 0 z.e.h :=
    ⟨height_pos p hp hx hAx.ne', (hu.monotoneOn hAx.le hn.le hxn).trans (he.le.trans ht.2)⟩
  obtain ⟨hr,he'⟩ := z.right _ hh
  have hw := z.restoring ha _ hh
  rwa [hu.injOn hr.le hAx.le he'] at hw

/-- A positive residue forces the J weight to decrease at some paired height. -/
theorem sink_pair (hp : p.saddleRange) (hq : -(1/2) < p.q) (hk : 0 < p.k)
    (hc : 1+4*p.k*p.C < 0) (ha : 0 < p.α) (z : Flights p) :
    ∃ l n, 0 < l ∧ l < p.A ∧ p.A < n ∧
      height p l = height p n ∧ W p l = W p n ∧ J p n ≤ J p l := by
  obtain ⟨t,ht,he⟩ := z.common.equal_force
  have ht' : t ∈ Ioc 0 z.e.h := ⟨ht.1,ht.2.le.trans (min_le_left _ _)⟩
  obtain ⟨hl,hlA,hlh⟩ := z.left _ ⟨ht.1,ht.2.le.trans (min_le_right _ _)⟩
  obtain ⟨hAn,hnh⟩ := z.right _ ht'
  change W p (z.n t) = W p (z.l t) at he
  refine ⟨z.l t,z.n t,hl,hlA,hAn,hlh.trans hnh.symm,he.symm,?_⟩
  by_contra! hJ
  obtain ⟨hAx,hxn,_⟩ := probe_spec hl hlA hAn hJ
  exact he.symm.not_lt (mean_force hp hq hk hc hl hlA hAn (hlh.trans hnh.symm) hJ
    (positive_probe hp ha z ht' hAx hxn.le).le)

theorem sink_impossible (h : p.oneDirection) (hq : -(1/2) < p.q)
    (hq' : p.q < 0) (z : Flights p) : p.α ≤ 0 := by
  by_contra! ha
  have hk : 0 < p.k := by unfold Params.k; linarith
  obtain ⟨l,n,hl,hlA,hAn,_,_,hJ⟩ :=
    sink_pair (p.saddleRange_of_cases (.inr h)) hq hk h.2.2.2 ha z
  exact hJ.not_gt (J_mono p hq' hl (hlA.trans hAn))

/-- The full negative and high-index ranges of Lemma 7.3. -/
theorem nest_oneDirection (h : p.oneDirection) {m : Plane} (hr : RegularNest p m) :
    (p.field.nest m).Subsingleton := by
  rcases h.2.1 with hq | hq
  · rcases h.2.2.1.lt_or_gt with hq' | hq'
    · exact nest_unique p h (.inl hq') hr
    exact hr.of_duration (.inr (fun z => negative_duration h hq' hq (sink_impossible h hq' hq z) z))
  · exact nest_unique p h (.inr hq) hr

end
end FourCycles.One
