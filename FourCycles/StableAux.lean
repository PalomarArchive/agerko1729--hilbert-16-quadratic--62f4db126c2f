module

public import FourCycles.WaveLast
public import FourCycles.ResponseBounds

@[expose] public section

/-! # Removing the pole from the cooperative comparison (§9)

Time increases from the turn. Although the original force may be
singular at the section, the regular companions extend continuously.
Only the sign of the right regular force is assumed.
-/

namespace FourCycles.Response.Order.Wave
open Set Filter
open scoped Topology
noncomputable section
variable {r t l ν : ℝ} (p : Wave r) (f : ℝ → ℝ)

def factor (t : ℝ) := (p.p t+p.n t)/(4*(p.p t*p.n t))
def sigmaAux (t : ℝ) := f (p.U t)*p.factor t
def aux (t : ℝ) := -p.sigmaAux f t-j (p.z t)
def err (t : ℝ) :=
  ((1+3*p.z t^2)*p.sigmaAux f t+2*(p.z t*u (p.z t))*(1-p.z t^2))*(p.σ t-p.sigmaAux f t)

theorem factor_pos (ht : t ∈ Ioc 0 r) : 0 < p.factor t := by
  have := p.ppos ht
  have := (p.speeds t ht).1
  unfold factor;positivity

theorem sigma_factor (ht : t ∈ Ioo 0 r) : p.σ t = p.W (p.U t)*p.factor t := by
  rw [p.companion _ ht,factor,mul_div_assoc]

theorem aux_c (hl : l ∈ Ioo 0 r) (hf : ContinuousOn f (Icc 0 (p.U 0))) :
    ContinuousOn (p.aux f) (Icc l r) := by
  have hsub : Icc l r ⊆ Icc 0 r := Icc_subset_Icc_left hl.1.le
  have hsub' : Icc l r ⊆ Ioc 0 r := fun _ h => ⟨hl.1.trans_le h.1,h.2⟩
  have hzero : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,(hl.1.trans hl.2).le⟩
  have he : MapsTo p.U (Icc l r) (Icc 0 (p.U 0)) := fun t h =>
    ⟨p.zero.symm.trans_le (p.falling.antitoneOn (hsub h) ⟨hzero.2,le_rfl⟩ h.2),
      p.falling.antitoneOn hzero (hsub h) (hsub h).1⟩
  have hp := p.pc.mono hsub
  have hn := p.nc.mono hsub
  have hv : ContinuousOn p.factor (Icc l r) := (hp.add hn).div
    (continuousOn_const.mul (hp.mul hn)) (fun t h => by
      have h₁ := p.ppos (hsub' h)
      have h₂ := (p.speeds _ (hsub' h)).1
      exact ne_of_gt (show 0 < 4*(p.p t*p.n t) by positivity))
  exact ((hf.comp (p.Uc.mono hsub) he).mul hv).neg.sub (fun t h =>
    (jd (p.zmem _ (hsub' h)).1).continuousAt.comp_continuousWithinAt ((p.zc.mono hsub) _ h))

theorem factor_d (ht : t ∈ Ioo 0 r) :
    HasDerivAt p.factor (p.factor t*(p.z t-(1+3*p.z t^2)*p.σ t)) t := by
  have hp := p.ppos (Ioo_subset_Ioc_self ht)
  have hn := (p.speeds t (Ioo_subset_Ioc_self ht)).1
  have hv := p.pd _ ht
  have hw := p.nd _ ht
  apply ((hv.add hw).div ((hv.mul hw).const_mul 4) (by positivity : 4*(p.p t*p.n t) ≠ 0)).congr_deriv
  rw [p.ratio _ (Ioo_subset_Ioc_self ht),p.sigma_factor ht]
  simp only [Pi.add_apply,Pi.mul_apply,factor]
  field_simp;ring

theorem aux_d (ht : t ∈ Ioo 0 r) (hf : DifferentiableAt ℝ f (p.U t)) :
    HasDerivAt (p.aux f)
      (M (p.z t) (p.aux f t)+deriv f (p.U t)/4+p.err f t) t := by
  have hp := p.ppos (Ioo_subset_Ioc_self ht)
  have hn := (p.speeds t (Ioo_subset_Ioc_self ht)).1
  have hz := p.zmem _ (Ioo_subset_Ioc_self ht)
  have hd : HasDerivAt (p.sigmaAux f)
      (-deriv f (p.U t)/4+p.sigmaAux f t*(p.z t-(1+3*p.z t^2)*p.σ t)) t := by
    apply ((hf.hasDerivAt.comp t (p.Ud _ ht)).mul (p.factor_d ht)).congr_deriv
    simp only [sigmaAux,factor,Function.comp_apply]
    field_simp
  apply (hd.neg.sub ((jd hz.1).comp t (p.zd _ ht))).congr_deriv
  unfold err M F V aux
  ring

theorem coeff_pos (ht : t ∈ Ioo 0 r) (he : 0 ≤ p.sigmaAux f t) :
    0 < (1+3*p.z t^2)*p.sigmaAux f t+2*(p.z t*u (p.z t))*(1-p.z t^2) := by
  have hz := p.zmem _ (Ioo_subset_Ioc_self ht)
  have hh := (zu_bounds hz).1
  have hj : 0 < 1-p.z t^2 := by nlinarith [hz.1,hz.2]
  positivity

private theorem cannot_decay {g c : ℝ → ℝ} (hl : l < r)
    (hg : ContinuousOn g (Icc l r)) (hc : ContinuousOn c (Icc l r))
    (hd : ∀ t ∈ Ioo l r, DifferentiableAt ℝ g t)
    (hs : ∀ t ∈ Ioo l r, 0 < g t → c t*g t < deriv g t)
    (hp : 0 < g l) (hr : g r = 0) : False := by
  obtain ⟨a,ha⟩ := isCompact_Icc.bddBelow_image hc
  let f := fun t => Real.exp (-a*t)*g t
  have hf : ContinuousOn f (Icc l r) := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg
  have hm (t : ℝ) (ht : t ∈ Ioo l r) (hv : 0 < f t) : 0 < deriv f t := by
    have h := pos_of_mul_pos_right hv (Real.exp_pos _).le
    have h₁ := (mul_le_mul_of_nonneg_right (ha (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) h.le).trans_lt
      (hs _ ht h)
    have h₂ := (((hasDerivAt_id' t).const_mul (-a)).exp.mul (hd _ ht).hasDerivAt).deriv
    change deriv f t = _ at h₂
    rw [h₂]
    linarith only [mul_lt_mul_of_pos_left h₁ (Real.exp_pos (-a*t))]
  have hpos : 0 < f l := mul_pos (Real.exp_pos _) hp
  have ht : ∀ᶠ t in 𝓝[>] l, 0 < f t := by
    have h := (hf _ (left_mem_Icc.mpr hl.le)).tendsto.eventually (eventually_gt_nhds hpos)
    exact h.filter_mono (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hl) Ioo_subset_Icc_self))
  obtain ⟨u,hu,he⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hl) ht).exists
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.2.le)
    (hf.mono (Icc_subset_Icc_left hu.1.le))
  have hp := he.trans_le (hmax (left_mem_Icc.mpr hu.2.le))
  have hr' : v < r := lt_of_le_of_ne hv.2 (by rintro rfl;simp [f,hr] at hp)
  have ha := hm v ⟨hu.1.trans_le hv.1,hr'⟩ hp
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun t => f t-f v) (by simpa only [deriv_sub_const] using ha) (by simp)
  obtain ⟨t,ht,he⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hr')
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos (sub_pos.mpr ht.1),sign_eq_one_iff,sub_pos] at he
  exact he.not_ge (hmax ⟨hv.1.trans ht.1.le,ht.2.le⟩)

private def coeff (z a b : ℝ) := -(1+3*z^2)*(V z b+V z a)+z-2*z*u z*(1-z^2)

private theorem coeff_d (z a b : ℝ) : M z b-M z a = coeff z a b*(b-a) := by
  unfold M F coeff V
  ring

variable {p f}

theorem Last.regular_sample {q : Wave r} {g : ℝ → ℝ} (h : p.Last q l ν)
    (hf : ContinuousOn f (Icc 0 (p.U 0))) (hg : ContinuousOn g (Icc 0 (q.U 0)))
    (hf' : ∀ t ∈ Ioo 0 (p.U 0), DifferentiableAt ℝ f t ∧ p.W t < f t)
    (hg' : ∀ t ∈ Ioo 0 (q.U 0), DifferentiableAt ℝ g t ∧ 0 ≤ g t ∧ g t < q.W t)
    (he : f 0 = g 0) :
    ∃ t ∈ Ioo l r, deriv g (q.U t) < deriv f (p.U t) := by
  by_contra! hn
  let C := fun t => coeff (q.z t) (p.aux f t) (q.aux g t)
  have ha := p.aux_c f h.mem hf
  have hb := q.aux_c g h.mem hg
  have hs : Ioo l r ⊆ Ioo 0 r := Ioo_subset_Ioo_left h.mem.1.le
  have hc : ContinuousOn C (Icc l r) := by
    intro t ht
    have hmem : t ∈ Ioc 0 r := ⟨h.mem.1.trans_le ht.1,ht.2⟩
    have hpos := (q.zmem _ hmem).1
    have hz := (q.zc.mono (Icc_subset_Icc_left h.mem.1.le)) _ ht
    have hl := hz.log hpos.ne'
    have hi := ha _ ht
    have hj := hb _ ht
    have hd : ContinuousWithinAt (fun x => j (q.z x)) (Icc l r) t :=
      (jd hpos).continuousAt.comp_continuousWithinAt hz
    have he : ContinuousWithinAt (fun x => u (q.z x)) (Icc l r) t :=
      continuousWithinAt_const.sub (hl.div_const _)
    exact (((continuousWithinAt_const.add ((hz.pow 2).const_mul _)).neg.mul
      ((hj.neg.sub hd).add (hi.neg.sub hd))).add hz).sub
      (((hz.const_mul 2).mul he).mul (continuousWithinAt_const.sub (hz.pow 2)))
  have hF (t : ℝ) (ht : t ∈ Ioo 0 r) : p.σ t < p.sigmaAux f t := by
    rw [p.sigma_factor ht]
    exact mul_lt_mul_of_pos_right (hf' _ (p.Umem ht)).2 (p.factor_pos (Ioo_subset_Ioc_self ht))
  have hG (t : ℝ) (ht : t ∈ Ioo 0 r) : 0 ≤ q.sigmaAux g t ∧ q.sigmaAux g t < q.σ t := by
    rw [q.sigma_factor ht]
    have h₁ := q.factor_pos (Ioo_subset_Ioc_self ht)
    have h₂ := (hg' _ (q.Umem ht)).2
    exact ⟨mul_nonneg h₂.1 h₁.le,mul_lt_mul_of_pos_right h₂.2 h₁⟩
  have hd (t : ℝ) (ht : t ∈ Ioo l r) :=
    (q.aux_d g (hs ht) (hg' _ (q.Umem (hs ht))).1).sub
      (p.aux_d f (hs ht) (hf' _ (p.Umem (hs ht))).1)
  apply cannot_decay h.mem.2 (hb.sub ha) hc (fun _ ht => (hd _ ht).differentiableAt)
  · intro t ht hp
    have hv := hs ht
    have hz := Ioo_subset_Ioc_self hv
    have hM := Mmono (p.aux f t) (p.zmem _ hz) (q.zmem _ hz) (h.gap _ ht)
    have hh := jmono (p.zmem _ hz) (q.zmem _ hz) (h.gap _ ht)
    have hg := hG t hv
    have hf : 0 ≤ p.sigmaAux f t := by
      simp only [Pi.sub_apply,aux] at hp
      linarith only [hp,hg.1,hh]
    have hu : p.err f t < 0 :=
      mul_neg_of_pos_of_neg (p.coeff_pos f hv hf) (sub_neg.mpr (hF t hv))
    have hi : 0 < q.err g t :=
      mul_pos (q.coeff_pos g hv hg.1) (sub_pos.mpr hg.2)
    change C t * (q.aux g t - p.aux f t) < deriv (q.aux g - p.aux f) t
    rw [(hd t ht).deriv]
    unfold C
    rw [←coeff_d]
    linarith only [hu,hi,hM,hn _ ht]
  · have hv := p.toCurve.left_order q.toCurve h.mem le_rfl h.join.symm h.gap
    unfold Curve.a at hv
    simp only [Pi.sub_apply,aux]
    linarith only [hv,hF l h.mem,(hG l h.mem).2]
  simp only [Pi.sub_apply,aux,sigmaAux,factor,p.zero,q.zero,he,h.plus,h.minus,h.toJoined.end_eq,sub_self]

/-- The incoming branch requires some force above the critical affine
force. This uses the continuous velocities even at a singular section. -/
theorem above_affine (p : Wave r) (hr : 0 < r) : ∃ t ∈ Ioo 0 (p.U 0), t/4 ≤ p.W t := by
  by_contra! hn
  let f := fun t => p.U t/2-p.n t
  have hc : ContinuousOn f (Icc 0 r) := (p.Uc.div_const _).sub p.nc
  have h₀ : 0 < f 0 := by
    have hh := p.falling (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
    rw [p.zero] at hh
    unfold f;rw [p.n0];linarith
  have hr' : f r < 0 := by unfold f;rw [p.zero];linarith only [(p.speeds r ⟨hr,le_rfl⟩).1]
  have he : ∀ᶠ t in 𝓝[<] r, f t < 0 := ((hc _ (right_mem_Icc.mpr hr.le)).tendsto.eventually
    (eventually_lt_nhds hr')).filter_mono
    (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hr) Ioo_subset_Icc_self))
  obtain ⟨t,ht,hz,hv⟩ := last_zero (f := -f) hc.neg hr
    (he.mono fun _ h => neg_pos.mpr h) (neg_nonpos.mpr h₀.le)
  have hz' : f t = 0 := neg_eq_zero.mp hz
  have hl : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl;exact h₀.ne' hz')
  have ht' : t ∈ Ioo 0 r := ⟨hl,ht.2⟩
  have hp := p.ppos (Ioo_subset_Ioc_self ht')
  have hh := (p.speeds _ (Ioo_subset_Ioc_self ht')).1
  have hi := hn _ (p.Umem ht')
  have hd := (((p.Ud _ ht').div_const 2).sub (p.nd _ ht')).deriv
  have hf : 0 < deriv f t := by
    change deriv f t = _ at hd
    rw [hd]
    unfold f at hz'
    field_simp
    linarith only [mul_pos hp (show 0 < p.n t - 2*p.W (p.U t) by linarith only [hi,hz'])]
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hf hz'
  obtain ⟨s,hs',hpos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ht.2)
    (hs.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos (sub_pos.mpr hs'.1),sign_eq_one_iff] at hpos
  exact (neg_pos.mp (hv _ hs')).not_gt hpos

end
end FourCycles.Response.Order.Wave
