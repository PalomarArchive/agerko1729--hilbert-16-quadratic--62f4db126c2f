module

public import FourCycles.WaveLast

@[expose] public section

/-!
# A necessary pair for failure of strict speed order (Lemma 11.1)

The force can have a pole at zero. The potential comparison is
stated for arbitrary continuous primitives based there.
-/
noncomputable section
open Set
namespace FourCycles.Response.Order.Wave
variable {r l ν γ : ℝ} (p q : Wave r)

structure Curved (γ : ℝ) : Prop where
  pos : 0 ≤ γ
  quarter : γ ≤ 1/4
  mono : MonotoneOn q.S (Ioc 0 (q.U 0))
  cap : ∀ u ∈ Ioc 0 (q.U 0), q.S u ≤ γ
  lhs : ∀ u ∈ Ioc 0 (p.U 0), DifferentiableAt ℝ p.S u
  rhs : ∀ u ∈ Ioc 0 (q.U 0), DifferentiableAt ℝ q.S u
  falls : ∀ u ∈ Ioc 0 (p.U 0), 0 < p.W u → p.S u ∈ Icc 0 γ → deriv p.S u < 0

structure Bad (i j μ : ℝ) : Prop where
  left : i ∈ Ioc 0 (p.U 0)
  right : j ∈ Ioc 0 (q.U 0)
  pos : 0 < μ
  one : μ < 1
  force : p.W i = μ*q.W j
  eqn : p.S i = q.S j
  slope : p.S i < 0
  curvature : deriv q.S j ≤ μ*deriv p.S i
  height : μ*j < i
  potential : ∀ K L, p.Primitive K → q.Primitive L → μ^2*L j < K i

variable {p q}

theorem Last.bad_cross (h : p.Last q l ν) (hc : p.Curved q γ) :
    ∃ u, 0 < u ∧ p.U l+u ≤ p.U 0 ∧ q.U l+u/ν ≤ q.U 0 ∧
      p.W (p.U l+u) = ν*q.W (q.U l+u/ν) ∧ q.S (q.U l+u/ν) ≤ p.S (p.U l+u) := by
  let I : Cut (r := r) := ⟨l,h.mem,1,one_pos⟩
  let E : Cut (r := r) := ⟨l,h.mem,ν,h.nu⟩
  have hm : (I.flight p).Match (E.flight q) := by
    obtain ⟨ha,hb⟩ := q.match_speed p (Ioo_subset_Ioc_self h.mem) h.join h.scale
    constructor
    · rw [Cut.p_start,Cut.p_start]; simpa only [E,I,one_mul] using ha
    · rw [Cut.n_start,Cut.n_start]; simpa only [E,I,one_mul] using hb
  by_contra! hn
  have hcross : Excursion.Crossings (I.flight p) (E.flight q) := by
    refine ⟨fun _ ht => (I.fd (Ioc_subset_Icc_self ht)).differentiableAt,
      fun _ ht => (E.fd (Ioc_subset_Icc_self ht)).differentiableAt,?_⟩
    intro x hx he
    have hi : x ∈ Icc 0 (I.h p) := ⟨hx.1.le,hx.2.trans (min_le_left _ _)⟩
    have hr : x ∈ Icc 0 (E.h q) := ⟨hx.1.le,hx.2.trans (min_le_right _ _)⟩
    rw [(I.fd hi).deriv,(E.fd hr).deriv]
    have ht := (I.inside hi).2
    simp only [Cut.force,Cut.x,I,E,one_mul,div_one] at he ht ⊢
    exact hn x hx.1 ht (E.inside hr).2 he
  have ht := hcross.duration hm (by
    intro x hx he y hy
    have h₁ : x ∈ Icc 0 (I.h p) := ⟨hx.1.le,hx.2.le.trans (min_le_left _ _)⟩
    have h₂ : x ∈ Icc 0 (E.h q) := ⟨hx.1.le,hx.2.le.trans (min_le_right _ _)⟩
    have h₃ : y ∈ Icc 0 (I.h p) := ⟨(hx.1.trans hy.1).le,hy.2⟩
    have hv := hcross.crossing x (Ioo_subset_Ioc_self hx) he
    rw [(I.fd h₁).deriv,(E.fd h₂).deriv] at hv
    rw [(I.fd h₃).deriv]
    have hx' : p.U l ≤ I.x p x := by simp only [Cut.x,I,div_one]; linarith [hx.1]
    have hsub : Icc (I.x p x) (I.x p y) ⊆ Ioc 0 (p.U 0) := fun _ h' =>
      ⟨(I.inside h₁).1.trans_le h'.1,h'.2.trans (I.inside h₃).2⟩
    refine le_trans ?_ hc.quarter
    refine (falls_below ((I.mono p) hy.1) (fun t ht => (hc.lhs t (hsub ht)).hasDerivAt) ?_
      (hv.le.trans (hc.cap _ (E.inside h₂)))).le
    intro t hh he
    exact hc.falls _ (hsub hh) (h.positive_after ⟨hx'.trans hh.1,(hsub hh).2⟩)
      (he.symm ▸ (show γ ∈ Icc 0 γ from ⟨hc.pos,le_rfl⟩)))
  rw [I.duration,E.duration] at ht
  exact lt_irrefl l ht

variable {K L : ℝ → ℝ} {a b μ : ℝ}

theorem Primitive.scaled_cont (h : q.Primitive L) (hμ : 0 ≤ μ) (hb : b/μ ≤ q.U 0) :
    ContinuousOn (fun x => μ^2*L (x/μ)) (Icc 0 b) := by
  exact continuousOn_const.mul (h.cont.comp (continuousOn_id.div_const _)
    (fun x hx => ⟨div_nonneg hx.1 hμ,(div_le_div_of_nonneg_right hx.2 hμ).trans hb⟩))

theorem Primitive.scaled_deriv (h : q.Primitive L) (hμ : 0 < μ) (hb : b/μ ≤ q.U 0)
    {x : ℝ} (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun x => μ^2*L (x/μ)) (μ*q.W (x/μ)) x := by
  have hh : x/μ ∈ Ioo 0 (q.U 0) := ⟨div_pos hx.1 hμ,(div_lt_div_of_pos_right hx.2 hμ).trans_le hb⟩
  apply (((h.diff _ hh).comp x ((hasDerivAt_id x).div_const μ)).const_mul (μ^2)).congr_deriv
  field_simp

theorem Primitive.scaled_order (h : q.Primitive L) (hμ : 0 < μ) (hν : 0 < ν)
    (hb : 0 ≤ b) (hμ' : b/μ ≤ q.U 0) (hν' : b/ν ≤ q.U 0)
    (hd : ∀ x ∈ Ioo 0 b, μ*q.W (x/μ) ≤ ν*q.W (x/ν)) : μ^2*L (b/μ) ≤ ν^2*L (b/ν) := by
  let f := fun x => ν^2*L (x/ν)-μ^2*L (x/μ)
  have hf {x : ℝ} (hx : x ∈ Ioo 0 b) : HasDerivAt f (ν*q.W (x/ν)-μ*q.W (x/μ)) x :=
    (h.scaled_deriv hν hν' hx).sub (h.scaled_deriv hμ hμ' hx)
  have hh : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((h.scaled_cont hν.le hν').sub (h.scaled_cont hμ.le hμ'))
    · rw [interior_Icc]; exact fun _ hx => (hf hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv f x
    rw [(hf hx).deriv,sub_nonneg]
    exact hd _ hx
  have ht := hh (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  simpa only [f,zero_div,h.zero,mul_zero,sub_self,sub_nonneg] using ht

theorem Last.potential_extend (h : p.Last q l ν) (hc : p.Curved q γ)
    (hK : p.Primitive K) (hL : q.Primitive L) (hμ : 0 < μ) (hν : μ ≤ ν)
    (ha : a = ν*q.U l) (hb : a < b) (hl : p.U l-a+b ≤ p.U 0) (hr : b/μ ≤ q.U 0)
    (hs : q.S (b/μ) < 0) (he : ∀ x ∈ Icc a b, μ*q.W (x/μ) ≤ p.W (p.U l-a+x)) :
    μ^2*L (b/μ) < K (p.U l-a+b) := by
  have ha' : 0 < a := ha.symm ▸ mul_pos h.nu (q.Umem h.mem).1
  have hn : a/ν = q.U l := by rw [ha,mul_div_cancel_left₀ _ h.nu.ne']
  have hqa : a/μ ≤ q.U 0 := (div_le_div_of_nonneg_right hb.le hμ.le).trans hr
  have hqb : b/μ ∈ Ioc 0 (q.U 0) := ⟨div_pos (ha'.trans hb) hμ,hr⟩
  have hdec : StrictAntiOn q.W (Ioc 0 (b/μ)) := by
    have hsub : Ioc 0 (b/μ) ⊆ Ioc 0 (q.U 0) := Ioc_subset_Ioc_right hr
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun x hx => (q.slope _ (hsub hx)).continuousAt.continuousWithinAt)
    intro x hx
    have hx' := interior_subset hx
    rw [(q.slope _ (hsub hx')).deriv]
    exact (hc.mono (hsub hx') hqb hx'.2).trans_lt hs
  have hbefore : μ^2*L (a/μ) < K (p.U l) := by
    have hle : μ^2*L (a/μ) ≤ ν^2*L (a/ν) := by
      refine hL.scaled_order hμ h.nu ha'.le hqa (hn.symm ▸ (q.Umem h.mem).2.le) ?_
      intro x hx
      have ht := div_le_div_of_nonneg_left hx.1.le hμ hν
      have hv : x/μ ∈ Ioc 0 (b/μ) := ⟨div_pos hx.1 hμ,div_le_div_of_nonneg_right (hx.2.trans hb).le hμ.le⟩
      exact mul_le_mul hν (hdec.antitoneOn ⟨div_pos hx.1 h.nu,ht.trans hv.2⟩ hv ht)
        (h.positive _ ⟨hv.1,hv.2.trans hr⟩).le h.nu.le
    rw [hn] at hle
    exact hle.trans_lt (h.potential hK hL)
  let f := fun x => K (p.U l-a+x)-μ^2*L (x/μ)
  have hp := (p.Umem h.mem).1
  have hd {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt f (p.W (p.U l-a+x)-μ*q.W (x/μ)) x := by
    have hx' : p.U l-a+x ∈ Ioo 0 (p.U 0) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hh := (hK.diff _ hx').comp x ((hasDerivAt_id x).const_add (p.U l-a))
    rw [mul_one] at hh
    exact hh.sub (hL.scaled_deriv hμ hr ⟨ha'.trans hx.1,hx.2⟩)
  have hmono : MonotoneOn f (Icc a b) := by
    have hm : MapsTo (fun x => p.U l-a+x) (Icc a b) (Icc 0 (p.U 0)) :=
      fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((hK.cont.comp (continuousOn_const.add continuousOn_id) hm).sub
        ((hL.scaled_cont hμ.le hr).mono (Icc_subset_Icc_left ha'.le)))
    · rw [interior_Icc]; exact fun _ hx => (hd hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv f x
    rw [(hd hx).deriv,sub_nonneg]
    exact he _ (Ioo_subset_Icc_self hx)
  have ht := hmono (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb.le
  simp only [f,sub_add_cancel] at ht
  linarith only [hbefore,ht]

theorem Last.bad (h : p.Last q l ν) (hc : p.Curved q γ) : ∃ i j μ, p.Bad q i j μ := by
  obtain ⟨u,hu,hp,hq,hW,hS⟩ := h.bad_cross hc
  let a := ν*q.U l
  let b := a+u
  let d := p.U l-a
  have ha : 0 < a := mul_pos h.nu (q.Umem h.mem).1
  have hab : a < b := lt_add_of_pos_right _ hu
  have hd : 0 < d := h.offset
  have hν := h.nu
  have hia : d+a=p.U l := sub_add_cancel _ _
  have hib : d+b=p.U l+u := by unfold d b;ring
  have hja : a/ν=q.U l := mul_div_cancel_left₀ _ hν.ne'
  have hjb : b/ν=q.U l+u/ν := by rw [show b=a+u from rfl,add_div,hja]
  have hi {x : ℝ} (hx : x ∈ Icc a b) : d+x ∈ Ioc 0 (p.U 0) :=
    ⟨add_pos hd (ha.trans_le hx.1),by linarith only [hx.2,hib,hp]⟩
  have hj {x : ℝ} (hx : x ∈ Icc a b) : x/ν ∈ Ioc 0 (q.U 0) :=
    ⟨div_pos (ha.trans_le hx.1) hν,(div_le_div_of_nonneg_right hx.2 hν.le).trans (hjb.trans_le hq)⟩
  let X := fun x => p.W (d+x)
  let Y := fun x => ν*q.W (x/ν)
  let U := fun x => p.S (d+x)
  let V := fun x => q.S (x/ν)
  let I := fun x => deriv p.S (d+x)
  let J := fun x => deriv q.S (x/ν)/ν
  have hX (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt X (U x) x := by
    apply ((p.slope _ (hi hx)).comp x ((hasDerivAt_id x).const_add d)).congr_deriv
    exact mul_one _
  have hY (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt Y (V x) x := by
    apply (((q.slope _ (hj hx)).comp x ((hasDerivAt_id x).div_const ν)).const_mul ν).congr_deriv
    unfold V
    field_simp
  have hU (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt U (I x) x := by
    apply ((hc.lhs _ (hi hx)).hasDerivAt.comp x ((hasDerivAt_id x).const_add d)).congr_deriv
    exact mul_one _
  have hV (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt V (J x) x := by
    apply ((hc.rhs _ (hj hx)).hasDerivAt.comp x ((hasDerivAt_id x).div_const ν)).congr_deriv
    unfold J
    ring
  have hst : Y a ≤ X a := by unfold Y X; rw [hia,hja];exact h.force
  have hend : X b = Y b := by unfold X Y;rw [hib,hjb,hW]
  have hder : V b ≤ U b := by unfold V U;rw [hib,hjb];exact hS
  have hb := hj (right_mem_Icc.mpr hab.le)
  have hm : MonotoneOn V (Icc a b) :=
    fun _ hx _ hy hxy => hc.mono (hj hx) (hj hy) (div_le_div_of_nonneg_right hxy hν.le)
  obtain ⟨k,t,hk,ht,hbnd,hw,hs,hneg,hcurv,hge⟩ :=
    second_dilation ha hab hX hY hU hV hst hend hder (mul_pos hν (h.positive _ hb))
      hm hc.pos (hc.cap _ hb) (fun x hx h' => hc.falls _ (hi hx)
        (h.positive_after ⟨by linarith only [hia,hx.1],(hi hx).2⟩) h')
  have hk' := zero_lt_one.trans_le hk
  have htk := le_mul_of_one_le_left (ha.trans ht).le hk
  have hi' := hi ⟨ht.le,htk.trans hbnd⟩
  let μ := ν/k
  have hμ : 0 < μ := div_pos hν hk'
  have hμ' : μ ≤ ν := (div_le_iff₀ hk').mpr (le_mul_of_one_le_right hν.le hk)
  have he (x : ℝ) : k*x/ν = x/μ := by unfold μ;field_simp
  have hj' := hj ⟨ht.le.trans htk,hbnd⟩
  rw [he] at hj'
  unfold X Y at hw hge
  unfold V U at hs
  unfold I J at hcurv
  rw [he] at hw hs hcurv
  refine ⟨d+t,t/μ,μ,hi',hj',hμ,hμ'.trans_lt h.nu_lt,?_,hs.symm,hneg,?_,?_,?_⟩
  · rw [show μ*q.W (t/μ)=(ν*q.W (t/μ))/k by unfold μ;ring,hw,mul_div_cancel_left₀ _ hk'.ne']
  · rw [show μ*deriv p.S (d+t)=(ν*deriv p.S (d+t))/k by unfold μ;ring,le_div_iff₀ hk']
    have hh := mul_le_mul_of_nonneg_left hcurv hν.le
    field_simp at hh
    linarith only [hh]
  · rw [mul_div_cancel₀ _ hμ.ne']
    linarith
  intro K L hK hL
  refine h.potential_extend hc hK hL hμ hμ' rfl ht hi'.2 hj'.2 (hs.trans_lt hneg) ?_
  intro x hx
  have he' := hge x hx
  rw [he] at he'
  rw [show μ*q.W (x/μ)=(ν*q.W (x/μ))/k by unfold μ;ring,div_le_iff₀ hk']
  exact he'.trans_eq (mul_comm _ _)

theorem Joined.order (h : p.Joined q) (hc : p.Curved q γ)
    (hb : ∀ i j μ, ¬p.Bad q i j μ) : ∀ t ∈ Ioo 0 r, p.z t < q.z t := by
  intro t ht
  by_contra! hh
  obtain ⟨l,ν,hl⟩ := h.last ht hh
  obtain ⟨i,j,μ,hpair⟩ := hl.bad hc
  exact hb _ _ _ hpair

end FourCycles.Response.Order.Wave
