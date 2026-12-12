module

public import FourCycles.CubicOrdinary
public import FourCycles.SlideAffine

@[expose] public section

/-!
# The ordinary comparison with constant exterior slope

The test slope can equal the lower bound on the interior's last
strip. Strict input is needed somewhere on each terminal interval.
-/

noncomputable section
namespace FourCycles.Cubic.Ordinary
open Set Filter Response.Order ModelFlight
open scoped Topology
variable {r t s z γ K d μ ν : ℝ} {p q : Profile r}

def constant (p : Curve r) (μ : ℝ) := ∀ s ∈ Ioo 0 r, p.input s = μ

theorem constant.lt {v w : Curve r} (hv : constant v μ) (hw : constant w ν)
    (h : μ < ν) (ht : t ∈ Ioc 0 r) : v.z t < w.z t :=
  v.strict_forward w le_rfl ht (by simp) (fun s hs => by
    rw [hv s ⟨hs.1,hs.2.trans_le ht.2⟩,hw s ⟨hs.1,hs.2.trans_le ht.2⟩]
    exact h)

theorem constant.le {v w : Curve r} (hv : constant v μ) (hw : constant w ν)
    (h : μ ≤ ν) (ht : t ∈ Ioo 0 r) : v.Below w t :=
  v.forward w le_rfl ht (by simp) (fun s hs => by
    rw [hv s ⟨hs.1,hs.2.trans_lt ht.2⟩,hw s ⟨hs.1,hs.2.trans_lt ht.2⟩]
    exact h)

theorem constant.rev {v w : Varying r} (hv : constant v.toCurve μ) (hw : constant w.toCurve ν)
    (h : μ < ν) (ht : t ∈ Ioc 0 r) : w.T t < v.T t := by
  have hz (x : ℝ) (hx : x ∈ Ioo 0 t) := hv.lt hw h ⟨hx.1,(hx.2.trans_le ht.2).le⟩
  obtain ⟨x,hx,hx'⟩ := exists_between ht.1
  exact ((constant_barrier v hv).compare v w ht (fun x hx => (hz x hx).le)).2
    ⟨x,⟨hx,hx'⟩,hz x ⟨hx,hx'⟩⟩

structure Line (p : Profile r) (μ : ℝ) : Prop where
  cap : μ < 2/9
  fixed : constant p.toCurve μ

def excess (q : Profile r) (μ : ℝ) := ∀ t ∈ Ioo 0 r, ∃ s ∈ Ioo t r, μ < q.input s

theorem Line.above (e : Line p μ) (ht : t ∈ Ioc 0 r) :
    p.z t < zStar t ∧ TStar t < p.T t :=
  Neutral.above p.toVarying (fun s hs => (e.fixed s hs).trans_lt e.cap) ht

theorem Line.below (e : Line p μ) : p.toVarying.low := by
  intro x hx
  exact (e.fixed x hx).le.trans (e.cap.le.trans (by norm_num))

theorem Line.take (e : Line p μ) (ht : t ∈ Ioc 0 r) : Line (p.take ht) μ :=
  ⟨e.cap,fun s hs => e.fixed s ⟨hs.1,hs.2.trans_le ht.2⟩⟩

theorem Line.last (e : Line p μ) (hg : μ ≤ γ) (u : Interior q.toWave γ K d)
    (he : q.z r ≤ p.z r) (hv : excess q μ) (ht : t ∈ Ioo 0 r) (hk : q.U t ≤ K) :
    ¬ p.toCurve.Below q.toCurve t := by
  intro hn
  apply he.not_gt (p.toCurve.strong_forward q.toCurve ht.1.le ⟨ht.2,le_rfl⟩ (fun _ => hn) ?_ ?_)
  · intro s hs
    have hi : s ∈ Ioo 0 r := ⟨ht.1.trans hs.1,hs.2⟩
    exact (e.fixed s hi).le.trans (hg.trans (u.input hi
      ((q.toWave.falling (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hi) hs.1).le.trans hk)))
  obtain ⟨s,hs,h⟩ := hv t ht
  exact ⟨s,hs,((e.fixed s ⟨ht.1.trans hs.1,hs.2⟩).trans_lt h).ne⟩

variable {T : ℝ} {m : Datum t z T}

theorem Line.model_order (e : Line p μ) (hg : μ ≤ γ) (hv : excess q μ)  (u : Interior q.toWave γ K d)
    (he : q.z r ≤ p.z r) (ht : t ∈ Ioc 0 r) (hm : 0 < m.poly.defect) :
    m.wave.NoComponent (q.take ht).toWave := by
  have h := u.region ht hm
  apply h.order_at_floor (μ := γ)
  refine ⟨?_,?_,?_⟩
  · intro s hs hk
    exact u.input ⟨hs.1,hs.2.trans_le ht.2⟩ ((sub_le_sub_iff_right (q.U t)).mp hk)
  · intro s hs hk
    have hi : s ∈ Ioo 0 r := ⟨hs.1,hs.2.trans_le ht.2⟩
    have hk' : q.U s = K := sub_left_inj.mp hk
    change q.input s = γ
    rw [q.value _ hi, hk']
    exact u.level (hk' ▸ (q.toWave.Umem hi).2)
  intro s hs heq ha hk
  by_contra! hn
  have hu := (p.take ht).toCurve.forward m.wave.toCurve le_rfl hs (by simp) (by
    intro x hx
    have hx' : x ∈ Ioo 0 t := ⟨hx.1,hx.2.trans_lt hs.2⟩
    exact ((e.fixed x ⟨hx.1,hx'.2.trans_le ht.2⟩).le.trans hg).trans (hn.trans (h.input_anti hx' hs hx.2)))
  exact e.last hg u he hv ⟨hs.1,hs.2.trans_le ht.2⟩ ((sub_le_sub_iff_right (q.U t)).mp hk)
    ⟨hu.1.trans_eq heq.symm,hu.2.trans ha⟩

theorem Line.order (e : Line p μ) (hg : μ ≤ γ) (u : Interior q.toWave γ K d) :
    p.toWave.NoComponent q.toWave := by
  intro l b hl hb he hz hf
  have ht : l ∈ Ioo 0 r := ⟨hl.1,hl.2.trans_le hb⟩
  obtain ⟨x,hx,hn⟩ := p.toCurve.negative_sample q.toCurve hl hb he hz hf
  have hx' : x ∈ Ioo 0 r := ⟨hl.1.trans hx.1,hx.2.trans_le hb⟩
  rw [e.fixed x hx'] at hn
  have hi : ∀ s ∈ Ioo 0 x, q.input s < μ → ∀ y ∈ Ioo s x, q.input y ≤ μ := by
    intro s hs hs' y hy
    by_contra! h
    exact hn.not_ge ((min_eq_right hg) ▸ u.recovery hs.1 hy.1 (hy.2.trans hx'.2) hs' h x
      ⟨hy.2.le,hx'.2⟩)
  let w := (q.take (Ioo_subset_Ioc_self hx')).toCurve
  let v := (p.take (Ioo_subset_Ioc_self hx')).toCurve
  have hu : v.Upward w := by
    intro s y hs hsy hy h
    change q.input s < p.input s at h
    change q.input y ≤ p.input y
    rw [e.fixed s ⟨hs,(hsy.trans hy).trans hx'.2⟩] at h
    rw [e.fixed y ⟨hs.trans hsy,hy.trans hx'.2⟩]
    exact hi _ ⟨hs,hsy.trans hy⟩ h _ ⟨hsy,hy⟩
  have hp : ∀ t ∈ Ioo 0 l, p.z t ≤ q.z t :=
    fun t h => v.before_switch w hu ⟨hl.1,hx.1.le⟩ he.ge _ (Ioo_subset_Ioc_self h)
  by_cases hc : ∃ s ∈ Ioo 0 l, q.input s < μ
  · obtain ⟨s,hs,h⟩ := hc
    obtain ⟨y,hy,hy'⟩ := exists_between hx.1
    have ha : q.toCurve.a l ≤ p.toCurve.a l := by
      have hf : IsLocalMin (q.toCurve.x-p.toCurve.x) l := by
        filter_upwards [Ioo_mem_nhds hl.1 hl.2] with t ht'
        have hq : p.z t ≤ q.z t := by
          rcases lt_trichotomy t l with ht'' | rfl | ht''
          · exact hp t ⟨ht'.1,ht''⟩
          · exact he.ge
          · exact (hz t ⟨ht'',ht'.2⟩).le
        have he' : q.toCurve.x l = p.toCurve.x l := congrArg X he
        simpa only [Pi.sub_apply,he',sub_self,sub_nonneg] using
          ((p.toCurve.x_le q.toCurve ⟨ht'.1,ht'.2.le.trans hb⟩).mpr hq)
      have hh := hf.deriv_eq_zero
      rw [((q.toCurve.xd ht).sub (p.toCurve.xd ht)).deriv,he] at hh
      linarith
    exact (hz y ⟨hy,hy'.trans hx.2⟩).not_ge (q.toCurve.forward p.toCurve hl.1.le
      ⟨hy,hy'.trans hx'.2⟩ (fun _ => ⟨he.le,ha⟩) (fun k hk =>
        (hi s ⟨hs.1,hs.2.trans hx.1⟩ h k ⟨hs.2.trans hk.1,hk.2.trans_lt hy'⟩).trans_eq
          (e.fixed k ⟨hl.1.trans hk.1,(hk.2.trans_lt hy').trans hx'.2⟩).symm)).1
  push Not at hc
  have hK : K < q.U x := lt_of_not_ge (fun h => hn.not_ge (hg.trans (u.input hx' h)))
  have diff : ∃ s ∈ Ioo 0 l, p.input s ≠ q.input s := by
    by_contra! hh
    obtain ⟨c,hc,hc'⟩ := exists_between hl.1
    obtain ⟨a,ha,ha'⟩ := exists_between hc
    obtain ⟨b,hb,hb'⟩ := exists_between ha'
    have hv (s : ℝ) (hs : s ∈ Ioo 0 l) : q.S (q.U s)=μ :=
      (q.value _ ⟨hs.1,hs.2.trans ht.2⟩).symm.trans ((hh s hs).symm.trans
        (e.fixed s ⟨hs.1,hs.2.trans ht.2⟩))
    have ha'' : a ∈ Ioo 0 l := ⟨ha,ha'.trans hc'⟩
    have hb'' : b ∈ Ioo 0 l := ⟨ha.trans hb,hb'.trans hc'⟩
    have hc'' : c ∈ Ioo 0 l := ⟨hc,hc'⟩
    have hu {s : ℝ} (hs : s ∈ Ioo 0 l) : s ∈ Icc 0 r := ⟨hs.1.le,(hs.2.trans ht.2).le⟩
    have hk := hK.trans (q.toWave.falling (hu hc'') (Ioo_subset_Icc_self hx') (hc'.trans hx.1))
    have hbc := q.toWave.falling (hu hb'') (hu hc'') hb'
    have hab := q.toWave.falling (hu ha'') (hu hb'') hb
    have hlim := (q.toWave.Umem ⟨ha,ha''.2.trans ht.2⟩).2
    have hd := u.past hk.le hbc (hab.trans hlim).le ((hv c hc'').le.trans_eq (hv b hb'').symm)
    exact (u.rising ⟨hd.le,(hab.trans hlim).le⟩ ⟨(hd.trans hab).le,hlim.le⟩ hab).ne
      ((hv b hb'').trans (hv a ha'').symm)
  exact (p.toCurve.strong_forward q.toCurve le_rfl (Ioo_subset_Ioc_self ht) (by simp)
    (fun s hs => (e.fixed s ⟨hs.1,hs.2.trans ht.2⟩).le.trans (hc s hs)) diff).ne he.symm

end FourCycles.Cubic.Ordinary
