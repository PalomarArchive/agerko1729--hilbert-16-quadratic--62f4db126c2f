module

public import FourCycles.CutCurvatures

@[expose] public section

/-!
# Scaling the remaining pieces of two excursions

Moving the launch from zero to b and scaling both height and
speed by k preserves elapsed time. No condition beyond equality
of the two speeds is needed at an interior cut.
-/

namespace FourCycles.Excursion
open Set
noncomputable section
variable {W : ℝ → ℝ} {h ε b k : ℝ}

def project (b k x : ℝ) := b+x/k
def translate (W : ℝ → ℝ) (b k x : ℝ) := k*W (project b k x)
@[simp] theorem project_zero : project b k 0 = b := by simp [project]
@[simp] theorem project_end (hk : 0 < k) : project b k (k*(h-b)) = h := by
  unfold project; rw [mul_div_cancel_left₀ _ hk.ne']; ring

theorem project_deriv (x : ℝ) : HasDerivAt (project b k) (1/k) x :=
  ((hasDerivAt_id' x).div_const k).const_add b

theorem project_mono (b : ℝ) (hk : 0 < k) : StrictMono (project b k) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right h hk) _

theorem project_closed (hb : 0 ≤ b) (hk : 0 < k) :
    MapsTo (project b k) (Icc 0 (k*(h-b))) (Icc 0 h) := by
  have hm := (project_mono b hk).monotone
  intro x hx
  exact ⟨hb.trans (by simpa only [project_zero] using hm hx.1),(hm hx.2).trans_eq (project_end hk)⟩

theorem project_open (hk : 0 < k) :
    MapsTo (project b k) (Ioo 0 (k*(h-b))) (Ioo b h) := by
  have hm := project_mono b hk
  intro x hx
  exact ⟨by simpa only [project_zero] using hm hx.1,(hm hx.2).trans_eq (project_end hk)⟩

theorem translate_deriv {x : ℝ} (hk : 0 < k) (hw : DifferentiableAt ℝ W (project b k x)) :
    HasDerivAt (translate W b k) (deriv W (project b k x)) x :=
  ((hw.hasDerivAt.comp x (project_deriv x)).const_mul k).congr_deriv (by field_simp)

theorem translate_second {x : ℝ} (hk : 0 < k) (hy : project b k x ∈ Ioo 0 h)
    (hd : ∀ t ∈ Ioo 0 h, DifferentiableAt ℝ W t)
    (hdd : DifferentiableAt ℝ (deriv W) (project b k x)) :
    HasDerivAt (deriv (translate W b k)) (deriv (deriv W) (project b k x)/k) x := by
  have hu := hdd.hasDerivAt.comp x (project_deriv x)
  apply (hu.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [(project_deriv x).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hy)] with y h
  exact (translate_deriv hk (hd _ h)).deriv

def Leg.translated (v : Leg 0 h ε W) (hb : 0 ≤ b) (hk : 0 < k) :
    Leg 0 (k*(h-b)) ε (translate W b k) where
  speed x := k*v.speed (project b k x)
  clock x := v.clock (project b k x) - v.clock b
  cont := continuousOn_const.mul (v.cont.comp (by unfold project; fun_prop) (project_closed hb hk))
  ctime := (v.ctime.comp (by unfold project; fun_prop) (project_closed hb hk)).sub continuousOn_const
  pos x hx := mul_pos hk (v.pos _ (Ioo_subset_Ioo_left hb (project_open hk hx)))
  energy x hx := by
    have ht := Ioo_subset_Ioo_left hb (project_open hk hx)
    have hd := ((v.energy _ ht).comp x (project_deriv x)).const_mul (k^2)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => ?_))).congr_deriv ?_
    · dsimp; ring
    unfold translate
    field_simp
  time x hx := by
    have ht := Ioo_subset_Ioo_left hb (project_open hk hx)
    have hd := ((v.time _ ht).comp x (project_deriv x)).sub_const (v.clock b)
    exact hd.congr_deriv (by simp only [one_div,mul_inv_rev])

namespace CutFlight
variable (v : CutFlight W)
def tail (hb : b ∈ Ico 0 v.h) (hk : 0 < k) : CutFlight (translate W b k) :=
  ⟨_,mul_pos hk (sub_pos.mpr hb.2),v.p.translated hb.1 hk,v.n.translated hb.1 hk,
    by simp [Leg.translated],by simp [Leg.translated]⟩

def elapsed (x : ℝ) := v.p.clock x + v.n.clock x

theorem tail_duration (hb : b ∈ Ico 0 v.h) (hk : 0 < k) :
    (v.tail hb hk).duration = v.duration-v.elapsed b := by
  simp only [duration,tail,Leg.translated,project_end hk,elapsed]
  ring

theorem tail_loss (hb : b ∈ Ico 0 v.h) (hk : 0 < k) :
    (v.tail hb hk).loss (v.tail hb hk).h = k^2*v.loss v.h := by
  simp only [loss,tail,Leg.translated,project_end hk]; ring

end CutFlight
end
end FourCycles.Excursion
