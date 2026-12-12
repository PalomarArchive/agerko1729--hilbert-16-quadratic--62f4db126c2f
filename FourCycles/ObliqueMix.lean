module

public import FourCycles.PoleDeficit
public import FourCycles.ObliqueNeutral

@[expose] public section

/-! # Signed coefficients for both upper oblique directions (§12.3) -/
namespace FourCycles.PoleBasis.Mix
noncomputable section
variable (c : Mix) (s z : ℝ)

def scale : Mix := ⟨c.a,c.b,s*c.d,s*c.t,s*c.n⟩

theorem scale_value : (c.scale s).value z = s*c.value z := by dsimp [scale,value];ring
theorem scale_first : (c.scale s).first z = s*c.first z := by dsimp [scale,first];ring
theorem scale_second : (c.scale s).second z = s*c.second z := by dsimp [scale,second];ring

theorem scale_one : c.scale 1=c := by simp [scale]

theorem scale_mix (a b L U V s : ℝ) :
    (mix a b L U V).scale s=mix a b (s*L) (s*U) (s*V) := by
  dsimp [mix,scale];congr 1 <;> ring

theorem valid_of_cap {a b L U V : ℝ} (ha : 0<a) (hb : 0<b) (hU : 0<U) (hV : 0<V)
    (ht : b < (2*a-1)/5)
    (hv : V < (1+1/b)*(L/(1+a)-U*(b*(a-b)/(a+1)))/a) : (mix a b L U V).valid := by
  have hn := mul_pos (mul_pos (add_pos zero_lt_one ha) hV) (sq_pos_of_pos hb)
  simp only [mix,valid]
  refine ⟨hb,by linarith,by positivity,mul_pos hb ?_,by positivity⟩
  field_simp at hv ⊢
  have hv' : V*b*a*(1+a)<(b+1)*(L-b*U*(a-b)) := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0≤a+1)
    convert! hv using 1
    ring
  nlinarith only [hv',hn]

end
end FourCycles.PoleBasis.Mix

namespace FourCycles.Oblique.Upper
noncomputable section
variable (u : Upper) (hb : 0 < u.b)

theorem gapScale_eq : (u.params hb).gapScale=u.b := by
  rw [DoubleParams.gapScale,u.K_eq];simp

theorem signed_mix (hu : used u.p u.r) (hC : crit u.p < u.p.C) (hg : Paired.gap u.p)
    {P : ℝ → ℝ} {r : ℝ} (hr : u.p.contactAt P r) :
    ((u.params hb).poleMix.scale u.orient).valid := by
  obtain ⟨m,Γ,hy,hm,_,hs,h,hP⟩ := hr
  obtain ⟨w,_,z,hz,he⟩ := u.neutral_contact hb hu hC hg hm hy hs h hP.tangent
  have hc := u.scaled_cap hb h.periodic hm.1 hy hs (.inl hz)
  change ((u.change hb).map z).2 = w.n at he
  rw [he] at hc
  obtain ⟨_,ht,_,_,h₁,h₂⟩ := u.contact_bounds hb w hc
  have h₃ := h₁.trans h₂
  obtain ⟨_,hU,hV,_⟩ := u.residues hb u.orient_pos
  rw [DoubleParams.poleMix,u.gapScale_eq hb,u.q_eq hb,neg_neg,PoleBasis.Mix.scale_mix]
  apply PoleBasis.Mix.valid_of_cap (zero_lt_one.trans u.a_gt) hb hU hV ht
  rw [u.K_eq hb,delta,DoubleParams.k,u.q_eq hb,sub_neg_eq_add,←mul_div_assoc] at h₃
  exact h₃

end
end FourCycles.Oblique.Upper
