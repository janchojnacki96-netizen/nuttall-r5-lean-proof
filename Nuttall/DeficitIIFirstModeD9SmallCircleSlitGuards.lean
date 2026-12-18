import Nuttall.DeficitIIFirstModeD9CompactAmbientSampleEnvelope
import Nuttall.DeficitIPhysicalMomentSourceGeometry

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Both actual endpoints are avoided by the specified small endpoint
circle. Every point on that circle is in the principal slit plane,
even when it lies on the original moment source. -/
theorem firstMode_small_endpoint_sphere_slit_and_nontip
    {a b ρ : ℝ} (tip : Bool) (hρ : 0<ρ) (hr : ρ<b)
    {w : ℂ} (hw : w∈sphere (cartPoint a (if tip then b else -b)) ρ) :
    w∈slitPlane ∧ w≠cartPoint a b ∧ w≠cartPoint a (-b) := by
  let k := cartPoint a (if tip then b else -b)
  have he : ‖w-k‖=ρ := by
    simpa only [k,mem_sphere,dist_eq_norm] using hw
  have ha := Complex.abs_im_le_norm (w-k)
  rw [Complex.sub_im,he] at ha
  have hy : (w.im>0 ∧ tip=true) ∨ (w.im<0 ∧ tip=false) := by
    cases tip
    · simp only [k,Bool.false_eq_true,if_false,cartPoint_im] at ha
      exact Or.inr ⟨by linarith only [(abs_le.mp ha).2,hr],rfl⟩
    · simp only [k,if_true,cartPoint_im] at ha
      exact Or.inl ⟨by linarith only [(abs_le.mp ha).1,hr],rfl⟩
  have him : w.im≠0 := hy.elim (fun h => h.1.ne') (fun h => h.1.ne)
  refine ⟨Or.inr him,?_,?_⟩
  · intro hup
    rcases hy with h|h
    · have hk : k=cartPoint a b := by simp [k,h.2]
      rw [hup,hk,sub_self,norm_zero] at he
      linarith only [he,hρ]
    · have hb : 0<b := hρ.trans hr
      have hh := h.1
      rw [hup,cartPoint_im] at hh
      linarith only [hb,hh]
  · intro hdn
    rcases hy with h|h
    · have hb : 0<b := hρ.trans hr
      have hh := h.1
      rw [hdn,cartPoint_im] at hh
      linarith only [hb,hh]
    · have hk : k=cartPoint a (-b) := by simp [k,h.2]
      rw [hdn,hk,sub_self,norm_zero] at he
      linarith only [he,hρ]

end
end Nuttall.DeficitII
