import Nuttall.DeficitIPhysicalYUSTipRow
import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The canonical upper disk lens of §8 lies between the negative
model axis and its two rays at ±2π/3. In the open model right half-plane
both sectors are exterior, so the original S transform uses no lower
shear. The later outgoing-ray shift is a correction to P, not to S. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

/-- Both signed original lens cells, in the actual upper endpoint
chart. Only the exterior classification is used in the statements below. -/
def physicalUpperDiskLensRegion (l : ℂ) : Option Bool :=
  if 2*Real.pi/3 < l.arg then some true
  else if l.arg < -(2*Real.pi/3) then some false
  else none

theorem physicalUpperDiskLensRegion_eq_none_of_re_pos {l : ℂ} (hl : 0 < l.re) :
    physicalUpperDiskLensRegion l = none := by
  have H := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hl))
  have hp := Real.pi_pos
  have h₁ : ¬ 2*Real.pi/3 < l.arg := by linarith [H.2]
  have h₂ : ¬ l.arg < -(2*Real.pi/3) := by linarith [H.1]
  simp [physicalUpperDiskLensRegion,h₁,h₂]

theorem physicalUpperDiskLens_row_eventually_exterior
    {l₀ : ℂ} (hl₀ : 0 < l₀.re) (q : ℕ) (ell : ℂ)
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (Z : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (G f Φ Y₁ Y₂ : ℂ → ℂ) :
    let rotate := fun θ : ℝ => l₀*Complex.exp ((θ:ℂ)*I)
    (fun θ => physicalYUSRow (physicalUpperDiskLensRegion (rotate θ)) q ell
      (G (Z.Z (rotate θ))) (f (Z.Z (rotate θ))) (Φ (Z.Z (rotate θ)))
      (Y₁ (Z.Z (rotate θ))) (Y₂ (Z.Z (rotate θ)))) =ᶠ[𝓝 (0:ℝ)]
    (fun θ => physicalYUSRow none q ell
      (G (Z.Z (rotate θ))) (f (Z.Z (rotate θ))) (Φ (Z.Z (rotate θ)))
      (Y₁ (Z.Z (rotate θ))) (Y₂ (Z.Z (rotate θ)))) := by
  intro rotate
  have hRotC : Continuous (fun θ => (rotate θ).re) := by unfold rotate; fun_prop
  have hRot0 : (rotate 0).re = l₀.re := by simp [rotate]
  have hT : Tendsto (fun θ => (rotate θ).re) (𝓝 (0:ℝ)) (𝓝 l₀.re) := by
    rw [← hRot0]
    exact hRotC.continuousAt
  have he := hT.eventually (Ioi_mem_nhds hl₀)
  filter_upwards [he] with θ hθ
  rw [physicalUpperDiskLensRegion_eq_none_of_re_pos hθ]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalUpperDiskLensRegion_eq_none_of_re_pos
#print axioms Nuttall.DeficitI.physicalUpperDiskLens_row_eventually_exterior
