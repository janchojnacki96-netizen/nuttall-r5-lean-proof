import Nuttall.DeficitIIFirstModeActualMiddleRailsTube

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensEndpointActualLift RightStripBoundary
open PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false

/-- The selected middle rail belongs to the physical tube itself.
No tube-data receipt is assumed to get membership, and it suffices
to compare the individual displacement radius to the tube width. -/
theorem firstMode_actual_middle_rail_mem_physical_tube
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hDepth : Q.V*Q.S ≤ p 1) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    {S : ℝ} (hTube : (max (Q.c₁/Q.m) 1)*ρ < S) :
    let E := J.contour.E
    let χ := supportCut p X
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      ∀ bank, cartPoint (g bank y) y∈physicalCutTube (curvedCut (p 1) χ) S := by
  intro E χ g y hy bank
  have H := (J.closed_middle_height_and_displacement hDepth hρ).2 y hy
  let z := cartPoint (g bank y) y
  let k := cartPoint (χ y) y
  have hk : k ∈ curvedCut (p 1) χ := by
    change k.im ∈ Icc (-(p 1)) (p 1) ∧ k.re=χ k.im
    simp only [k,cartPoint_re,cartPoint_im]
    exact ⟨H.1,True.intro⟩
  have hEq : z-k = ((g bank y-χ y:ℝ):ℂ) := by
    apply Complex.ext <;> simp [z,k,Complex.sub_re,Complex.sub_im,cartPoint_im,cartPoint_re]
  have hdist := infDist_le_dist_of_mem (x:=z) hk
  rw [dist_eq_norm,hEq,Complex.norm_real,Real.norm_eq_abs] at hdist
  exact (hdist.trans (H.2 bank)).trans_lt hTube

end
end Nuttall.DeficitII
