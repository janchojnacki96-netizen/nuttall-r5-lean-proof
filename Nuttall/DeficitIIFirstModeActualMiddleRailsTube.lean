import Nuttall.DeficitID10ActualClosedMiddleDisplacement
import Nuttall.DeficitID10ActualNativeMiddleLocalGeometry
import Nuttall.DeficitIIFirstModeRealCapFromSelectedMiddleBand

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensEndpointActualLift RightStripBoundary
open PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false

/-- The actual middle selector supplies the correct strict rail
ordering and the literal logarithm tube from the smaller individual
displacement bound, not the full pair width. -/
theorem firstMode_actual_middle_rails_and_tube
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hDepth : Q.V*Q.S ≤ p 1) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    {d Xr L η B K S : ℝ} {W : Set ℂ}
    (hTube : (max (Q.c₁/Q.m) 1)*ρ < S)
    (hCont : ∀ y∈Ioo (-(p 1)) (p 1), ContinuousAt (supportCut p X) y)
    (HS : SzegoLocalTubeData (p 0) (p 1) Xr L η B K (supportCut p X)
      (deriv (supportCut p X)) (firstModeLog d)
      (physicalCutTube (curvedCut (p 1) (supportCut p X)) S)
      (firstModeLogDomain d) W) :
    let E := J.contour.E
    let χ := supportCut p X
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      (ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧
        g false y < χ y ∧ χ y < g true y) ∧
      ∀ bank, cartPoint (g bank y) y∈firstModeLogDomain d := by
  intro E χ g y hy
  obtain ⟨hl,hr,_,hLeft,hRight⟩ :=
    J.middle_local_continuity_and_strict_order hρ hDepth hCont y hy
  have H := (J.closed_middle_height_and_displacement hDepth hρ).2 y (Ioo_subset_Icc_self hy)
  refine ⟨⟨hl,hr,hLeft,hRight⟩,?_⟩
  intro bank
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
  exact HS.tube_subset
    (show z∈physicalCutTube (curvedCut (p 1) χ) S from (hdist.trans (H.2 bank)).trans_lt hTube)

end
end Nuttall.DeficitII
