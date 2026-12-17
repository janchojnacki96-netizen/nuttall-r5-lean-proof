import Nuttall.DeficitIIFirstModeActualNativeMiddleSelectorRail

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open LensEndpointActualLift RightStripBoundary LensPhysicalOrientation CurvedRoot
open PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- At every closed source point away from the three exceptional heights,
the literal native child has the regular geometric guards used by the
signed normal trace theorem. It does not assert existence of sorted rows. -/
theorem firstMode_actual_native_middle_regular_guards
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hDepth : Q.V*Q.S ≤ p 1) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    {d Xr L η B K S : ℝ} {W : Set ℂ}
    (hTube : (max (Q.c₁/Q.m) 1)*ρ < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(p 1)) (p 1), ContinuousAt (supportCut p X) y)
    (HS : SzegoLocalTubeData (p 0) (p 1) Xr L η B K (supportCut p X)
      (deriv (supportCut p X)) (firstModeLog d)
      (physicalCutTube (curvedCut (p 1) (supportCut p X)) S)
      (firstModeLogDomain d) W)
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count) :
    let G := J.contour
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    let χ := supportCut p X
    let rail := d8ActualStoppedLensMiddleAbscissa G.E Q ρ χ
    let lo := d8ActualStoppedLensSeam G.E Q false
    let hi := d8ActualStoppedLensSeam G.E Q true
    ∀ z∈A.closedSource, z.im ≠ 0 → z.im ≠ lo → z.im ≠ hi →
      (z.im∈Ioo (-(p 1)) (p 1) ∧ z.im ≠ 0 ∧ z.im∈Ioo lo hi) ∧
      (ContinuousAt (rail false) z.im ∧ ContinuousAt (rail true) z.im ∧
        rail false z.im < χ z.im ∧ χ z.im < rail true z.im) ∧
      (∀ tip, (G.E tip).ρ < ‖z-(G.E tip).chart.tip‖) ∧
      z∈physicalCutTube (curvedCut (p 1) χ) S := by
  intro G i A χ rail lo hi z hz h0 hlo hhi
  obtain ⟨hClosed,hPoint⟩ :=
    firstMode_actual_native_middle_point_on_selector_rail J hDepth right splice child z hz
  have hOpen : z.im∈Ioo lo hi :=
    ⟨lt_of_le_of_ne hClosed.1 (Ne.symm hlo),lt_of_le_of_ne hClosed.2 hhi⟩
  obtain ⟨hHeight,hDisk⟩ := firstMode_actual_middle_height_and_disk_clearance J hRad z hClosed
  have hRails := (firstMode_actual_middle_rails_and_tube J hDepth hρ hTube hCont HS z.im hOpen).1
  have hMem := firstMode_actual_middle_rail_mem_physical_tube J hDepth hρ hTube z.im hClosed right
  exact ⟨⟨hHeight,h0,hOpen⟩,hRails,hDisk,(congrArg (fun w : ℂ => w∈physicalCutTube (curvedCut (p 1) χ) S) hPoint).mpr hMem⟩

end
end Nuttall.DeficitII
