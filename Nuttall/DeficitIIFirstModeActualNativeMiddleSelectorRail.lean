import Nuttall.DeficitIIFirstModeActualMiddleDiskClearance
import Nuttall.DeficitIIFirstModeActualMiddlePhysicalTube
import Nuttall.DeficitIActualStoppedAtlasNativeMiddleRows

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensHorizontalOverlap
open LensEndpointActualLift RightStripBoundary LensPhysicalOrientation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Every point of the exact native middle/splice child, including
its endpoints, lies on the actual joined selector rail of the same
bank and inside its closed seam height interval. -/
theorem firstMode_actual_native_middle_point_on_selector_rail
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (hDepth : Q.V*Q.S ≤ p 1)
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count) :
    let G := J.contour
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    let χ := supportCut p X
    let g := d8ActualStoppedLensMiddleAbscissa G.E Q ρ χ
    ∀ z∈A.closedSource,
      z.im∈Icc (d8ActualStoppedLensSeam G.E Q false) (d8ActualStoppedLensSeam G.E Q true) ∧
      z=cartPoint (g right z.im) z.im := by
  intro G i A χ g z hz
  let Z := fun tip => (J.frame tip).D.Z
  let lL := d10NativeFixedStart Q Z false
  let rL := d10NativeFixedEnd Q Z false
  let lU := d10NativeFixedStart Q Z true
  let rU := d10NativeFixedEnd Q Z true
  let gL := d10NativeLowerGraph Q Z ρ χ right
  let gU := d10NativeUpperGraph Q Z ρ χ right
  let gc := d10NativeCenterGraph ρ χ right
  have hA : (G.E true).chart.tip.im = p 1 := congrArg Complex.im (J.frame true).center
  have hB : (G.E false).chart.tip.im = -(p 1) := congrArg Complex.im (J.frame false).center
  have hZ (tip : Bool) : (G.E tip).chart.Z = Z tip := (J.frame tip).Z_eq
  have hl : d8ActualStoppedLensSeam G.E Q false = lL := by
    change ((G.E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q = lL
    rw [hZ false]
    rfl
  have hu : d8ActualStoppedLensSeam G.E Q true = -lU := by
    simp only [d8ActualStoppedLensSeam,hZ,if_true]
    change _ = -(((d8ConjugateChartFn (Z true)) (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q)
    ring
  have hGraph : g right = d8LipMiddleAbscissa rL (-rU) gL gc gU := by
    dsimp only [g,d8ActualStoppedLensMiddleAbscissa]
    rw [hZ false,hZ true]
    rfl
  have MD : D8LipMiddleData gL gc gU lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ:=ρ) (J.frame true).C (J.frame false).C hA hB hDepth χ right
  have hParent : z ∈ (J.N right (Sum.inr splice)).closedSource :=
    (J.R right (Sum.inr splice)).cells.source_subset_parent child hz
  have hAll : z ∈ ⋃ k : Option Bool, (J.N right (Sum.inr k)).closedSource :=
    mem_iUnion_of_mem splice hParent
  rw [(J.labels right).middle_closedSources_eq_graph MD,←hGraph] at hAll
  obtain ⟨y,hy,he⟩ := hAll
  have him : y=z.im := by simpa [graphPoint] using congrArg Complex.im he
  subst y
  refine ⟨by simpa only [hl,hu] using hy,?_⟩
  exact he.symm.trans (by simp [graphPoint, cartPoint, mul_comm])

end
end Nuttall.DeficitII
