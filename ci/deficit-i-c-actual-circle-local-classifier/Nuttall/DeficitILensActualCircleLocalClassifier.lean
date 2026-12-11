import Nuttall.DeficitILensActualCircleChartGuards

/-! The literal local S classifier on the two physical endpoint charts.
The endpoint angle thresholds and cut are removed by the actual circle
guards. This classifier is not the independent Airy exit-shift wedge. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensEndpointActualExit
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The chart sectors with `some true` on the physical left (plus) and
`some false` on the physical right (minus). Positive model imaginary
coordinate denotes the physical left only at the upper endpoint. -/
def endpointCircleLensRegion (tipUpper : Bool) (s : ℂ) : Option Bool :=
  if 2*Real.pi/3<s.arg then some (endpointLensUpper tipUpper false)
  else if s.arg< -(2*Real.pi/3) then some (endpointLensUpper tipUpper true)
  else none

/-- Strict chart angles give a single label in the ordinary two-dimensional
neighborhood, not just on the circle. No external label is assumed. -/
theorem endpointCircleLensRegion_eventually_const
    (tipUpper : Bool) {F : ℂ→ℂ} {w : ℂ}
    (h : ContinuousAt (fun z => (F z).arg) w)
    (hPos : (F w).arg≠2*Real.pi/3) (hNeg : (F w).arg≠ -(2*Real.pi/3)) :
    ∀ᶠ z in 𝓝 w, endpointCircleLensRegion tipUpper (F z)=endpointCircleLensRegion tipUpper (F w) := by
  have hT : Tendsto (fun z => (F z).arg) (𝓝 w) (𝓝 ((F w).arg)) := h
  by_cases hp : 2*Real.pi/3<(F w).arg
  · have hNear : ∀ᶠ z in 𝓝 w, 2*Real.pi/3<(F z).arg :=
      hT.eventually (Ioi_mem_nhds hp)
    filter_upwards [hNear] with z hz
    simp only [endpointCircleLensRegion,if_pos hz,if_pos hp]
  have hp' : (F w).arg<2*Real.pi/3 := lt_of_le_of_ne (le_of_not_gt hp) hPos
  have hNearP : ∀ᶠ z in 𝓝 w, (F z).arg<2*Real.pi/3 :=
    hT.eventually (Iio_mem_nhds hp')
  by_cases hn : (F w).arg< -(2*Real.pi/3)
  · have hNearN : ∀ᶠ z in 𝓝 w, (F z).arg< -(2*Real.pi/3) :=
      hT.eventually (Iio_mem_nhds hn)
    filter_upwards [hNearP,hNearN] with z hzP hzN
    simp only [endpointCircleLensRegion,if_neg hzP.not_gt,if_neg hp,if_pos hzN,if_pos hn]
  have hn' : -(2*Real.pi/3)<(F w).arg := lt_of_le_of_ne (le_of_not_gt hn) hNeg.symm
  have hNearN : ∀ᶠ z in 𝓝 w, -(2*Real.pi/3)<(F z).arg :=
    hT.eventually (Ioi_mem_nhds hn')
  filter_upwards [hNearP,hNearN] with z hzP hzN
  simp only [endpointCircleLensRegion,if_neg hzP.not_gt,if_neg hp,if_neg hzN.not_gt,if_neg hn]

/-- Regular physical circle, one actual chart: a genuine common open
germ lies before the turn, in the slit plane and in one exact local
lens sector. The condition `ρ < q.R` is the strict chart margin,
not inferred from the closed-ball point bound. -/
theorem actual_regular_circle_local_lens_germ
    {q : Scales} {A w : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ} {Cut : Set ℂ}
    (tipUpper : Bool)
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hU : q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤q.C₁)
    (hρ : 0<ρ) (hρR : ρ<q.R) (hCutρ : q.C₁*ρ≤q.S)
    (hCircle : ‖w-A‖=ρ)
    (hAxis : ∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈Cut) (hOffCut : w∉Cut)
    (rExit : Bool→ℝ)
    (hExit : ∀ j, rExit j∈Icc 0 (q.C₁*ρ) ∧ ‖D.Z (lensRay j (rExit j))-A‖=ρ)
    (hOffExit : ∀ j, w ≠ D.Z (lensRay j (rExit j))) :
    ∀ᶠ z in 𝓝 w, z∈ball A q.R ∧ ‖F z‖<q.C₁*ρ ∧ F z∈Complex.slitPlane ∧
      D.Z (F z)=z ∧ endpointCircleLensRegion tipUpper (F z)=endpointCircleLensRegion tipUpper (F w) := by
  obtain ⟨hRad,hSlit,hPos,hNeg,hArg⟩ :=
    actual_regular_circle_chart_guards D C hU hdhi hC₁ hρ hρR.le hCutρ hCircle hAxis hOffCut
      rExit hExit hOffExit
  have hw : w∈ball A q.R := by
    rw [mem_ball,dist_eq_norm,hCircle]
    exact hρR
  have hF : ContinuousAt F w := (C.forward w (ball_subset_closedBall hw)).1.continuousAt
  have hT : Tendsto F (𝓝 w) (𝓝 (F w)) := hF
  have hTnorm : Tendsto (fun z => ‖F z‖) (𝓝 w) (𝓝 ‖F w‖) := hF.norm
  have hNearRad : ∀ᶠ z in 𝓝 w, ‖F z‖<q.C₁*ρ :=
    hTnorm.eventually (Iio_mem_nhds hRad)
  have hNearSlit : ∀ᶠ z in 𝓝 w, F z∈Complex.slitPlane :=
    hT.eventually (Complex.isOpen_slitPlane.mem_nhds hSlit)
  have hNearW : ∀ᶠ z in 𝓝 w, z∈ball A q.R := isOpen_ball.mem_nhds hw
  have hNearLabel := endpointCircleLensRegion_eventually_const tipUpper hArg hPos hNeg
  filter_upwards [hNearW,hNearRad,hNearSlit,hNearLabel] with z hz hzRad hzSlit hzLabel
  have hzModel : F z∈closedBall (0:ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hzRad.le.trans hCutρ
  exact ⟨hz,hzRad,hzSlit,C.left z (ball_subset_closedBall hz) hzModel,hzLabel⟩

end

#print axioms Nuttall.DeficitI.endpointCircleLensRegion_eventually_const
#print axioms Nuttall.DeficitI.actual_regular_circle_local_lens_germ

end Nuttall.DeficitI
