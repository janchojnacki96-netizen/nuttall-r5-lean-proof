import Nuttall.DeficitIIFirstModeCircleActualChartLogGuards
import Nuttall.DeficitIIFirstModeCircleCommonRowGerm

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Both upper-circle factors have an ordinary germ on the same
physical point: the common source row and the literal Airy matrix.
The log-domain and angular guards come from the actual tube and chart. -/
theorem firstMode_upper_circle_commonRow_and_parametrix_from_actual_guards
    {q p : ℕ} {a b u h R lam d ε Xr L η B G dlo dhi M : ℝ}
    {χ : ℝ→ℝ} {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    {W : Set ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart F₁ F₂ D.Z D.Z₁ 1)
    (hChart : chart = fun z => Lc (z-cartPoint a b))
    (hq : 0 < q) (hd : 0 < d) (hρ : 0 < ε^8) (hdhi : 0 < dhi) (hC : 2*dhi≤Q.C₁)
    (hM : 1 < M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hw : ‖w-cartPoint a b‖=ε^8)
    (hBad : w∉d8InternalAirySectorInterfaces D Q.C₁ (ε^8))
    (hu : 0 < u) (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (hρR : 2*ε^8≤Q.R) (hρS : Q.U*(2*ε^8)≤Q.S) (hSmall : Q.K*(2*ε^8)≤Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let P := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ chart φ
    let ell := upperVerticalGConstant a u h R lam ε
    let S := fun z => firstModeLensRow (endpointCircleLensRegion true (chart z))
      q p a b u h R lam d ε χ c ell z
    ContinuousAt S w ∧ ContinuousAt P w ∧ IsUnit (P w) := by
  intro φ P ell S
  have hR₁ : ε^8 ≤ Q.R := by linarith only [hρ,hρR]
  have hS₁ : Q.U*ε^8 ≤ Q.S :=
    (mul_le_mul_of_nonneg_left (show ε^8 ≤ 2*ε^8 by linarith only [hρ]) Q.U_pos.le).trans hρS
  obtain ⟨hChartC,hSlit,hPos,hNeg,hDom⟩ :=
    firstMode_circle_chart_and_log_guards Q D C hChart hρ hdhi hC hM HS hAxis
      hR₁ hS₁ hw hBad
  have hRow : ContinuousAt S w :=
    firstMode_circle_selected_lensRow_continuousAt (h:=h) (R:=R) (lam:=lam)
      HS hd hu c ell hI true chart hSrc hIm hChartC hSlit hPos hNeg hDom
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hP : ContinuousAt P w ∧ IsUnit (P w) :=
    firstMode_upper_P_continuous_and_unit_at_regular_physical_circle
      (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      Q D C hChart hqR hd hρ hdhi hC HS hw hBad HS.graph.height_pos hu
      (fun y hy => (HS.graph.graph_value y hy).1) hSrc hIm hDom hρR hρS hSmall hAxis
  exact ⟨hRow,hP.1,hP.2⟩

end
end Nuttall.DeficitII
