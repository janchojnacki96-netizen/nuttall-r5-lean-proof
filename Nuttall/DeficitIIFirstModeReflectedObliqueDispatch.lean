import Nuttall.DeficitIIFirstModeObliqueParametrixPacket
import Nuttall.DeficitIActualInternalAiryInterfacesReflection
import Nuttall.DeficitIPhysicalCanonicalInverseReflectionCommonBall

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport B25 to the actual reflected lower disk.

    Both forward-chart arguments and the literal
    parametrix dispatch are derived on the same
    ordinary neighborhood.

    No reflection of the numerator or H. -/
theorem firstMode_reflected_oblique_dispatch_packet
    (G : D10ActualStoppedContour)
    {q : ℕ}
    {a b u h R lam d ε Xr L η B K
      dloU dhiU dloL dhiL : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    {Lu Ll FU₁ FU₂ FL₁ FL₂ : ℂ → ℂ}
    (DU : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lu G.Q.R G.Q.S
      dloU dhiU G.Q.K)
    (DL : PhysicalEndpointInverseCertificate
      (cartPoint a (-b)) Ll G.Q.R G.Q.S
      dloL dhiL G.Q.K)
    (CU : Chart G.Q (cartPoint a b)
      (G.F true) FU₁ FU₂ DU.Z DU.Z₁ 1)
    (CL : Chart G.Q (cartPoint a (-b))
      (G.F false) FL₁ FL₂ DL.Z DL.Z₁ (-1))
    (hInvNear : ∀ᶠ l in 𝓝 (0:ℂ),
      DL.Z (conj l)=conj (DU.Z l))
    (hq : 0 < q)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    {w : ℂ}
    (hv : conj w ∈ ball (cartPoint a b) G.Q.R)
    (hModel : G.F true (conj w) ∈
      ball (0:ℂ) G.Q.S)
    (hCut : conj w ∉ curvedCut b χ)
    (hDom : conj w ∈ firstModeLogDomain d)
    (hρR : 2*ε^8 ≤ G.Q.R)
    (hρS : G.Q.U*(2*ε^8) ≤ G.Q.S)
    (hAngle : (G.F true (conj w)).arg =
      -(2*Real.pi/3)) :
    let chart := G.F true
    let ζ := fun z : ℂ =>
      (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z
    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)
    let P := fun (s : Sector) z =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        s (ζ z) (ζ z).arg
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ chart φ

    (∀ i j : Fin 2, AnalyticAt ℂ
      (fun z => P .lowerRight z i j) (conj w)) ∧

    ζ (conj w) ≠ 0 ∧

    IsUnit (P .lowerRight (conj w)) ∧

    (∀ᶠ z in 𝓝 w,
      conj z ∈ ball (cartPoint a b) G.Q.R ∧
      chart (conj z) ∈ ball (0:ℂ) G.Q.S ∧
      chart (conj z) ∈ slitPlane) ∧

    (∀ᶠ z in 𝓝 w,
      (G.F false z).arg =
        -(chart (conj z)).arg ∧
      (chart (conj z)).arg < 0) ∧

    (∀ᶠ z in 𝓝 w,
      PU (conj z) =
        P (d7CircleTableSector
          (chart (conj z)).arg) (conj z)) := by

  intro chart ζ φ P PU

  -- B25 on the actual reflected upper point.

  obtain ⟨hP,hζ,hUnit,hNear⟩ :=
    firstMode_lowerOblique_parametrix_packet
      (ε:=ε) G CU hq hd HS
      hv hModel hCut hDom
      hρR hρS hAngle φ

  -- Same inverse certificates, common model disk.

  have hSpos : 0 < G.Q.S :=
    dist_nonneg.trans_lt (mem_ball.mp hModel)

  have hInv :=
    physicalEndpointInverse_reflection_on_common_ball
      DU DL hSpos hInvNear

  have hConj : Tendsto (conj : ℂ → ℂ)
      (𝓝 w) (𝓝 (conj w)) :=
    Complex.continuous_conj.tendsto w

  -- Pull back the entire B25 neighborhood,
  -- not separately chosen side neighborhoods.

  have hNearL := hConj.eventually hNear

  refine ⟨hP,hζ,hUnit,?_,?_,?_⟩

  · -- Chart admission retained for the phase packet.

    filter_upwards [hNearL] with z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1⟩

  · -- Actual reflected argument dispatch.

    filter_upwards [hNearL] with z hz

    obtain ⟨hzR,hzM,hzS,hzNeg,hzP⟩ := hz

    have hForward :
        G.F false z=conj (chart (conj z)) :=
      actual_forward_chart_conj_of_common_model_inverse
        CU CL hInv
        (ball_subset_closedBall hzR) hzM

    refine ⟨?_,hzNeg⟩

    rw [hForward]

    have hπ : (chart (conj z)).arg ≠ Real.pi :=
      ne_of_lt (hzNeg.trans Real.pi_pos)
    simp [Complex.arg_conj, hπ]

  · -- Literal hPnear required by B24.

    exact hNearL.mono
      (fun z hz => hz.2.2.2.2)

end
end Nuttall.DeficitII
