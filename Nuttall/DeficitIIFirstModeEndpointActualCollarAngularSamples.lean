import Nuttall.DeficitILensNativeCollarOrdinaryProbe
import Nuttall.DeficitICauchyEndpointAngularProfile
import Nuttall.DeficitIEndpointTwoLipAngularRegions
import Nuttall.DeficitILensEndpointActualOriginalSourceClearance
import Nuttall.DeficitICauchyLensCollarTurnGap

/-! A true native straight collar ordinary probe: both regular
normal paths agree with the actual fixed-angle two-lip face
classifier in the same B chart, and avoid the original source.
The original circle exit is used to prove strict exterior
placement at an interior native parameter. -/
namespace Nuttall.DeficitII

open Complex Set Metric Filter Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1400000 in
theorem firstMode_actual_collar_profile_angular_labels
    {A : ℂ} {L L₁ L₂ : ℂ→ℂ} {C : CauchyLensEndpointChart}
    {dlo dhi ρ s a b : ℝ} {χ : ℝ→ℝ}
    (q : Scales) (tipUpper right : Bool)
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (DC : Chart q A (fun w => L (w-A)) L₁ L₂ D.Z D.Z₁ (sideSign tipUpper))
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z=D.Z) (hTip : C.tip=A) (hSide : P.side=endpointLensUpper tipUpper right)
    (hA : A=cartPoint a (sideSign tipUpper*b))
    (hρ : 0<ρ) (hρb : ρ<b) (hStop : P.stop<q.S) (hDepth : q.V*q.S≤b)
    (hs : s∈Ioo 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) q.R))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hCutSlit : ∀ l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane, D.Z l∉curvedCut b χ)
    (hd : 0 < q.C₁*ρ) (hLocal : P.point s-A ∈ ball (0:ℂ) q.R)
    (hStrict : ‖L (P.point s-A)‖ < q.C₁*ρ) :
    let E : ℝ := if tipUpper then -1 else 1
    let Z (τ t : ℝ) := L (openedLipPhysicalNormal (P.point s) (P.velocity s) (E*τ) t-A)
    let Θ := lensTurnAngleAtSq ρ q.c₁ q.C₁
    P.point s ∉ range (physicalMomentPoint a b χ) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper Θ (Z 1 t) =
       (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointTwoLipAngularRegion tipUpper Θ (Z (-1) t) =
       (if right then none else some true)) := by
  intro E Z Θ
  obtain ⟨hOff,_,_,hp,hm⟩ :=
    CauchyLensEndpointCollar.actual_native_collar_ordinary_probe q tipUpper right D DC P hZ hTip hSide hA
      hρ hρb hStop hDepth hs hF hχ hEnds hCutSlit
  have hn (τ : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖Z τ t‖ < q.C₁*ρ := by
    have hc : ContinuousAt (fun z : ℂ => z - A) (P.point s) :=
      (continuous_id.sub continuous_const).continuousAt
    have ht : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 (L (P.point s-A))) :=
      (hF _ hLocal).continuousAt.tendsto.comp
        (hc.tendsto.comp (openedLipPhysicalNormal_tendsto (P.point s) (P.velocity s) (E*τ)))
    exact ((continuous_norm.tendsto _).comp ht).eventually (Iio_mem_nhds hStrict)
  refine ⟨hOff,?_,?_⟩
  · filter_upwards [hn 1,hp] with t ht hl
    exact (endpointTwoLipAngularRegion_profile_collar (c₁:=q.c₁) hd tipUpper ht.le).trans hl.2
  · filter_upwards [hn (-1),hm] with t ht hl
    exact (endpointTwoLipAngularRegion_profile_collar (c₁:=q.c₁) hd tipUpper ht.le).trans hl.2

end
end Nuttall.DeficitII
