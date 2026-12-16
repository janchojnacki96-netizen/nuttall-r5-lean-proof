import Nuttall.DeficitIIFirstModeD9NativeCircleJumpPhysicalAE
import Nuttall.DeficitIIFirstModeLowerCircleActualCommonGerms
namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle LensEndpointAngles
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

private theorem transport_sector_set {z w : ℂ} {Lc : ℂ → ℂ}
    {r S dl dh K C₁ ρ : ℝ} (e : z=w)
    (D : PhysicalEndpointInverseCertificate z Lc r S dl dh K) :
    d8InternalAirySectorInterfaces (e ▸ D :
      PhysicalEndpointInverseCertificate w Lc r S dl dh K) C₁ ρ =
      d8InternalAirySectorInterfaces D C₁ ρ := by
  subst w
  rfl

set_option maxHeartbeats 4600000 in
/-- The oriented jump of the actual lower circle is measurable from
its own signed physical chart and the same original arclength support. -/
theorem firstMode_native_lower_circle_jump_aestronglyMeasurable_of_actual_charts
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K M dlU dhU dlL dhL : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (hd : 0<d) (hu : 0<u)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    {LU LL U₁ U₂ L₁ L₂ : ℂ → ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) LU G.Q.R G.Q.S dlU dhU G.Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LL G.Q.R G.Q.S dlL dhL G.Q.K)
    (CUp : Chart G.Q (cartPoint a b) (G.F true) U₁ U₂ DU.Z DU.Z₁ 1)
    (CLow : Chart G.Q (cartPoint a (-b)) (G.F false) L₁ L₂ DL.Z DL.Z₁ (-1))
    (hTip : (G.E false).chart.tip = cartPoint a (-b))
    (hCU : G.F true = fun z => LU (z-cartPoint a b))
    (hCL : G.F false = fun z => LL (z-cartPoint a (-b)))
    (hq : 0<q) (hdU : 0<dhU) (hdL : 0<dhL) (hCU₁ : 2*dhU≤G.Q.C₁) (hCL₁ : 2*dhL≤G.Q.C₁)
    (hM : 1<M)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hρ₂R : 2*ε^8≤G.Q.R) (hρ₂S : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hAxisU : ∀ t∈Icc 0 G.Q.S, DU.Z (-(t:ℂ))∈curvedCut b χ)
    (hAxisL : ∀ t∈Icc 0 G.Q.S, DL.Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hClip : G.Q.C₁*ε^8<G.Q.S)
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hCenter : (G.E false).chart.tip = d8CircleCenter a b false)
    (hρb : (G.E false).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E false).chart.tip‖=(G.E false).ρ}={z})
    (hTipU : (G.E true).chart.tip = cartPoint a b)
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (false,.inl arc))).count)
    (reverse : Bool) (hχ : ContinuousOn χ (Icc (-b) b)) :
    let i : FirstModeArc G := ⟨Sum.inl (false,.inl arc),child⟩
    let A := firstModeNativeSource G i
    AEStronglyMeasurable
      (fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ false reverse (A.point s) - 1)
      (volume.restrict A.support) := by
  intro i A
  let DUp : PhysicalEndpointInverseCertificate (G.E true).chart.tip LU G.Q.R G.Q.S dlU dhU G.Q.K :=
    hTipU.symm ▸ DU
  let DLow : PhysicalEndpointInverseCertificate (G.E false).chart.tip LL G.Q.R G.Q.S dlL dhL G.Q.K :=
    hTip.symm ▸ DL
  let Didx : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (if t then LU else LL) G.Q.R G.Q.S (if t then dlU else dlL)
      (if t then dhU else dhL) G.Q.K
    | false => DLow
    | true => DUp
  have hdidx : ∀ t : Bool, 0<(if t then dhU else dhL) := by
    intro t
    cases t
    · exact hdL
    · exact hdU
  have hcidx : ∀ t : Bool, 2*(if t then dhU else dhL)≤G.Q.C₁ := by
    intro t
    cases t
    · exact hCL₁
    · exact hCU₁
  have hClip' : ∀ t, G.Q.C₁*(G.E t).ρ≤G.Q.S := by
    intro t
    rw [hRad t]
    exact hClip.le
  apply firstMode_native_circle_jump_aestronglyMeasurable_of_physical_germs
    G HS Didx hFrames hdidx hcidx hClip'
    ⟨HS.graph.left_end,HS.graph.right_end⟩ hχ false reverse arc child hCenter hρb hCut
  intro w hw hSrc hBadL hBadU hIm
  rw [hTip,hRad false] at hw
  have hBad : w ∉ d8InternalAirySectorInterfaces DL G.Q.C₁ (ε^8) := by
    have hh := hBadL
    change w ∉ d8InternalAirySectorInterfaces DLow G.Q.C₁ (G.E false).ρ at hh
    rw [hRad false] at hh
    rw [show d8InternalAirySectorInterfaces DLow G.Q.C₁ (ε^8) =
      d8InternalAirySectorInterfaces DL G.Q.C₁ (ε^8) from
        transport_sector_set hTip.symm DL] at hh
    exact hh
  exact (firstMode_lower_circle_commonRow_and_parametrix_from_actual_guards
    (u:=u) (h:=h) (R:=R) (lam:=lam) G.Q
    DU DL CUp CLow hCU hCL hq hd hρ hdU hdL hCU₁ hCL₁ hM HS c hI hw hBad hEven hInv hClip hu hSrc hIm hρ₂R hρ₂S hSmall hAxisU hAxisL).2

end
end Nuttall.DeficitII
