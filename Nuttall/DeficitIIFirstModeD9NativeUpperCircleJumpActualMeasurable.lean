import Nuttall.DeficitIIFirstModeD9NativeCircleJumpPhysicalAE
import Nuttall.DeficitIIFirstModeUpperCircleActualCommonGerms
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
/-- The oriented jump of the actual upper circle is measurable from
its own signed physical chart and the same original arclength support. -/
theorem firstMode_native_upper_circle_jump_aestronglyMeasurable_of_actual_charts
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K M dlo dhi : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    {Lc F₁ F₂ : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hChart : G.F true = fun z => Lc (z-cartPoint a b))
    (hq : 0<q) (hd : 0<d) (hu : 0<u) (hdhi : 0<dhi) (hC : 2*dhi≤G.Q.C₁) (hM : 1<M)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ₂R : 2*ε^8≤G.Q.R) (hρ₂S : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 G.Q.S, D.Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hCenter : (G.E true).chart.tip = d8CircleCenter a b true)
    (hρb : (G.E true).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E true).chart.tip‖=(G.E true).ρ}={z})
    {LL : ℂ → ℂ} {dlL dhL : ℝ}
    (DL : PhysicalEndpointInverseCertificate (G.E false).chart.tip LL G.Q.R G.Q.S dlL dhL G.Q.K)
    (hdL : 0<dhL) (hCL₁ : 2*dhL≤G.Q.C₁)
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (true,.inl arc))).count)
    (reverse : Bool) (hχ : ContinuousOn χ (Icc (-b) b)) :
    let i : FirstModeArc G := ⟨Sum.inl (true,.inl arc),child⟩
    let A := firstModeNativeSource G i
    AEStronglyMeasurable
      (fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ true reverse (A.point s) - 1)
      (volume.restrict A.support) := by
  intro i A
  let DUp : PhysicalEndpointInverseCertificate (G.E true).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K :=
    hTip.symm ▸ D
  let DLow : PhysicalEndpointInverseCertificate (G.E false).chart.tip LL G.Q.R G.Q.S dlL dhL G.Q.K :=
    DL
  let Didx : ∀ t, PhysicalEndpointInverseCertificate (G.E t).chart.tip
      (if t then Lc else LL) G.Q.R G.Q.S (if t then dlo else dlL)
      (if t then dhi else dhL) G.Q.K
    | false => DLow
    | true => DUp
  have hdidx : ∀ t : Bool, 0<(if t then dhi else dhL) := by
    intro t
    cases t
    · exact hdL
    · exact hdhi
  have hcidx : ∀ t : Bool, 2*(if t then dhi else dhL)≤G.Q.C₁ := by
    intro t
    cases t
    · exact hCL₁
    · exact hC
  have hClip' : ∀ t, G.Q.C₁*(G.E t).ρ≤G.Q.S := by
    intro t
    rw [hRad t]
    exact hClip
  apply firstMode_native_circle_jump_aestronglyMeasurable_of_physical_germs
    G HS Didx hFrames hdidx hcidx hClip'
    ⟨HS.graph.left_end,HS.graph.right_end⟩ hχ true reverse arc child hCenter hρb hCut
  intro w hw hSrc hBadL hBadU hIm
  rw [hTip,hRad true] at hw
  have hBad : w ∉ d8InternalAirySectorInterfaces D G.Q.C₁ (ε^8) := by
    have hh := hBadU
    change w ∉ d8InternalAirySectorInterfaces DUp G.Q.C₁ (G.E true).ρ at hh
    rw [hRad true] at hh
    rw [show d8InternalAirySectorInterfaces DUp G.Q.C₁ (ε^8) =
      d8InternalAirySectorInterfaces D G.Q.C₁ (ε^8) from
        transport_sector_set hTip.symm D] at hh
    exact hh
  exact (firstMode_upper_circle_commonRow_and_parametrix_from_actual_guards
    (u:=u) (h:=h) (R:=R) (lam:=lam) G.Q
    D C hChart hq hd hρ hdhi hC hM HS c hI hw hBad hu hSrc hIm hρ₂R hρ₂S hSmall hAxis).2

end
end Nuttall.DeficitII
