import Nuttall.DeficitIIFirstModeLowerCircleActualNativeTrace
import Nuttall.DeficitIIFirstModeCircleActualRegularGraphAE

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI PhysicalCutClearance TruncatedDeformation LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open LensEndpointAngles
open scoped Topology Matrix BigOperators ComplexConjugate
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
/-- The two probed native traces and their jump at almost every parameter
of the original stopped lower circle cell. -/
theorem firstMode_lower_circle_literal_trace_from_actual_germs_ae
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
    (hInverse : (G.E false).chart.Z = DL.Z)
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
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8<G.Q.S)
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hCenter : (G.E false).chart.tip = d8CircleCenter a b false)
    (hρb : (G.E false).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E false).chart.tip‖=(G.E false).ρ}={z})
    (hTipU : (G.E true).chart.tip = cartPoint a b)
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (false,.inl arc))).count)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle false=1 ∨ circle false= -1) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (false,.inl arc),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ∀ᵐ s ∂volume.restrict A.support,
    let w := A.point s
    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let PL := lowerParametrixReflection PU

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion false (G.F false z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let Hp := if circle false=1 then Hin w else Hout w
    let Hm := if circle false=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ false (decide (circle false=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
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
  have hReg := firstMode_native_circle_ae_local_graph_and_physical_guards
    (E:=G.E) (N:=G.N) (R:=G.R) Didx hFrames hdidx hcidx hClip'
    ⟨HS.graph.left_end,HS.graph.right_end⟩ false arc child hCenter hρb hCut
    (levels:=(∅ : Set ℝ)) Set.finite_empty
  filter_upwards [hReg] with s hReg
  rcases hReg with ⟨hs,hPt,hSrc,hBadL,hBadU,_,hIm,hLo,hHi,_,hTrans,lo,hi,X,hy,hX,hAt,hRow⟩
  have hBad : A.point s ∉ d8InternalAirySectorInterfaces DL G.Q.C₁ (ε^8) := by
    have hh := hBadL
    change A.point s ∉ d8InternalAirySectorInterfaces DLow G.Q.C₁ (G.E false).ρ at hh
    rw [hRad false] at hh
    rw [show d8InternalAirySectorInterfaces DLow G.Q.C₁ (ε^8) =
      d8InternalAirySectorInterfaces DL G.Q.C₁ (ε^8) from
        transport_sector_set hTip.symm DL] at hh
    exact hh
  exact firstMode_lower_circle_literal_trace_from_actual_germs (h:=h) (R:=R) (lam:=lam)
    G c HS hd hu hI DU DL CUp CLow hTip hInverse hCU hCL hq hdU hdL hCU₁ hCL₁ hM hInv hEven hρ₂R hρ₂S hSmall hAxisU hAxisL
    hρ hRad hρR hWidth hLower hUpper hOrder hSeparate hUC hClip
    arc child X hRow hy hX hAt hTrans hLo hHi hSrc hIm hBad circle kind hc s hs hPt

end
end Nuttall.DeficitII
