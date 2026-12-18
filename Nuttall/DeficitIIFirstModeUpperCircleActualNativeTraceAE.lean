import Nuttall.DeficitIIFirstModeUpperCircleActualNativeTrace
import Nuttall.DeficitIIFirstModeCircleActualRegularGraphAE

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI PhysicalCutClearance TruncatedDeformation LowerEndpointGraph CurvedRoot LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open LensEndpointAngles
open scoped Topology Matrix BigOperators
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
of the original stopped upper circle cell. -/
theorem firstMode_upper_circle_literal_trace_from_actual_germs_ae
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
    (hInverse : (G.E true).chart.Z = D.Z)
    (hChart : G.F true = fun z => Lc (z-cartPoint a b))
    (hq : 0<q) (hd : 0<d) (hu : 0<u) (hdhi : 0<dhi) (hC : 2*dhi≤G.Q.C₁) (hM : 1<M)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ₂R : 2*ε^8≤G.Q.R) (hρ₂S : G.Q.U*(2*ε^8)≤G.Q.S)
    (hSmall : G.Q.K*(2*ε^8)≤G.Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 G.Q.S, D.Z (-(t:ℂ))∈curvedCut b χ)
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
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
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
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle true=1 ∨ circle true= -1) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (true,.inl arc),child⟩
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

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let Hp := if circle true=1 then Hin w else Hout w
    let Hm := if circle true=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ true (decide (circle true=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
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
  have hReg := firstMode_native_circle_ae_local_graph_and_physical_guards
    (E:=G.E) (N:=G.N) (R:=G.R) Didx hFrames hdidx hcidx hClip'
    ⟨HS.graph.left_end,HS.graph.right_end⟩ true arc child hCenter hρb hCut
    (levels:=(∅ : Set ℝ)) Set.finite_empty
  filter_upwards [hReg] with s hReg
  rcases hReg with ⟨hs,hPt,hSrc,hBadL,hBadU,_,hIm,hLo,hHi,_,hTrans,lo,hi,X,hy,hX,hAt,hRow⟩
  have hBad : A.point s ∉ d8InternalAirySectorInterfaces D G.Q.C₁ (ε^8) := by
    have hh := hBadU
    change A.point s ∉ d8InternalAirySectorInterfaces DUp G.Q.C₁ (G.E true).ρ at hh
    rw [hRad true] at hh
    rw [show d8InternalAirySectorInterfaces DUp G.Q.C₁ (ε^8) =
      d8InternalAirySectorInterfaces D G.Q.C₁ (ε^8) from
        transport_sector_set hTip.symm D] at hh
    exact hh
  exact firstMode_upper_circle_literal_trace_from_actual_germs (h:=h) (R:=R) (lam:=lam)
    G c HS D C hTip hInverse hChart hq hd hu hdhi hC hM hI hρ₂R hρ₂S hSmall hAxis
    hρ hRad hρR hWidth hLower hUpper hOrder hSeparate hUC hClip
    arc child X hRow hy hX hAt hTrans hLo hHi hSrc hIm hBad circle kind hc s hs hPt

end
end Nuttall.DeficitII
