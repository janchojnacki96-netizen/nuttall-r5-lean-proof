import Nuttall.DeficitIIFirstModeUpperCircleActualNativeTraceAE
import Nuttall.DeficitIIFirstModeLowerCircleActualNativeTraceAE

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI PhysicalCutClearance TruncatedDeformation LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open LensEndpointAngles
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section

set_option maxHeartbeats 5500000 in
/-- Exact ordinary bank limits and the oriented jump indexed uniformly
by the two actual endpoint circles, with the same gauge and stop. -/
theorem firstMode_circle_literal_traces_from_actual_germs_ae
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
    (hTipL : (G.E false).chart.tip = cartPoint a (-b))
    (hInverseL : (G.E false).chart.Z = DL.Z)
    (hInverseU : (G.E true).chart.Z = DU.Z)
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
    (hSeparate : ∀ t : Bool, 2*ε^8 < ‖(G.E t).chart.tip-(G.E (!t)).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8<G.Q.S)
    (hFrames : Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope)
    (hCenter : ∀ t : Bool, (G.E t).chart.tip = d8CircleCenter a b t)
    (hρb : ∀ t : Bool, (G.E t).ρ ≤ b)
    (hCut : ∀ t : Bool, ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(G.E t).chart.tip‖=(G.E t).ρ}={z})
    (hTipU : (G.E true).chart.tip = cartPoint a b)
    (tip : Bool) (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl arc))).count)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle tip=1 ∨ circle tip= -1) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (tip,.inl arc),child⟩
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

    let PL := if tip then PU else lowerParametrixReflection PU

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion tip (G.F tip z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    let H := fun z => (firstModeStoppedH
      G q p a b u h R lam d ε (ε^8)
      χ c ell z).ofLp

    let Hp := if circle tip=1 then Hin w else Hout w
    let Hm := if circle tip=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ tip (decide (circle tip=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
  cases tip
  · have hSep : 2*ε^8 < ‖(G.E false).chart.tip-(G.E true).chart.tip‖ := by
      simpa only [Bool.not_false] using hSeparate false
    simpa only [Bool.false_eq_true,if_false] using
      firstMode_lower_circle_literal_trace_from_actual_germs_ae (h:=h) (R:=R) (lam:=lam)
        G c HS hd hu hI DU DL CUp CLow hTipL hInverseL hCU hCL
        hq hdU hdL hCU₁ hCL₁ hM hInv hEven hρ₂R hρ₂S hSmall hAxisU hAxisL
        hρ hRad hρR hWidth hLower hUpper hOrder hSep hUC hClip hFrames
        (hCenter false) (hρb false) (hCut false) hTipU arc child circle kind hc
  · have hSep : 2*ε^8 < ‖(G.E true).chart.tip-(G.E false).chart.tip‖ := by
      simpa only [Bool.not_true] using hSeparate true
    let DLow : PhysicalEndpointInverseCertificate (G.E false).chart.tip LL G.Q.R G.Q.S dlL dhL G.Q.K :=
      hTipL.symm ▸ DL
    simpa only [if_true] using
      firstMode_upper_circle_literal_trace_from_actual_germs_ae (h:=h) (R:=R) (lam:=lam)
        G c HS DU CUp hTipU hInverseU hCU hq hd hu hdU hCU₁ hM hI hρ₂R hρ₂S
        hSmall hAxisU hρ hRad hρR hWidth hLower hUpper hOrder hSep hUC hClip.le hFrames
        (hCenter true) (hρb true) (hCut true) DLow hdL hCL₁ arc child circle kind hc

end
end Nuttall.DeficitII
