import Nuttall.DeficitIIFirstModeLowerRightCircleNativeTrace
import Nuttall.DeficitIIFirstModeLowerLeftCircleNativeTrace
import Nuttall.DeficitIIFirstModeLowerCircleActualCommonGerms

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI PhysicalCutClearance TruncatedDeformation LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar LensHorizontalOverlap SzegoLocalTubeBound Airy Airy.Saddle
open scoped Topology Matrix BigOperators ComplexConjugate
noncomputable section

set_option maxHeartbeats 4600000 in
/-- Exact probed values and jump on both lower half circles, with
ordinary matrix germs supplied by the actual signed charts. -/
theorem firstMode_lower_circle_literal_trace_from_actual_germs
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
    (arc : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (false,.inl arc))).count)
    (X : ℝ → ℝ)
    {lo hi : ℝ}
    (hRow : ∀ y∈Ioo lo hi,
      cartPoint (X y) y∈
        (CauchyPhysicalNativeCells.physicalSource
          (d8StoppedArcParents G.E G.N G.R)
          (⟨Sum.inl (false,.inl arc),child⟩ : D8StoppedArcIndex G.E G.N G.R)).closedSource)
    {w : ℂ}
    (hwY : w.im∈Ioo lo hi)
    (hX : ContinuousAt X w.im)
    (hAt : w.re=X w.im)
    (hTrans : w.re≠(G.E false).chart.tip.re)
    (hLo : w.im≠
      (G.E false).chart.tip.im-(G.E false).ρ)
    (hHi : w.im≠
      (G.E false).chart.tip.im+(G.E false).ρ)
    (hSrc : w∉range (physicalMomentPoint a b χ))
    (hIm : w.im≠0)
    (hBad : w∉d8InternalAirySectorInterfaces DL G.Q.C₁ (ε^8))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hc : circle false=1 ∨ circle false= -1) (s : ℝ)
    (hs : s∈(G.E false).support (.inl arc))
    (hPt : (G.E false).point (.inl arc) s=w) :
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

    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inl (false,.inl arc),child⟩
    let Hp := if circle false=1 then Hin w else Hout w
    let Hm := if circle false=1 then Hout w else Hin w
    let Δ := firstModeStoppedCircleJump G q a b u h R lam d ε χ false (decide (circle false=1)) w-1
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hp.ofLp)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) v i s)) (𝓝[>] (0:ℝ)) (𝓝 (Hm.ofLp)) ∧
    Hp=d8RowMul Hm (1+Δ) := by
  classical
  intro ell φ PU PL S Hin Hout H i Hp Hm Δ
  have C' : Chart G.Q (G.E false).chart.tip (G.F false) L₁ L₂
      (G.E false).chart.Z DL.Z₁ (-1) := by rw [hTip,hInverse]; exact CLow
  have hSphere := actual_stopped_atlas_native_circle_row_sphere G.E G.N G.R i false arc rfl X hRow
  have hCart : cartPoint (X w.im) w.im = w := by
    apply Complex.ext
    · rw [cartPoint_re,←hAt]
    · exact cartPoint_im _ _
  have hw := hSphere w.im hwY
  rw [hCart,hTip,hRad false] at hw
  have hR₁ : ε^8 ≤ G.Q.R := by linarith only [hρ,hρ₂R]
  have hS₁ : G.Q.U*ε^8 ≤ G.Q.S :=
    (mul_le_mul_of_nonneg_left (show ε^8 ≤ 2*ε^8 by linarith only [hρ]) G.Q.U_pos.le).trans hρ₂S
  obtain ⟨_,hSlit,hPos,hNeg,hDom⟩ :=
    firstMode_circle_chart_and_log_guards G.Q DL CLow hCL hρ hdL hCL₁ hM HS hAxisL
      hR₁ hS₁ hw hBad
  have hG := firstMode_lower_circle_commonRow_and_parametrix_from_actual_guards
    (u:=u) (h:=h) (R:=R) (lam:=lam) G.Q DU DL CUp CLow hCU hCL hq hd hρ hdU hdL
    hCU₁ hCL₁ hM HS c hI hw hBad hEven hInv hClip hu hSrc hIm hρ₂R hρ₂S hSmall hAxisU hAxisL
  have hPL : ContinuousAt PL w := hG.2.1
  have hUnitL : IsUnit (PL w) := hG.2.2
  have hPLa : ContinuousAt PL (conj (conj w)) := by simpa only [conj_conj] using hPL
  have hUnitLa : IsUnit (PL (conj (conj w))) := by simpa only [conj_conj] using hUnitL
  have hU := firstMode_circle_reflected_parametrix_continuousAt_and_unit PL hPLa hUnitLa
  have hRefl : lowerParametrixReflection PL = PU := by
    funext z
    ext j k
    simp [PL,lowerParametrixReflection]
  rw [hRefl] at hU
  rcases lt_or_gt_of_ne hTrans with hSide|hSide
  · exact firstMode_lower_left_circle_literal_native_trace G c HS hd hu hI C' hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate hUC hClip.le arc child X hRow hwY hX hAt hSide
      hLo hHi hSrc hIm hDom hSlit hPos hNeg circle kind hc s hs hPt hU.1 hU.2
  · exact firstMode_lower_right_circle_literal_native_trace G c HS hd hu hI C' hρ hRad hρR hWidth
      hLower hUpper hOrder hSeparate hUC hClip.le arc child X hRow hwY hX hAt hSide
      hLo hHi hSrc hIm hDom hSlit hPos hNeg circle kind hc s hs hPt hU.1 hU.2

end
end Nuttall.DeficitII
