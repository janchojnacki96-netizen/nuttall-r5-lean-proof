import Nuttall.DeficitIIFirstModeHomogeneousOuterSquare
import Nuttall.DeficitIIFirstModeOuterSquareVerticalContinuity
import Nuttall.DeficitIIFirstModeGrowingSignedSquareBands
import Nuttall.DeficitIIFirstModeNativeCauchyIntegrable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound LensHorizontalOverlap
open scoped Topology BigOperators Interval Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Native representation of the homogeneous row with no smallness
assumption on the moment determinant. The real walls, raw sides,
outer flux and kernel integrability are produced on this exact stop. -/
theorem firstMode_homogeneous_hRep_of_native_bands
    (stop : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart stop.Q (stop.E tip).chart.tip
        (stop.F tip) (F₁ tip) (F₂ tip)
        (stop.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 stop.Q.S →
        (stop.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            stop.E stop.Q (ε^8) χ bank y-χ y| ≤
              (max (stop.Q.c₁/stop.Q.m) 1)*ε^8)
    (hNormalized :
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ᶠ z : ℂ in cocompact ℂ,
          z ∉ range (physicalMomentPoint a b χ) →
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c ell z).1‖
              ≤ C₀/‖z‖ ∧
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c ell z).2‖
              ≤ C₀/‖z‖)
    (hu : 0 < u) (hd : 0 < d)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (p:ℝ))
    (RR : D8StoppedArcRefinement stop.N)
    {Lc : Bool → ℂ → ℂ} {r SD dlo dhi KD : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (Lc tip)
      (r tip) (SD tip) (dlo tip) (dhi tip) (KD tip))
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (stop.N bank i).closedSource)
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (stop.E t).o=if t then I else -I)
    (hClipped : ∀ tip : Bool, curvedCut b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex stop.E stop.N RR → ℝ → D8Row)
    (Δ : D8StoppedArcIndex stop.E stop.N RR → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2) :
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let h := fun w => (H w).ofLp k
    let W := fun w => h w/(w-z)
    let A := d10StoppedSource stop.E stop.N RR
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier stop.E stop.N RR D stop.Q.C₁ b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ)
    (∀ j, MemLp (Hminus j) 2 ((volume : Measure ℝ).restrict (A j).support)) →
    (∃ JBound : ℝ, ∀ j, ∀ᵐ s ∂volume.restrict (A j).support, ‖Δ j s‖ ≤ JBound) →
    (∀ j, AEStronglyMeasurable (Δ j) (volume.restrict (A j).support)) →
    z ∉ carrier →
    (∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ h w) →
    (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2) → ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧
        (0:ℝ) ∈ Set.range Y ∧ z.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates stop.E stop.N RR Y T carrier,
          let C := fun y => graphHorizontal W y (-T) T
          (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) ∧
          D8StoppedSquareBandReceipts P h circle kind Hminus Δ z k) →
    h z = ∑ j, ∫ s in (A j).support, G j s := by
  intro H h W A y G carrier Bad hH hB hMeas hz hAnal hBands
  obtain ⟨JBound,hBound⟩ := hB
  have hInt := firstMode_native_cauchy_integrable_off_augmented_carrier stop.E stop.N RR
    D stop.Q.C₁ b χ circle kind Hminus Δ hz k hH hBound hMeas
  have hOuter := firstMode_homogeneous_outer_square_conditions stop c ell F₁ F₂ Z₁ C hρ hSmall
    hAxis HK HS hMid hNormalized hu hd hI hEnds z k
  have hWalls := firstMode_stopped_vertical_walls_continuous (R:=R) (ρ:=ε^8) stop
    HS hu hd hh hCross haPhys hb₂ hDegree c ell hI HK hMid k
  have hAll := firstMode_centered_hRep_of_growing_signed_square_bands H (0:D8Row)
    stop.E a b χ stop.N RR D stop.Q.C₁ Lip hLip hTip hOut hEnds hClipped circle kind Hminus Δ z k
  have hFlux : Tendsto (c113SquareFlux (fun w => h w-(0:D8Row).ofLp k) z) atTop (𝓝 0) := by
    simpa using hOuter.1
  have h' := hAll hInt hFlux hOuter.2 hz hAnal
  have hres : h z = (0:D8Row).ofLp k + ∑ j, ∫ s in (A j).support, G j s := by
    apply h'
    filter_upwards [hBands,hWalls] with T ht hw
    obtain ⟨hT,hZI,hZR,m,Y,hfirst,hlast,hmono,hzero,hzY,PB,hfin,hleft,hright,hReceipts⟩ := ht
    exact ⟨hT,hZI,hZR,m,Y,hfirst,hlast,hmono,hzero,hzY,PB,hfin,hleft,hright,hw,hReceipts⟩
  simpa using hres

end
end Nuttall.DeficitII
