import Nuttall.DeficitIIFirstModeRawCDNativeWeightedSource
import Nuttall.DeficitIIFirstModeAnalyticNonrealSignedAtlas

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open scoped Topology BigOperators Interval Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Canonical centered formula with off-carrier analyticity produced by
the same physical signed atlas rather than assumed for the row. -/
theorem c127_canonical_raw_centered_rep_of_signed_geometry
    (stop : D10ActualStoppedContour) (q n : ℕ)
    {e Xr L η J G Kmax δ M dloU dhiU dloL dhiL μ : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) {ZU : Set ℂ}
    (HS : SzegoLocalTubeData S.a S.b Xr L η J G χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) (physicalCutTube (curvedCut S.b χ) (M*e^8)) (firstModeLogDomain (4*(q:ℝ)*e)) ZU)
    (HK : PhysicalCutGeometry S.a δ Kmax (curvedCut S.b χ))
    (hEnds : χ (-S.b)=S.a ∧ χ S.b=S.a)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-S.b) S.b ∧
      ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (e^8) χ bank y-χ y| ≤
        max (stop.Q.c₁/stop.Q.m) 1*e^8)
    (hU : Tendsto (fun w : ℂ => (fun i j => (c81NormalizedCDRow q n S χ ℓ i w).ofLp j :
      Matrix (Fin 2) (Fin 2) ℂ))
      (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint S.a S.b χ))ᶜ)) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (i k : Fin 2)
    (hu : 0 < S.u) (hd : 0 < 4*(q:ℝ)*e)
    (hh : 0 < S.h) (hCross : 0 < χ 0) (haPhys : S.a = S.u-S.h) (hb₂ : S.b^2 = 4*S.u*S.h)
    (hq : 0 < q) (he : 0 < e) (hWeight : 144 ≤ 4*(q:ℝ)*e)
    (heM : e*(|S.a|+1) ≤ 2) (hL : 0 ≤ L)
    (hχ : ContinuousOn χ (Icc (-S.b) S.b))
    (hSlope : ∀ y ∈ Ioo (-S.b) S.b, |deriv χ y| ≤ L)
    (hCutSlit : curvedCut S.b χ ⊆ Complex.slitPlane)
    (RR : D8StoppedArcRefinement stop.N)
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip
      (Lc tip) stop.Q.R stop.Q.S (if tip then dloU else dloL)
      (if tip then dhiU else dhiL) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hF : ∀ tip, stop.F tip = fun z => Lc tip (z-(stop.E tip).chart.tip))
    (hRadius : ∀ t : Bool, (stop.E t).ρ=e^8)
    (hM : 1 < M)
    (hdhiU : 0 < dhiU) (hdhiL : 0 < dhiL) (hCU : 2*dhiU ≤ stop.Q.C₁) (hCL : 2*dhiL ≤ stop.Q.C₁)
    (hρR : 2*(e^8) ≤ stop.Q.R) (hρS : stop.Q.U*(2*(e^8)) ≤ stop.Q.S) (hSmall : stop.Q.K*(2*(e^8)) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxisDir : μ*‖(D true).Z₁ 0‖≤(-(D true).Z₁ 0).re) (hOutSmall : stop.Q.K*(2*(e^8))<μ/stop.Q.V)
    (hCut : stop.Q.C₁*(e^8) < stop.Q.S)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (hρmax : (e^8) ∈ Ioc 0 stop.Q.ρmax) (hρb : (e^8) < S.b) (hC₁ : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hPad : stop.Q.V*(stop.Q.c₁*(e^8)) ≤ d8AxisFixedWidth stop.Q)
    (hWidth : stop.Q.c₁*(e^8) ≤ (stop.Q.t₁-stop.Q.t₀)/2)
    (hMOuter : max 1 (max (stop.Q.V*(2*stop.Q.C₁)) (stop.Q.c₁/stop.Q.m)) < M)
    (hAxisK : ∀ (tip : Bool) t, t ∈ Icc 0 stop.Q.S → (stop.E tip).chart.Z (-(t:ℂ)) ∈ curvedCut S.b χ)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*(e^8))) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*(e^8))+stop.Q.V*((stop.Q.V*(stop.Q.c₁*(e^8)))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hRight : ∀ y∈Ioo (-S.b) S.b, S.a<χ y) (hEven : ∀ y∈Icc (-S.b) S.b, χ (-y)=χ y)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier stop.E false bank ∪ d8StoppedCollarCarrier stop.E true bank) ∪
        ⋃ i, (stop.N bank i).closedSource)
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint S.a (if t then S.b else -S.b))
    (hOut : ∀ t : Bool, (stop.E t).o=if t then I else -I)
    (hAxis : ∀ tip : Bool, curvedCut S.b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex stop.E stop.N RR → ℝ → D8Row)
    (Δ : D8StoppedArcIndex stop.E stop.N RR → ℝ → D8JumpMatrix) (z : ℂ) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let H := fun w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    let V : D8Row :=
      WithLp.toLp 2 (fun j => l⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
    let h := fun w => (H w).ofLp k
    let W := fun w => h w/(w-z)
    let A := d10StoppedSource stop.E stop.N RR
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier stop.E stop.N RR D stop.Q.C₁ S.b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint S.a S.b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ)
    let yL := d8ActualStoppedLensSeam stop.E stop.Q false
    let yU := d8ActualStoppedLensSeam stop.E stop.Q true
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (e^8) χ
    (∀ j, MemLp (Hminus j) 2 ((volume : Measure ℝ).restrict (A j).support)) →
    (∃ JBound : ℝ, ∀ j, ∀ᵐ s ∂volume.restrict (A j).support, ‖Δ j s‖ ≤ JBound) →
    (∀ j, AEStronglyMeasurable (Δ j) (volume.restrict (A j).support)) →
    z ∉ carrier →
    yL < yU →
    (∀ y ∈ Icc yL yU, ∀ bank : Bool, cartPoint (g bank y) y ∈ Lip bank) →
    (∀ (w : ℂ) (tip bank : Bool), (if tip then yU < w.im else w.im < yL) →
      (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖ →
      d8ActualStoppedEndpointChartRegion stop.E stop.Q stop.F tip w →
      (stop.F tip w).arg = endpointSignedLipAngle tip bank (lensTurnAngleAtSq (e^8) stop.Q.c₁ stop.Q.C₁) (‖stop.F tip w‖^2) →
      w ∈ Lip bank) →
    (∀ y ∈ Icc yL yU, ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y) →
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
    h z = V.ofLp k + ∑ j, ∫ s in (A j).support, G j s := by
  intro lam ell l H V h W A y G carrier Bad yL yU g hH hB hMeas hz hOrder hRail hAng hCont hBands
  have hw := firstMode_weightedSource_integrable hq hWeight he S.b_pos heM hL hχ hEnds
    hSlope hCutSlit (c81CDCoeff ℓ n i) 0
  have hI : Integrable (firstModeSourceDensity
      q (n+2) S.a S.b (4*(q:ℝ)*e) e χ (c81CDCoeff ℓ n i)) := by
    simpa only [pow_zero,one_mul,firstModeSourceDensity] using hw
  have hAnal : ∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ h w := by
    intro w hOff hIm
    exact firstMode_stopped_H_analytic_off_same_signed_charts_nonreal
      (h:=S.h) (R:=S.R) (lam:=lam) stop F₁ F₂ hq (c81CDCoeff ℓ n i)
      hTip D C hZ hF hRadius hρmax.1 S.b_pos hu hM hdhiU hdhiL hCU hCL hρR hρS hSmall
      hμ hAxisDir hOutSmall hCut hInv hRight hEven stop.N RR Lip hLip hρmax hρb hC₁ hPad
      hWidth hMOuter hAxisK hTiny hOffset hCentral hd HS hI hIm hOff ell k
      hOrder hMid hRail (hAng w) (hCont w.im)
  exact c126_canonical_raw_centered_rep_of_weighted_source stop q n S χ ℓ HS HK hEnds hMid hU i k hu hd
    hh hCross haPhys hb₂ hq he hWeight heM hL hχ hSlope hCutSlit RR D Lip hLip hTip hOut hAxis circle kind Hminus Δ z
    hH hB hMeas hz hAnal hBands

end
end Nuttall.DeficitII
