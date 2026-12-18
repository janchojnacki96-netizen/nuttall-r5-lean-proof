import Nuttall.DeficitIIFirstModeRawCDCenteredNativeRep
import Nuttall.DeficitIIFirstModeOuterSquareVerticalContinuity

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Canonical native representation with no exterior-wall assumptions.
The real-axis point on each vertical wall is covered by C123 using the
phase degree n+1, distinct from the row's vector length n+2. -/
theorem c124_canonical_raw_centered_rep_of_native_bands
    (stop : D10ActualStoppedContour) (q n : ℕ)
    {e Xr L η J G Kmax δ : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) {VU WU ZU : Set ℂ}
    (HS : SzegoLocalTubeData S.a S.b Xr L η J G χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) VU WU ZU)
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
    (hI : Integrable (firstModeSourceDensity q (n+2) S.a S.b (4*(q:ℝ)*e) e χ (c81CDCoeff ℓ n i)))
    (RR : D8StoppedArcRefinement stop.N)
    {Lf : Bool → ℂ → ℂ} {r Sf dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (Lf tip)
      (r tip) (Sf tip) (dlo tip) (dhi tip) (K tip))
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
    (∀ j, IntegrableOn (G j) (A j).support volume) →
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
    h z = V.ofLp k + ∑ j, ∫ s in (A j).support, G j s := by
  intro lam ell l H V h W A y G carrier Bad hInt hz hAnal hBands
  have hq : (q:ℝ) ≠ 0 := by
    intro hq
    rw [hq,mul_zero,zero_mul] at hd
    exact (lt_irrefl _) hd
  have hDegree : (q:ℝ)*lam = ((n+1:ℕ):ℝ) := by
    change (q:ℝ)*(((n+1:ℕ):ℝ)/(q:ℝ)) = ((n+1:ℕ):ℝ)
    field_simp
  have hWalls := firstMode_stopped_vertical_walls_continuous
    (R:=S.R) (ρ:=e^8) stop HS hu hd hh hCross haPhys hb₂ hDegree (c81CDCoeff ℓ n i) ell hI HK hMid k
  apply c121_canonical_raw_centered_native_rep stop q n S χ ℓ HS HK hEnds hMid hU i k hu hd hI
    RR D Lip hLip hTip hOut hAxis circle kind Hminus Δ z hInt hz hAnal
  filter_upwards [hBands,hWalls] with T ht hw
  obtain ⟨hT,hZI,hZR,m,Y,hfirst,hlast,hmono,hzero,hzY,PB,hfin,hleft,hright,hReceipts⟩ := ht
  exact ⟨hT,hZI,hZR,m,Y,hfirst,hlast,hmono,hzero,hzY,PB,hfin,hleft,hright,hw,hReceipts⟩

end
end Nuttall.DeficitII
