import Nuttall.DeficitIIFirstModeHomogeneousNativeBands
import Nuttall.DeficitIIFirstModeAugmentedD9Data

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound LensHorizontalOverlap
open scoped Topology BigOperators Interval Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Homogeneous Cauchy representation and D9 vanishing of the same
stopped row. The jump size needed for integrability is produced from
the contraction budget, and no nonzero determinant is assumed. -/
theorem firstMode_homogeneous_vanish_of_native_bands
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
    {Lc : Bool → ℂ → ℂ} {r SD dlo dhi KD : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (Lc tip)
      (r tip) (SD tip) (dlo tip) (dhi tip) (KD tip))
    (hTip : ∀ t : Bool, (stop.E t).chart.tip=cartPoint a (if t then b else -b))
    (hClipped : ∀ tip : Bool, curvedCut b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    (B₉ : FirstModeAugmentedD9Data stop (q:ℝ) (ε^8)
      (⋃ t, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D stop.Q.C₁ b χ t)
      (firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell)) :
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let A := d10StoppedSource stop.E stop.N stop.R
    let y := fun j s => ((A j).point s).im
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D stop.Q.C₁ b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) stop.Q.C₁ (stop.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) stop.Q.C₁ (stop.E true).ρ)
    (∀ k : Fin 2, ∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ (fun w => (H w).ofLp k) w) →
    (∀ (z : ℂ) (k : Fin 2), z ∉ carrier →
      let h := fun w => (H w).ofLp k
      let W := fun w => h w/(w-z)
      (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2) → ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧
        (0:ℝ) ∈ Set.range Y ∧ z.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates stop.E stop.N stop.R Y T carrier,
          let C := fun y => graphHorizontal W y (-T) T
          (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) ∧
          D8StoppedSquareBandReceipts P h B₉.circle B₉.kind B₉.Hminus B₉.Δ z k)) →
    ∀ z ∉ carrier, H z = 0 := by
  intro H A y carrier Bad hAnal hBands
  apply B₉.vanish
  intro k z hz
  exact firstMode_homogeneous_hRep_of_native_bands stop c ell F₁ F₂ Z₁ C
    hρ hSmall hAxis HK HS hMid hNormalized hu hd hI hEnds hh hCross haPhys hb₂
    hDegree stop.R D stop.Lip stop.hLip hTip stop.hOut hClipped B₉.circle B₉.kind
    B₉.Hminus B₉.Δ z k B₉.hFin B₉.jump_bound B₉.hMeas hz (hAnal k) (hBands z k hz)

end
end Nuttall.DeficitII
