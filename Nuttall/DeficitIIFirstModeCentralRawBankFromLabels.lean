import Nuttall.DeficitIIFirstModeCentralRawBankFromCarrier
import Nuttall.DeficitIIFirstModeMiddleStrictTipHeights

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open LensPhysicalOrientation LensHorizontalOverlap LensEndpointAngles
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The selected native central atlas supplies the carrier and strict
tip-height guards of the literal compact bank theorem. The same offset
ρ is retained in the label geometry, metric tube and real margin. -/
theorem firstMode_native_central_raw_bank_memLp_of_labels
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K l r ρ S : ℝ} {χ : ℝ → ℝ}
    {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hρ : 0 < ρ) (hS : ρ < S)
    (hCross : 0 < χ 0-ρ)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (child : Fin (G.R right (Sum.inr none)).cells.count)
    (g : Bool → Bool → ℝ → ℝ) (stopL stopU : Bool → ℝ)
    (hLabel : ∀ side,
      let q := G.Q
      let ω := d8AxisFixedWidth q
      let ZL := (G.E false).chart.Z
      let ZU := (G.E true).chart.Z
      let yL := (ZL (-(q.t₀:ℂ))).im
      let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
      D8StoppedLipLabelCarriers (G.N side) ZL ZU ρ q.c₁ q.C₁
        (stopL side) (stopU side) (endpointLensUpper false side) (endpointLensUpper true side)
        (g side false) (fun y => χ y+sideSign side*ρ) (g side true)
        (yL+ω) (yL+4*ω) (-(yU+4*ω)) (-(yU+ω)))
    (hLower : -b ≤ ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo G ≤ c64CentralHi G) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr none),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ContinuousOn A.point (Icc l r) →
    (∀ s∈Icc l r, A.point s ∈ A.closedSource) →
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
        (upperVerticalGConstant a u h R lam ε) tag (A.point s)
      ContinuousOn bank (Icc l r) ∧ MemLp bank 2 (volume.restrict (Icc l r)) := by
  obtain ⟨hCentral,_⟩ := c107_middle_carriers_from_stopped_labels G ρ χ g stopL stopU hLabel
  obtain ⟨⟨hLo,hHi⟩,_⟩ := firstMode_native_central_splice_strict_tip_heights G hLower hUpper hOrder
  exact firstMode_native_central_raw_bank_memLp_of_carrier G HS hu hh hd hρ hS hCross
    haPhys hb₂ hDegree c hI right child (hCentral right) hLo hHi

end
end Nuttall.DeficitII
