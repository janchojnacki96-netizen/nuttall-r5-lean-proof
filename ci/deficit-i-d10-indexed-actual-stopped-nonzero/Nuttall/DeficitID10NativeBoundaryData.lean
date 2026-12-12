import Nuttall.DeficitICauchyNativeD9LiteralDensitySequence
import Nuttall.DeficitICauchyActualStoppedLipSources

/-! The first-order terminal point interface, on the same native
physical stopped contour and coefficient-indexed H. The data record
contains the existing D9 non-representation premises; its literal
finite-face Cauchy identity is the one extra callback. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar CurvedRoot RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open HomogeneousRow
open scoped Topology Matrix Matrix.Norms.Operator BigOperators

set_option autoImplicit false

abbrev D10NativeParentFamily :=
  Bool → D8StoppedLipParent → CauchyAnalyticSource

abbrev d10StoppedSource
    (E : Bool → CauchyLensEndpointAssemblyData) (N : D10NativeParentFamily)
    (R : D8StoppedArcRefinement N) :=
  CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)

abbrev d10StoppedOrientation
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : D8StoppedArcIndex E N R) : ℝ :=
  d8StoppedContourOrientation circle kind i.1

abbrev d10StoppedProbe
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ r : ℝ) (i : D8StoppedArcIndex E N R) (s : ℝ) : ℂ :=
  (d10StoppedSource E N R i).point s +
    ((((d10StoppedOrientation circle kind i * τ) * r : ℝ) : ℂ) * I) *
      (d10StoppedSource E N R i).tangent s

/-- No Cauchy representation is a field: it is supplied separately on
these literal sources with this same Hminus and Δ. This record does not
construct the non-representation receipts on the physical contour. -/
structure D10NativeBoundaryData
    (E : Bool → CauchyLensEndpointAssemblyData) (N : D10NativeParentFamily)
    (R : D8StoppedArcRefinement N) (q ρ b : ℝ)
    (Sasm : Set ℂ) (H : ℂ → D8Row) where
  circle : Bool → ℝ
  kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection
  hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1
  T : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N R)
  aL : ℝ
  aV : ℝ
  Ap : ℝ
  Am : ℝ
  BL : ℝ
  BV : ℝ
  C : ℝ
  B : ℝ
  certificate : D8StoppedArcMatrixCertificate E N R circle kind ((C^2*B)*(ρ^2)⁻¹) T
  hq : 0 < q
  hL : 1 ≤ Real.log q
  hb : 0 < b
  hAp : 0 ≤ Ap
  hBL : 0 ≤ BL
  hBV : 0 ≤ BV
  hradius : ρ = 1/(Real.log q)^2 ∨ ρ = 1/(Real.log q)^3
  haL : b/Real.log q ≤ aL
  haV : b/Real.log q ≤ aV
  hthreshold : 40320 ≤ b*Real.log q
  hlarge : 87178291200 * (2*Real.sqrt 2*(C^2*B)*d9JumpConstant Ap Am BL BV) ≤ (Real.log q)^2
  κ : ℕ → ℝ
  hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))
  Hplus : D8StoppedArcIndex E N R → ℝ → D8Row
  Hminus : D8StoppedArcIndex E N R → ℝ → D8Row
  Δ : D8StoppedArcIndex E N R → ℝ → D8JumpMatrix
  hCases : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
    d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖
  hAnch : ∀ i j, i ≠ j → ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
    (d10StoppedSource E N R i).point s ∉ (d10StoppedSource E N R j).closedSource
  hMiss : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
    ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ∀ᶠ h in 𝓝[>] (0:ℝ), d10StoppedProbe circle kind τ h i s ∉ Sasm
  hFin : ∀ i, MemLp (Hminus i) 2 (volume.restrict (d10StoppedSource E N R i).support)
  hMeas : ∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (d10StoppedSource E N R i).support)
  hPlus : ∀ i k, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support, Tendsto
    (fun n => (H (d10StoppedProbe circle kind 1 (κ n) i s)).ofLp k)
    atTop (𝓝 ((Hplus i s).ofLp k))
  hMinus : ∀ i k, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support, Tendsto
    (fun n => (H (d10StoppedProbe circle kind (-1) (κ n) i s)).ofLp k)
    atTop (𝓝 ((Hminus i s).ofLp k))
  hJump : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ (d10StoppedSource E N R i).support →
    Hplus i s = d8RowMul (Hminus i s) (1+Δ i s)

/-- Exact finite-face representation to discharge, including the
kernel, measure, orientation and literal native density. -/
def D10NativeBoundaryData.LiteralRepresentation
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ → D8Row}
    (D : D10NativeBoundaryData E N R q ρ b Sasm H) : Prop :=
  ∀ (k : Fin 2) z, z ∉ Sasm → (H z).ofLp k =
    ∑ j, ∫ s in (d10StoppedSource E N R j).support,
      (cauchyArcCauchyScale (d10StoppedOrientation D.circle D.kind j : ℂ) *
        ((d10StoppedSource E N R j).tangent s/((d10StoppedSource E N R j).point s-z))) *
        (d8RowMul (D.Hminus j s) (D.Δ j s)).ofLp k

set_option maxHeartbeats 1000000 in
theorem D10NativeBoundaryData.zero_of_literalRepresentation
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ b : ℝ} {Sasm : Set ℂ} {H : ℂ → D8Row}
    (D : D10NativeBoundaryData E N R q ρ b Sasm H) (hRep : D.LiteralRepresentation) :
    ∀ z ∉ Sasm, H z = 0 :=
  (d9StoppedArcAssemble_literalDensity_vanish_along_sequence_of_manuscript E N R
    D.circle D.kind D.hCircle D.T D.certificate D.hq D.hL D.hb
    D.hAp D.hBL D.hBV D.hradius D.haL D.haV D.hthreshold D.hlarge D.κ D.hκ
    Sasm H D.Hplus D.Hminus D.Δ D.hCases D.hAnch D.hMiss D.hFin D.hMeas hRep
    D.hPlus D.hMinus D.hJump).1

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10NativeBoundaryData.zero_of_literalRepresentation
