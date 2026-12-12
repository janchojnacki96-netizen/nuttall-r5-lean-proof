import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitID10SameExteriorTerminal

/-! The terminal nonzero implication uses one literal stopped H for
each vector c: the native D9 family uses this H, and exterior agreement
comes from the same actual stopped selector rather than a second H. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar CurvedRoot RightStripGlobalGraphEnds TruncatedDeformation
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open HomogeneousRow
open scoped Topology Matrix

set_option autoImplicit false

def D10LiteralMomentZero (q p : ℕ) (a b d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) : Prop :=
  ∀ j < p,
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0

/-- Same geometric source for both the terminal exterior agreement
and the full native D9 family. These are fixed before c is chosen. -/
structure D10ActualStoppedContour where
  E : Bool → CauchyLensEndpointAssemblyData
  N : D10NativeParentFamily
  R : D8StoppedArcRefinement N
  Lip : Bool → Set ℂ
  hLip : ∀ bank, Lip bank =
    (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
    ⋃ i, (N bank i).closedSource
  hOut : ∀ tip, (E tip).o = if tip then I else -I
  Q : Scales
  F : Bool → ℂ → ℂ
  Sasm : Set ℂ
  hSasm : Sasm = (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)

abbrev D10ActualStoppedContour.H (G : D10ActualStoppedContour)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (ell : ℂ) :
    (Fin p → ℂ) → ℂ → D8Row :=
  fun c => d8ActualStoppedH G.E G.Q G.F q p a b u h R lam d ε ρ χ c ell

/-- The remaining local task, for each actual nonzero singular vector:
produce the verified D9 boundary/certificate data and the literal
representation of exactly that same native density. The positive numerical
slack `β` in the D9 contraction budget need not equal the physical
half-height `b`. No endpoint or outer branch is selected here. -/
def D10ActualStoppedContour.LiteralBoundaryReceipts
    (G : D10ActualStoppedContour) (q p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (ell : ℂ) : Prop :=
  ∀ c : Fin p → ℂ, c ≠ 0 → D10LiteralMomentZero q p a b d ε χ c →
    ∃ β : ℝ, ∃ D : D10NativeBoundaryData G.E G.N G.R (q : ℝ) ρ β G.Sasm
      (G.H q p a b u h R lam d ε ρ χ ell c),
      D.LiteralRepresentation

set_option maxHeartbeats 1200000 in
theorem D10ActualStoppedContour.wronskian_ne_zero_of_literalBoundaryReceipts
    (G : D10ActualStoppedContour)
    {q : ℕ} (hq : 0 < q) (p : ℕ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) {a b u h R Xr δ L M : ℝ} :
    let X := Real.pi*Real.exp (4*t)
    let lam := (p:ℝ)/(q:ℝ)
    let ε := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let χ := closedZeroCoordinate a b u h R lam ε Xr
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    G.LiteralBoundaryReceipts q p a b u h R lam d ε ρ χ ell →
    wronskian (psi (2*q)) p t ≠ 0 := by
  intro X lam ε d ρ χ Kmax U ell HT HS hReady
  refine d10_actual_mellin_tube_wronskian_ne_zero_of_same_H_receipts
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq p t hX G.Sasm (G.H q p a b u h R lam d ε ρ χ ell) HT HS ?_
  intro c hc hMom
  obtain ⟨β,D,hRep⟩ := hReady c hc hMom
  refine ⟨D.zero_of_literalRepresentation hRep, ?_⟩
  exact d8ActualStoppedH_real_raw_none_of_native_carrier G.E G.N G.R G.Lip
    G.hLip G.hOut G.Q G.F q p a b u h R lam d ε ρ χ HS.graph.graph_cont c ell G.hSasm

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.wronskian_ne_zero_of_literalBoundaryReceipts
