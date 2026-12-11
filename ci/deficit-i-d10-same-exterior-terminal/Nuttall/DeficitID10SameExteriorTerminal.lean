import Nuttall.DeficitID10ActualExteriorContradiction
import Nuttall.DeficitICauchyActualRawNoneExteriorTuple
import Nuttall.DeficitIMellinPhysicalMomentRegularity
import Nuttall.DeficitIPhysicalUpperVerticalGSum

/-! Conditional terminal assembly on the actual §9 Mellin tube.
The checked D1 producer chooses the nonzero kernel vector once.
Both the D9 output and the literal real-tail agreement must be
provided for the very same coefficient-indexed H. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.HomogeneousRow
open scoped Topology Matrix

set_option autoImplicit false

/-- This is a consumer, not a construction of H or its exterior
selector. The exact vertical determinant equivalence and the
nonzero right kernel are used in the verified D1 producer. Its
literal c is then passed, unchanged, to the two terminal receipts. -/
theorem d10_actual_mellin_tube_wronskian_ne_zero_of_same_H_receipts
    {q : ℕ} (hq : 0 < q) (p : ℕ) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b u h R Xr δ L M : ℝ}
    (Sasm : Set ℂ) (H : (Fin p → ℂ) → ℂ → D8Row) :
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
    (∀ c : Fin p → ℂ, c ≠ 0 →
      (∀ j < p,
        let γ := physicalMomentPoint a b χ
        let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
          (physicalMellinExpWeight q d ε)
        Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
      (∀ w ∉ Sasm, H c w = 0) ∧
        (∀ᶠ x : ℝ in atTop,
          let w := (x : ℂ)
          w ∉ Sasm ∧ H c w = d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none w)) →
    wronskian (psi (2*q)) p t ≠ 0 := by
  intro X lam ε d ρ χ Kmax U ell HT HS hReceipts hZero
  obtain ⟨c, hc, hMom⟩ :=
    actual_mellin_tube_hMom_of_wronskian_zero
      (a := a) (b := b) (u := u) (h := h) (R := R)
      (Xr := Xr) (δ := δ) (L := L) (M := M)
      hq p t hX HT HS hZero
  obtain ⟨hD9, hRaw⟩ := hReceipts c hc hMom
  exact d10_false_of_d9_vanishing_and_actualExterior_real_tail hc hD9
    (d8ActualMellinLipRawRow_none_real_tail_receipt hRaw)

end Nuttall.DeficitI
