import Nuttall.DeficitIIFirstModePhysicalNativeRayD9Bound
import Nuttall.DeficitIIFirstModePhysicalNativeCircleD9Bound
import Nuttall.DeficitIIFirstModePhysicalNativeLipD9Bound

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

/-- Assemble the three physical producers on the same dependently
indexed contour and the same coefficients used by the D9 budget.
The two circle constants are identical; no new native source is added. -/
theorem firstMode_common_physical_d9_cases
    (G : D10ActualStoppedContour)
    (q : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (aL A₀ BL BV : ℝ) :
    let A := d10StoppedSource G.E G.N G.R
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    let B := fun i s => d9FourJumpBounds (q:ℝ) (ε^8) aL (ε^3/960) A₀ A₀ BL BV ‖Δ i s‖
    (∀ i tip cell, i.1 = Sum.inl (tip,Sum.inl cell) →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support, B i s) →
    (∀ i tip, i.1 = Sum.inl (tip,Sum.inr none) →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support, B i s) →
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i), B i s) →
    ∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A i).support, B i s := by
  intro A Δ B hCircle hRay hLip i
  rcases i with ⟨parent,child⟩
  rcases parent with ⟨tip,piece⟩|⟨bank,lip⟩
  · rcases piece with cell|op
    · exact hCircle _ tip cell rfl
    · cases op with
      | none => exact hRay _ tip rfl
      | some collar => exact hLip ⟨Sum.inl (tip,Sum.inr (some collar)),child⟩
  · exact hLip ⟨Sum.inr (bank,lip),child⟩

end
end Nuttall.DeficitII
