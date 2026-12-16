import Nuttall.DeficitIINativeD9Budget
import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitII
open Complex MeasureTheory Filter Nuttall.DeficitI
open scoped Matrix.Norms.Operator
noncomputable section

/-- The norm input of the homogeneous Cauchy formula follows from
the very same four-case D9 budget, with no second bound on the jumps.
This is before inversion of the moment matrix. -/
theorem firstMode_homogeneous_jump_bound_of_d9_budget
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {q ρ aL aV Ap Am BL BV K : ℝ}
    (Δ : D8StoppedArcIndex E N R → ℝ → D8JumpMatrix)
    (budget : D9ScalarBudget q ρ aL aV Ap Am BL BV K)
    (hCases : ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      d9FourJumpBounds q ρ aL aV Ap Am BL BV ‖Δ i s‖) :
    ∃ B : ℝ, ∀ i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
      ‖Δ i s‖ ≤ B := by
  refine ⟨d9JumpConstant Ap Am BL BV/(q*ρ^2), ?_⟩
  intro i
  exact (hCases i).mono (fun s hs => budget.matrix_bound _ hs)

end
end Nuttall.DeficitII
