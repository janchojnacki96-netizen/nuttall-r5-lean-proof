import Nuttall.DeficitICauchyJoinedBankCollector
import Nuttall.DeficitICauchyLensEndpointAssembly

noncomputable section

namespace Nuttall.DeficitI.D8JoinedBankCells

theorem orientedDiagonal_norm_le {n : ℕ} (A : D8JoinedBankCells n) (i : Fin n)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (h : ℝ) :
    ‖A.diagonal τ h i‖ ≤ 4 :=
  CauchyLensEndpointAssemblyData.finiteDiagonal_norm_le (A.short i) A.sign_choice hτ h

theorem orientedDiagonal_jump {n : ℕ} (A : D8JoinedBankCells n) (i : Fin n) :
    A.diagonal 1 0 i - A.diagonal (-1) 0 i = cauchyArcL2Projection A.length :=
  CauchyLensEndpointAssemblyData.finiteDiagonal_jump (A.short i) A.sign_choice

end Nuttall.DeficitI.D8JoinedBankCells
