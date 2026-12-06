import Nuttall.MomentSectorTridiagonal
import Nuttall.MomentSectorContinuant

namespace Nuttall

open Matrix

/-- Centering a conjugate quadratic factor gives a tridiagonal chain
with band product rho squared, so its principal determinant reduces
to a normalized continuant. -/
theorem sectorTridiagonal_det_eq_scaled_continuant (ρ θ : ℝ) (n : ℕ) :
    (sectorTridiagonal (2*ρ*Real.cos θ) 1 (ρ^2) n).det =
      ρ^n*sectorContinuant θ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sectorTridiagonal,sectorContinuant]
  | one =>
    have H : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
    rw [Matrix.det_fin_one,H]
    simp only [sectorTridiagonal,sectorAppendPath,Fin.lastCases_last,sectorContinuant,pow_one]
    ring
  | more n h₀ h₁ =>
    rw [sectorTridiagonal_det_succ_succ,h₀,h₁,sectorContinuant,
      pow_succ ρ (n+1),pow_succ ρ n]
    ring

theorem sectorTridiagonal_principal_pos {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (n : ℕ) (h : ((n:ℝ)+1)*θ<Real.pi) :
    0 < (sectorTridiagonal (2*ρ*Real.cos θ) 1 (ρ^2) n).det := by
  rw [sectorTridiagonal_det_eq_scaled_continuant]
  exact mul_pos (pow_pos hρ _) (sectorContinuant_pos hθ n h)

#print axioms sectorTridiagonal_principal_pos

end Nuttall
