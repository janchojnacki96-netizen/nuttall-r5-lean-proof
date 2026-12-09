import Nuttall.MomentSectorTridiagonal
import Nuttall.UpperToeplitzConvolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Nuttall

open Matrix

/-- Identify the recursively defined chain with its three explicit
bands on the original integer coordinates. -/
theorem sectorTridiagonal_apply {R : Type*} [Zero R] (d lower upper : R) (n : ℕ)
    (i j : Fin n) :
    sectorTridiagonal d lower upper n i j =
      (if i.val=j.val then d else if i.val+1=j.val then upper
        else if j.val+1=i.val then lower else 0) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [sectorTridiagonal,sectorAppendPath]
      · have h₁ : n ≠ j'.val := by have H := j'.isLt; omega
        have h₂ : n+1 ≠ j'.val := by have H := j'.isLt; omega
        simp [sectorTridiagonal,sectorAppendPath,h₁,h₂]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h₁ : i'.val ≠ n := by have H := i'.isLt; omega
        have h₂ : n+1 ≠ i'.val := by have H := i'.isLt; omega
        simp [sectorTridiagonal,sectorAppendPath,h₁,h₂]
      · simpa only [sectorTridiagonal,sectorAppendPath,Fin.lastCases_castSucc,Fin.val_castSucc]
          using ih i' j'

/-- The order-one shift of the quadratic Toeplitz section is exactly
the centered chain; no boundary row is added to the selected minor. -/
noncomputable def sectorQuadraticCoefficients (ρ θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*ρ*Real.cos θ
  | 2 => ρ^2
  | _ => 0

theorem sectorQuadratic_shift_one (ρ θ : ℝ) (n : ℕ) :
    (upperToeplitz (n+1) (sectorQuadraticCoefficients ρ θ)).submatrix
      Fin.castSucc Fin.succ =
        sectorTridiagonal (2*ρ*Real.cos θ) 1 (ρ^2) n := by
  ext i j
  rw [Matrix.submatrix_apply,sectorTridiagonal_apply]
  simp only [upperToeplitz,Matrix.of_apply]
  by_cases h : i.val≤j.val+1
  · have h' : i.castSucc ≤ j.succ := h
    rw [if_pos h']
    change sectorQuadraticCoefficients ρ θ (j.val+1-i.val) = _
    split_ifs with h₀ h₁ h₂
    · rw [show j.val+1-i.val=1 by omega]; rfl
    · rw [show j.val+1-i.val=2 by omega]; rfl
    · rw [show j.val+1-i.val=0 by omega]; rfl
    · have H : 3≤j.val+1-i.val := by omega
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le H
      rw [hk,Nat.add_comm 3 k]
      rfl
  · have h' : ¬ i.castSucc ≤ j.succ := h
    rw [if_neg h']
    have h₀ : i.val ≠ j.val := by omega
    have h₁ : i.val+1 ≠ j.val := by omega
    have h₂ : j.val+1 ≠ i.val := by omega
    simp [h₀,h₁,h₂]

#print axioms sectorQuadratic_shift_one

end Nuttall
