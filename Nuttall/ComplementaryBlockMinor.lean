import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

namespace Nuttall

open Matrix

/-- Jacobi's complementary-minor identity for a leading block of a matrix
with a right inverse. The product of two explicit triangular block
matrices proves it without dividing by the determinant or requiring a
second inverse premise. -/
theorem det_toBlocks₁₁_eq_det_mul_det_complement {R U V : Type*}
    [CommRing R] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (B C : Matrix (U ⊕ V) (U ⊕ V) R) (hBC : B*C = 1) :
    B.toBlocks₁₁.det = B.det * C.toBlocks₂₂.det := by
  let L : Matrix (U ⊕ V) (U ⊕ V) R :=
    fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ 1
  let S : Matrix (U ⊕ V) (U ⊕ V) R :=
    fromBlocks 1 C.toBlocks₁₂ 0 C.toBlocks₂₂
  have H :
      fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ *
        fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₁ C.toBlocks₂₂ =
        fromBlocks (1 : Matrix U U R) 0 0 (1 : Matrix V V R) := by
    simpa only [fromBlocks_toBlocks,fromBlocks_one] using hBC
  have h₁ : B.toBlocks₁₁*C.toBlocks₁₂+B.toBlocks₁₂*C.toBlocks₂₂ = 0 := by
    simpa only [fromBlocks_multiply,toBlocks_fromBlocks₁₂] using
      congrArg (fun D : Matrix (U ⊕ V) (U ⊕ V) R => D.toBlocks₁₂) H
  have h₂ : B.toBlocks₂₁*C.toBlocks₁₂+B.toBlocks₂₂*C.toBlocks₂₂ = 1 := by
    simpa only [fromBlocks_multiply,toBlocks_fromBlocks₂₂] using
      congrArg (fun D : Matrix (U ⊕ V) (U ⊕ V) R => D.toBlocks₂₂) H
  have hProd : B*S = L := by
    calc
      _ = fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ * S :=
        congrArg (fun A => A*S) (fromBlocks_toBlocks B).symm
      _ = _ := by simp [S,L,fromBlocks_multiply,h₁,h₂]
  have hL : L.det = B.toBlocks₁₁.det := by simp [L,det_fromBlocks_zero₁₂]
  have hS : S.det = C.toBlocks₂₂.det := by simp [S,det_fromBlocks_zero₂₁]
  rw [← hL,← hS,← det_mul,hProd]

#print axioms det_toBlocks₁₁_eq_det_mul_det_complement

end Nuttall
