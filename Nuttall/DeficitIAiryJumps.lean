module

public import Nuttall.DeficitIAiryModel

/-! Right jumps of the four sector traces. The positive ray is outgoing,
all three other rays are incoming, and the plus side is on the left. -/

@[expose] public section

namespace Nuttall.DeficitI.Airy

noncomputable section

inductive Ray
  | positive | upperOblique | negative | lowerOblique
  deriving DecidableEq

def Ray.minusSide : Ray → Sector
  | .positive | .lowerOblique => .lowerRight
  | .upperOblique => .upperLeft
  | .negative => .lowerLeft

def Ray.plusSide : Ray → Sector
  | .positive | .upperOblique => .upperRight
  | .negative => .upperLeft
  | .lowerOblique => .lowerLeft

def Ray.jump : Ray → Mat
  | .positive => !![1, 1; 0, 1]
  | .upperOblique | .lowerOblique => !![1, 0; 1, 1]
  | .negative => !![0, 1; -1, 0]

/-- The same values of the entire columns are evaluated on both sides
of a given ray. The only input at that point is their linear relation. -/
theorem sectorMatrix_jump (c₀ c₁ c₂ : Col) (hc : c₀ + c₁ + c₂ = 0) (r : Ray) :
    sectorMatrix c₀ c₁ c₂ r.plusSide = sectorMatrix c₀ c₁ c₂ r.minusSide * r.jump := by
  ext i j
  have h : c₀ i + c₁ i + c₂ i = 0 := congrFun hc i
  cases r <;> fin_cases j <;>
    simp [sectorMatrix, columns, Ray.plusSide, Ray.minusSide, Ray.jump, Matrix.mul_apply,
      Fin.sum_univ_two] <;> first | linear_combination h | linear_combination -h

theorem jump_det (r : Ray) : r.jump.det = 1 := by
  cases r <;> simp [Ray.jump, Matrix.det_fin_two]

/-- One normalized Wronskian suffices for the four determinant computations. -/
theorem sectorMatrix_det (c₀ c₁ c₂ : Col) (hc : c₀ + c₁ + c₂ = 0)
    (hdet : (columns c₀ c₁).det = 1) (s : Sector) :
    (sectorMatrix c₀ c₁ c₂ s).det = 1 := by
  have transport (r : Ray) : (sectorMatrix c₀ c₁ c₂ r.plusSide).det =
      (sectorMatrix c₀ c₁ c₂ r.minusSide).det := by
    rw [sectorMatrix_jump c₀ c₁ c₂ hc r, Matrix.det_mul, jump_det, mul_one]
  cases s with
  | upperRight => exact (transport .positive).trans hdet
  | upperLeft => exact (transport .negative).trans ((transport .lowerOblique).trans hdet)
  | lowerLeft => exact (transport .lowerOblique).trans hdet
  | lowerRight => exact hdet

/-- All four jumps for normalized rotated scalar solutions. -/
theorem airy_jump (Ai : ℂ → ℂ) (hAi : Differentiable ℂ Ai)
    (hconn : ∀ z, rotated Ai 0 z + rotated Ai 1 z + rotated Ai 2 z = 0)
    (z : ℂ) (r : Ray) :
    let A := sectorMatrix (airyColumn Ai 0 z) (airyColumn Ai 1 z) (airyColumn Ai 2 z)
    A r.plusSide = A r.minusSide * r.jump :=
  sectorMatrix_jump _ _ _ (airyColumn_connection Ai hAi hconn z) r

end

end Nuttall.DeficitI.Airy
