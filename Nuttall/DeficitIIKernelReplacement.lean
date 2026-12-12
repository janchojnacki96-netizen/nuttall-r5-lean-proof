import Nuttall.DeficitIILowOrderReduction
import Nuttall.DeficitIISaddleMassReplacement
import Nuttall.DeficitIITwoSaddleReduction
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

noncomputable section

def c11Saddle
    (m n : ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  c9MassModel m n (A 0 0) (A 1 1) A.det

/-- Stability of the complete two-saddle expression
under simultaneous replacement of all four entries. -/
theorem c11_kernel_replacement
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : ℂ)
    (C T θ : ℝ)
    (hC : 0 ≤ C)
    (hT : 0 ≤ T)
    (hθ : 0 ≤ θ)
    (hm : ‖m‖ ≤ T)
    (hn : ‖n‖ ≤ T)
    (hA : ∀ i j, ‖A i j‖ ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ C)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ θ) :
    ‖c11Saddle m n A - c11Saddle m n B‖ ≤
      2 * T * θ + 4 * C * θ * T ^ 2 := by

  have hd :=
    c7_det_perturb A B C θ
      hC hθ hA hB hAB

  have e0 :
      ‖(A 0 0 - B 0 0) * m‖ ≤ θ * T := by
    rw [norm_mul]
    exact mul_le_mul (hAB 0 0) hm
      (norm_nonneg _) hθ

  have e1 :
      ‖(A 1 1 - B 1 1) * n‖ ≤ θ * T := by
    rw [norm_mul]
    exact mul_le_mul (hAB 1 1) hn
      (norm_nonneg _) hθ

  have hmn : ‖m * n‖ ≤ T ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul hm hn
      (norm_nonneg _) hT

  have e2 :
      ‖(A.det - B.det) * (m * n)‖ ≤
        (4 * C * θ) * T ^ 2 := by
    rw [norm_mul]
    exact mul_le_mul hd hmn
      (norm_nonneg _) (by positivity)

  have he :
      c11Saddle m n A - c11Saddle m n B =
        ((A 0 0 - B 0 0) * m +
         (A 1 1 - B 1 1) * n) +
        (A.det - B.det) * (m * n) := by
    unfold c11Saddle c9MassModel
    ring

  rw [he]
  calc
    _ ≤
        ‖(A 0 0 - B 0 0) * m +
          (A 1 1 - B 1 1) * n‖ +
        ‖(A.det - B.det) * (m * n)‖ :=
      norm_add_le _ _
    _ ≤
        (‖(A 0 0 - B 0 0) * m‖ +
         ‖(A 1 1 - B 1 1) * n‖) +
        ‖(A.det - B.det) * (m * n)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ θ * T + θ * T +
          (4 * C * θ) * T ^ 2 :=
      add_le_add (add_le_add e0 e1) e2
    _ = _ := by ring

/-- A model mass is bounded by the actual mass
bound plus the error in equation (15). -/
theorem c11_model_mass_bound
    (A m : ℂ)
    (W η : ℝ)
    (hA : ‖A‖ ≤ W)
    (h15 : ‖A - m‖ ≤ η) :
    ‖m‖ ≤ W + η := by
  calc
    ‖m‖ = ‖A - (A - m)‖ := by
      congr 1
      ring
    _ ≤ ‖A‖ + ‖A - m‖ :=
      norm_sub_le _ _
    _ ≤ _ := add_le_add hA h15

def c11Error
    (C L δ W R η θ : ℝ) : ℝ :=
  c9Error C L δ W R +
    2 * C * η +
    2 * C ^ 2 * η * (2 * W + η) +
    (2 * (W + η) * θ +
      4 * C * θ * (W + η) ^ 2)

/-- Complete quantitative replacement:
actual window masses -> model masses,
actual kernel -> model kernel.

Equation (15) is a separate explicit input. -/
theorem c11_replace_all
    (Q Ap Am mp mm : ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (C L δ W R η θ : ℝ)
    (hC : 0 ≤ C)
    (hW : 0 ≤ W)
    (hη : 0 ≤ η)
    (hθ : 0 ≤ θ)
    (hAp : ‖Ap‖ ≤ W)
    (hAm : ‖Am‖ ≤ W)
    (h15p : ‖Ap - mp‖ ≤ η)
    (h15m : ‖Am - mm‖ ≤ η)
    (hA : ∀ i j, ‖A i j‖ ≤ C)
    (hB : ∀ i j, ‖B i j‖ ≤ C)
    (hAB : ∀ i j, ‖A i j - B i j‖ ≤ θ)
    (h16 :
      ‖Q - c11Saddle Ap Am A‖ ≤
        c9Error C L δ W R) :
    ‖Q - c11Saddle mp mm B‖ ≤
      c11Error C L δ W R η θ := by

  have hdet :=
    c7_global_bound A C hC hA

  have hmass :=
    c9_replace_masses
      Q Ap Am mp mm
      (A 0 0) (A 1 1) A.det
      (c9Error C L δ W R)
      C (2 * C ^ 2) W η
      hC (by positivity) hη
      hAp hAm
      (hA 0 0) (hA 1 1) hdet
      h15p h15m h16

  have hmass' :
      ‖Q - c11Saddle mp mm A‖ ≤
        c9Error C L δ W R +
          2 * C * η +
          2 * C ^ 2 * η * (2 * W + η) :=
    hmass

  have hkernel :=
    c11_kernel_replacement A B mp mm
      C (W + η) θ
      hC (add_nonneg hW hη) hθ
      (c11_model_mass_bound Ap mp W η hAp h15p)
      (c11_model_mass_bound Am mm W η hAm h15m)
      hA hB hAB

  rw [show Q - c11Saddle mp mm B =
    (Q - c11Saddle mp mm A) +
    (c11Saddle mp mm A -
      c11Saddle mp mm B) by ring]

  exact (norm_add_le _ _).trans
    (add_le_add hmass' hkernel)

end

end Nuttall.DeficitII
