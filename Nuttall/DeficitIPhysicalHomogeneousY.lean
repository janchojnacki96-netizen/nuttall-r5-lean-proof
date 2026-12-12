import Nuttall.DeficitIPhysicalMomentContour
import Nuttall.DeficitIMellinMoments
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Fin.VecNotation

/-! The row of the homogeneous physical problem, before its gauge or
lens transformations. Both coordinates use the same kernel polynomial. -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.HomogeneousRow
noncomputable section

def physicalHomogeneousY {n : ℕ} (c₀ : Fin n → ℂ)
    (a b : ℝ) (χ : ℝ → ℝ) (q : ℕ) (τ d : ℝ) (w : ℂ) : Fin 2 → ℂ :=
  let P := kernelPolynomial c₀
  let γ := physicalMomentPoint a b χ
  let g := physicalMomentDensity a b χ (deriv χ) P (scaledMellinWeight q τ d)
  let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  ![P.eval w, k * (∫ y, g y / (γ y-w))]

@[simp] theorem physicalHomogeneousY_first {n : ℕ} (c₀ : Fin n → ℂ)
    (a b : ℝ) (χ : ℝ → ℝ) (q : ℕ) (τ d : ℝ) (w : ℂ) :
    physicalHomogeneousY c₀ a b χ q τ d w 0 = (kernelPolynomial c₀).eval w := by
  rfl

@[simp] theorem physicalHomogeneousY_second {n : ℕ} (c₀ : Fin n → ℂ)
    (a b : ℝ) (χ : ℝ → ℝ) (q : ℕ) (τ d : ℝ) (w : ℂ) :
    physicalHomogeneousY c₀ a b χ q τ d w 1 =
      ((2*(Real.pi:ℂ)*I)⁻¹) *
        (∫ y, physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
          (scaledMellinWeight q τ d) y / (physicalMomentPoint a b χ y-w)) := by
  rfl

/-- This is a cap on the actual first coordinate, not a premise about
an arbitrary Cauchy row. No coefficient or degree bound uniform in q. -/
theorem physicalHomogeneousY_first_bound_closedBall {n : ℕ} (c₀ : Fin n → ℂ)
    (a b : ℝ) (χ : ℝ → ℝ) (q : ℕ) (τ d : ℝ) (A : ℂ) (r : ℝ) :
    ∃ B₁ ≥ 0, ∀ w ∈ closedBall A r, ‖physicalHomogeneousY c₀ a b χ q τ d w 0‖ ≤ B₁ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall A r).exists_bound_of_continuousOn
    (kernelPolynomial c₀).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro w hw
  rw [physicalHomogeneousY_first]
  exact (hB w hw).trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalHomogeneousY_first
#print axioms Nuttall.DeficitI.physicalHomogeneousY_second
#print axioms Nuttall.DeficitI.physicalHomogeneousY_first_bound_closedBall
