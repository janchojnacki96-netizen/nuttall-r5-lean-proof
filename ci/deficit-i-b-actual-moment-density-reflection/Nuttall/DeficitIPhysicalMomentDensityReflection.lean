import Nuttall.DeficitIPhysicalMomentContour
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace Nuttall.DeficitI

open Complex Set Filter TruncatedDeformation HomogeneousRow
open scoped ComplexConjugate Topology

noncomputable section

private theorem neg_mem_physical_height {b y : ℝ} :
    -y ∈ Ioo (-b) b ↔ y ∈ Ioo (-b) b := by
  constructor <;> intro h <;> exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

/-- This includes the two vertical tails and both endpoints, not only K. -/
theorem physicalMomentPoint_height_reflection {a b : ℝ} {χ : ℝ → ℝ}
    (he : ∀ y ∈ Ioo (-b) b, χ (-y) = χ y) (y : ℝ) :
    physicalMomentPoint a b χ (-y) = conj (physicalMomentPoint a b χ y) := by
  by_cases hy : y ∈ Ioo (-b) b
  · have hm := (neg_mem_physical_height).mpr hy
    rw [physicalMomentPoint, if_pos hm, physicalMomentPoint, if_pos hy, he y hy]
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
  · have hm : -y ∉ Ioo (-b) b := fun hn => hy ((neg_mem_physical_height).mp hn)
    rw [physicalMomentPoint, if_neg hm, physicalMomentPoint, if_neg hy]
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]

/-- Interior derivative parity follows locally from true height reflection.
The derivative at either endpoint is not used in the physical tangent. -/
set_option backward.isDefEq.respectTransparency false in
theorem physicalHeightDeriv_reflection {b y : ℝ} {χ χ' : ℝ → ℝ}
    (he : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (χ' t) t)
    (hy : y ∈ Ioo (-b) b) :
    χ' (-y) = -χ' y := by
  have hm := (neg_mem_physical_height).mpr hy
  have hn : HasDerivAt (fun x : ℝ => -x) (-1) y := by
    change HasDerivAt (-(id : ℝ → ℝ)) (-1) y
    exact (hasDerivAt_id (𝕜 := ℝ) y).neg
  have hp : HasDerivAt (fun x : ℝ => χ (-x)) (-χ' (-y)) y := by
    have H := (hd (-y) hm).comp y hn
    rw [mul_neg, mul_one] at H
    exact H
  have hev : (fun x : ℝ => χ x) =ᶠ[𝓝 y] (fun x : ℝ => χ (-x)) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
    exact (he t ht).symm
  have hx := hp.congr_of_eventuallyEq hev
  have hEq : -χ' (-y) = χ' y := hx.deriv.symm.trans (hd y hy).deriv
  linarith only [hEq]

/-- The minus sign is from the single upward physical orientation. -/
theorem physicalMomentTangent_height_reflection {b : ℝ} {χ χ' : ℝ → ℝ}
    (he : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (χ' t) t) (y : ℝ) :
    physicalMomentTangent b χ' (-y) = -conj (physicalMomentTangent b χ' y) := by
  by_cases hy : y ∈ Ioo (-b) b
  · have hm := (neg_mem_physical_height).mpr hy
    rw [physicalMomentTangent, if_pos hm, physicalMomentTangent, if_pos hy,
      physicalHeightDeriv_reflection he hd hy]
    simp [map_add, Complex.conj_I] <;> ring
  · have hm : -y ∉ Ioo (-b) b := fun hn => hy ((neg_mem_physical_height).mp hn)
    rw [physicalMomentTangent, if_neg hm, physicalMomentTangent, if_neg hy]
    simp [Complex.conj_I]

theorem kernelPolynomial_eval_height_reflection {n : ℕ} (c : Fin n → ℂ) (w : ℂ) :
    (kernelPolynomial (fun j => conj (c j))).eval (conj w) =
      conj ((kernelPolynomial c).eval w) := by
  simp only [kernelPolynomial_eval, map_sum, map_mul, map_pow]

/-- Exact oriented physical source reflection. Only the weight
Schwarz identity on the actual source is required here. The two
polynomials are not assumed to have real coefficients. -/
theorem physicalMomentDensity_height_reflection {n : ℕ}
    {a b : ℝ} {χ χ' : ℝ → ℝ} {ω : ℂ → ℂ}
    (he : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, HasDerivAt χ (χ' t) t)
    (hω : ∀ y : ℝ, ω (conj (physicalMomentPoint a b χ y)) =
      conj (ω (physicalMomentPoint a b χ y))) (c : Fin n → ℂ) (y : ℝ) :
    physicalMomentDensity a b χ χ' (kernelPolynomial (fun j => conj (c j))) ω (-y) =
      -conj (physicalMomentDensity a b χ χ' (kernelPolynomial c) ω y) := by
  dsimp only [physicalMomentDensity]
  rw [physicalMomentPoint_height_reflection he y,
    physicalMomentTangent_height_reflection he hd y,
    kernelPolynomial_eval_height_reflection, hω]
  simp only [map_mul, neg_mul]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMomentPoint_height_reflection
#print axioms Nuttall.DeficitI.physicalHeightDeriv_reflection
#print axioms Nuttall.DeficitI.physicalMomentTangent_height_reflection
#print axioms Nuttall.DeficitI.kernelPolynomial_eval_height_reflection
#print axioms Nuttall.DeficitI.physicalMomentDensity_height_reflection
