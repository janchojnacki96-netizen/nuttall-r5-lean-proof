import Nuttall.DeficitIPhysicalHomogeneousY
import Nuttall.DeficitIPhysicalMellinSchwarz
import Nuttall.DeficitIPhysicalMomentDensityReflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation HomogeneousRow
open scoped ComplexConjugate

noncomputable section

private theorem realVolume_integral_height_reflection (f : ℝ → ℂ) :
    (∫ y : ℝ, f (-y)) = ∫ y : ℝ, f y := by
  have H : (∫ y : ℝ, f ((-1:ℝ)*y)) = ∫ y : ℝ, f y := by
    rw [Measure.integral_comp_mul_left]
    simp
  simpa only [neg_mul, one_mul] using H

/-- Exact Schwarz reflection of the physical row for arbitrary
complex kernel coefficients. The orientation sign of the numerator
cancels the conjugation sign of the true normalization (2πi)⁻¹. -/
theorem physicalHomogeneousY_height_reflection {n : ℕ}
    {a b : ℝ} {χ : ℝ → ℝ}
    (he : ∀ t ∈ Ioo (-b) b, χ (-t) = χ t)
    (hd : ∀ t ∈ Ioo (-b) b, DifferentiableAt ℝ χ t)
    (c : Fin n → ℂ) (q : ℕ) (τ d : ℝ) (w : ℂ) (j : Fin 2) :
    physicalHomogeneousY (fun k => conj (c k)) a b χ q τ d (conj w) j =
      conj (physicalHomogeneousY c a b χ q τ d w j) := by
  have hder (t : ℝ) (ht : t ∈ Ioo (-b) b) : HasDerivAt χ (deriv χ t) t :=
    (hd t ht).hasDerivAt
  fin_cases j
  · exact kernelPolynomial_eval_height_reflection c w
  · change physicalHomogeneousY (fun k => conj (c k)) a b χ q τ d (conj w) (1:Fin 2) =
      conj (physicalHomogeneousY c a b χ q τ d w (1:Fin 2))
    rw [physicalHomogeneousY_second, physicalHomogeneousY_second]
    let ω := scaledMellinWeight q τ d
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) ω
    let g' := physicalMomentDensity a b χ (deriv χ)
      (kernelPolynomial (fun k => conj (c k))) ω
    let k : ℂ := (2*(Real.pi:ℂ)*I)⁻¹
    change k * (∫ y, g' y/(γ y-conj w)) = conj (k * (∫ y, g y/(γ y-w)))
    have hsub (y : ℝ) : g' (-y)/(γ (-y)-conj w) = -conj (g y/(γ y-w)) := by
      dsimp only [g', g, γ]
      rw [physicalMomentDensity_height_reflection he hder
        (fun y => scaledMellinWeight_schwarz q τ d (physicalMomentPoint a b χ y)) c y,
        physicalMomentPoint_height_reflection he y]
      simp only [map_div₀, map_sub, neg_div] <;> rfl
    calc
      _ = k * (∫ y, g' (-y)/(γ (-y)-conj w)) := by
        rw [realVolume_integral_height_reflection (fun y => g' y/(γ y-conj w))]
      _ = k * (-conj (∫ y, g y/(γ y-w))) := by
        simp only [hsub, integral_neg, integral_conj]
      _ = _ := by
        have hk : conj k = -k := by
          dsimp only [k]
          simp [map_mul, Complex.conj_inv, Complex.conj_I, Complex.conj_ofNat]
        rw [map_mul, hk]
        ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalHomogeneousY_height_reflection
