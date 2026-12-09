import Nuttall.PhiBargmannAngularEnergy
import Nuttall.PhiBargmannAngularCoefficient
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Nuttall

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- Bessel's inequality for any finite set of nonnegative frequency pairs,
written directly as a nonnegative integral of the continuous integrand. -/
theorem bargmannAngular_finiteEnergy_le (s : Finset (ℕ × ℕ))
    (f : C(AddCircle T × AddCircle T, ℂ)) :
    ENNReal.ofReal (∑ i ∈ s,
      ‖bargmannAngularCoefficient ((i.1:ℤ),(i.2:ℤ)) f‖^2) ≤
      ∫⁻ z, ENNReal.ofReal (‖f z‖^2) ∂bargmannAngularMeasure := by
  let e : (ℕ × ℕ) ↪ (ℤ × ℤ) := ⟨fun z => ((z.1:ℤ),(z.2:ℤ)), by
    intro x y h
    exact Prod.ext (Int.ofNat.inj (congrArg Prod.fst h))
      (Int.ofNat.inj (congrArg Prod.snd h))⟩
  let μ := bargmannAngularMeasure (T:=T)
  let g := ContinuousMap.toLp 2 μ ℂ f
  have H := bargmannAngular_finiteBessel_integral (s.map e) g
  rw [Finset.sum_map] at H
  change (∑ i ∈ s, ‖bargmannAngularCoefficient ((i.1:ℤ),(i.2:ℤ)) f‖^2) ≤
    ∫ z, ‖g z‖^2 ∂μ at H
  have hg : (g : AddCircle T × AddCircle T → ℂ) =ᵐ[μ] f :=
    ContinuousMap.coeFn_toLp μ f
  have E : (∫ z, ‖g z‖^2 ∂μ) = ∫ z, ‖f z‖^2 ∂μ :=
    integral_congr_ae (hg.mono fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  rw [E] at H
  have hi : Integrable (fun z => ‖f z‖^2) μ :=
    (f.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal H

#print axioms bargmannAngular_finiteEnergy_le

end
end Nuttall
