import Nuttall.PhiBargmannPolarKernelDensity
import Nuttall.PhiBargmannAngularNormalizedKernel
import Nuttall.PhiBargmannFiniteAngularEnergy
import Nuttall.PhiBargmannFiniteRadial

namespace Nuttall

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

/-- Ordinary Taylor coefficient at unit radii, before Gaussian factorial normalization. -/
def bargmannUnitCoefficient (A B C : ℝ) (i : ℕ × ℕ) : ℂ :=
  Complex.exp (A:ℂ)*bargmannSymmetricCoefficient (B:ℂ) (C:ℂ) i.1 i.2 /
    ((i.1.factorial:ℂ)*(i.2.factorial:ℂ))

theorem bargmann_polar_energy_compare [Fact (0 < 2*Real.pi)]
    (A B C : ℝ) (S : Finset (ℕ × ℕ)) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∑ i ∈ S, (ENNReal.ofReal (Real.pi^2*‖bargmannUnitCoefficient A B C i‖^2) *
      ENNReal.ofReal (bargmannRadialWeight i.1 r)) *
        ENNReal.ofReal (bargmannRadialWeight i.2 s)) ≤
    (ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi)) *
      ((ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) *
        ∫⁻ θ : BargmannCircle × BargmannCircle,
          ENNReal.ofReal (bargmannComplexGaussian A B C
            ((r:ℂ)*fourier 1 θ.1) ((s:ℂ)*fourier 1 θ.2))
          ∂bargmannAngularMeasure) := by
  let f : C(BargmannCircle × BargmannCircle, ℂ) :=
    bargmannAngularKernel (A:ℂ) ((B:ℂ)*(r:ℂ)) ((B:ℂ)*(s:ℂ)) ((C:ℂ)*(r:ℂ)*(s:ℂ))
  let p := (r*(2*Real.pi))*(s*(2*Real.pi))
  let g := Real.exp (-(r^2)-(s^2))
  have hg : 0 ≤ g := Real.exp_nonneg _
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have E (i : ℕ × ℕ) :
      ‖bargmannAngularCoefficient ((i.1:ℤ),(i.2:ℤ)) f‖^2 =
        ((r^2)^i.1*(s^2)^i.2)*‖bargmannUnitCoefficient A B C i‖^2 := by
    dsimp only [f]
    rw [bargmannAngular_kernel_coefficient_normalized]
    change ‖((r:ℂ)^i.1*(s:ℂ)^i.2)*bargmannUnitCoefficient A B C i‖^2 = _
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hs]
    simp only [mul_pow,← pow_mul]
    rw [Nat.mul_comm i.1 2, Nat.mul_comm i.2 2]
  have hB := bargmannAngular_finiteEnergy_le S f
  simp_rw [E] at hB
  have hmeas : Measurable (fun θ : BargmannCircle × BargmannCircle => ENNReal.ofReal (‖f θ‖^2)) :=
    ENNReal.measurable_ofReal.comp (f.continuous.norm.pow 2).measurable
  have hcoef (i : ℕ × ℕ) :
      (ENNReal.ofReal (Real.pi^2*‖bargmannUnitCoefficient A B C i‖^2) *
        ENNReal.ofReal (bargmannRadialWeight i.1 r)) *
        ENNReal.ofReal (bargmannRadialWeight i.2 s) =
      ENNReal.ofReal (p*g) *
        ENNReal.ofReal (((r^2)^i.1*(s^2)^i.2)*‖bargmannUnitCoefficient A B C i‖^2) := by
    have Hs : 0 ≤ bargmannRadialWeight i.2 s := by unfold bargmannRadialWeight; positivity
    have Hr : 0 ≤ bargmannRadialWeight i.1 r := by unfold bargmannRadialWeight; positivity
    have hA : 0 ≤ Real.pi^2*‖bargmannUnitCoefficient A B C i‖^2 := by positivity
    rw [← ENNReal.ofReal_mul hA,← ENNReal.ofReal_mul (mul_nonneg hA Hr),
      ← ENNReal.ofReal_mul (mul_nonneg hp hg)]
    congr 1
    dsimp [p,g,bargmannRadialWeight]
    rw [sub_eq_add_neg,Real.exp_add]
    ring
  simp_rw [hcoef]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  have he (θ : BargmannCircle × BargmannCircle) :
      ENNReal.ofReal (bargmannComplexGaussian A B C
        ((r:ℂ)*fourier 1 θ.1) ((s:ℂ)*fourier 1 θ.2)) =
        ENNReal.ofReal g * ENNReal.ofReal (‖f θ‖^2) := by
    rw [bargmannComplexGaussian_polar_kernel]
    change ENNReal.ofReal (‖f θ‖^2*g) = _
    rw [ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas]
  have hp' : ENNReal.ofReal r * ENNReal.ofReal (2*Real.pi) *
      (ENNReal.ofReal s * ENNReal.ofReal (2*Real.pi)) = ENNReal.ofReal p := by
    dsimp [p]
    have hpi : 0 ≤ 2*Real.pi := by positivity
    rw [ENNReal.ofReal_mul (mul_nonneg hr hpi),ENNReal.ofReal_mul hr,ENNReal.ofReal_mul hs]
  rw [← mul_assoc,← mul_assoc,hp', ENNReal.ofReal_mul hp]
  exact mul_le_mul_right hB _

#print axioms bargmann_polar_energy_compare

end
end Nuttall
