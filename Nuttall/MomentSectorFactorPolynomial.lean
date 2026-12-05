import Nuttall.MomentSectorZeroFactor
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Nuttall

open Polynomial

namespace SectorFactor

/-- Each real factor of the sector proof also has a polynomial model
over the complex numbers, for taking locally uniform limits. -/
noncomputable def complexPolynomial : SectorFactor → Polynomial ℂ
  | .linear ρ => 1+C (ρ:ℂ)*X
  | .quadratic ρ θ => 1+C ((2*ρ*Real.cos θ:ℝ):ℂ)*X+C ((ρ^2:ℝ):ℂ)*X^2

theorem complexPolynomial_coeff (F : SectorFactor) (j : ℕ) :
    F.complexPolynomial.coeff j = (F.coefficients j:ℂ) := by
  cases F with
  | linear ρ =>
    simp only [complexPolynomial, coeff_add, coeff_one, coeff_C_mul_X]
    rcases j with _|_|j <;>
      simp [coefficients,sectorLinearCoefficients]
  | quadratic ρ θ =>
    simp only [complexPolynomial, coeff_add, coeff_one, coeff_C_mul_X, coeff_C_mul_X_pow]
    rcases j with _|_|_|j <;>
      simp [coefficients,sectorQuadraticCoefficients]

end SectorFactor

private theorem sectorZeroVariable_on_line_im {γ : ℝ} :
    (sectorZeroVariable 0 γ).im = 0 := by
  simp [sectorZeroVariable,pow_two,Complex.mul_im,Complex.inv_im]

/-- A line zero is represented by its single linear factor. -/
theorem sectorZeroLineFactor_eval {γ : ℝ} (hγ : 0<γ) (z : ℂ) :
    (sectorZeroLineFactor γ).complexPolynomial.eval z =
      1+sectorZeroVariable 0 γ*z := by
  have H := sectorZeroVariable_on_line hγ
  have h : sectorZeroVariable 0 γ = ((1/γ^2:ℝ):ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using H.1
    · simpa only [Complex.ofReal_im] using sectorZeroVariable_on_line_im (γ:=γ)
  simp [sectorZeroLineFactor,SectorFactor.complexPolynomial,h]

/-- The factor over a conjugate pair is exactly the product of the
two individual linear terms. -/
theorem sectorZeroPairFactor_eval {δ γ : ℝ} (hγ : 0<γ) (z : ℂ) :
    (sectorZeroPairFactor δ γ).complexPolynomial.eval z =
      (1+sectorZeroVariable δ γ*z)*(1+star (sectorZeroVariable δ γ)*z) := by
  let x := sectorZeroVariable δ γ
  have hsum : x+star x = ((2*x.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def] <;> ring
  have hmul : x*star x = (Complex.normSq x:ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def,Complex.mul_re,Complex.mul_im,
      Complex.normSq_apply] <;> ring
  obtain ⟨hre,hρ⟩ := sectorZeroVariable_coefficients (δ:=δ) hγ
  have h1 : (2*(1/(δ^2+γ^2))*Real.cos (2*|Real.arctan (δ/γ)|):ℝ) = 2*x.re := by
    rw [show x.re = (sectorZeroVariable δ γ).re from rfl, hre]
    ring
  have h2 : (1/(δ^2+γ^2))^2 = Complex.normSq x := hρ.symm
  simp only [sectorZeroPairFactor,SectorFactor.complexPolynomial,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_pow,h1,h2]
  change 1+((2*x.re:ℝ):ℂ)*z+(Complex.normSq x:ℂ)*z^2 = (1+x*z)*(1+star x*z)
  rw [← hsum,← hmul]
  ring

#print axioms SectorFactor.complexPolynomial_coeff
#print axioms sectorZeroLineFactor_eval
#print axioms sectorZeroPairFactor_eval

end Nuttall
