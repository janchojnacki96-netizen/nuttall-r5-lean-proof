import Nuttall.PhiFormalBivariatePolynomial
import Nuttall.PhiCompactNormalization

namespace Nuttall

open scoped PowerSeries

/-- The normalized formal prefactor times the Gaussian gives the
compact polynomial exactly, including the square index q = 0. -/
theorem phiFormal_coeff_compactPolynomial (X q : ℝ) (i j : ℕ) :
    q * MvPowerSeries.coeff (phiFormalExponentPair i j)
      ((MvPowerSeries.C (2*(q*X))*(1+MvPowerSeries.X 0)*(1+MvPowerSeries.X 1) -
        MvPowerSeries.C 3)*phiFormalBivariateGaussian (-(q-1)*X) (-q*X)) =
      phiCompactPolynomial X q i j := by
  have H (a b : ℕ) :
      MvPowerSeries.coeff (phiFormalExponentPair a b)
        (phiFormalBivariateGaussian (-(q-1)*X) (-q*X)) = phiCompactGaussian X q a b :=
    phiFormalBivariateGaussian_coeff (-(q-1)*X) (-q*X) a b
  rw [phiFormal_coeff_prefactor]
  change q * ((2*(q*X)-3)*_ + (2*(q*X))*_) = _
  simp only [H,← mul_assoc,phiCompactPolynomial]

#print axioms phiFormal_coeff_compactPolynomial

end Nuttall
