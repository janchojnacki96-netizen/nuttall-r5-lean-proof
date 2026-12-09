import Nuttall.PhiBargmannRealBlockBound
import Nuttall.PhiRankEightGaussianMatrix
import Nuttall.PhiBargmannTripleNormalization
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open scoped BigOperators

open private phiRankEightGaussianTerm from Nuttall.PhiRankEightGaussianRows

/-- Identify the real part of the normalized complex coefficient with
the real polynomial already used by the direct theta-jet calculation. -/
theorem bargmannNormalizedCoefficient_eq_gaussian (X q : ℝ) (i j : ℕ) :
    bargmannNormalizedCoefficient (-(q-1)*X) (-(q-1)*Real.sqrt X) (-q) (i,j) =
      (phiRankEightGaussian X q i j:ℂ) := by
  let A := -(q-1)*X
  let B := -(q-1)*Real.sqrt X
  let C := -q
  let d : ℝ := (i.factorial:ℝ)*(j.factorial:ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos i) (by exact_mod_cast Nat.factorial_pos j)
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hc : (i.factorial:ℂ)*(j.factorial:ℂ) = (d:ℂ) := by simp [d,Complex.ofReal_mul]
  have hsq : ((Real.sqrt d:ℝ):ℂ)^2 = (d:ℂ) := by
    exact_mod_cast Real.sq_sqrt hd.le
  change bargmannNormalizedCoefficient A B C (i,j) = _
  rw [bargmannNormalizedCoefficient, ← bargmannTripleScalar_sum_eq_symmetric, hc, ← hsq]
  have hsC : (Real.sqrt d:ℂ) ≠ 0 := by exact_mod_cast hs
  have E :
      Complex.exp (A:ℂ)*((Real.sqrt d:ℂ)^2 *
        ∑ k ∈ Finset.range (min i j+1), bargmannTripleScalar (B:ℂ) (B:ℂ) (C:ℂ) (i-k,j-k,k)) /
        (Real.sqrt d:ℂ) =
      (Real.exp A:ℂ) * ((Real.sqrt d:ℂ) *
        ∑ k ∈ Finset.range (min i j+1), bargmannTripleScalar (B:ℂ) (B:ℂ) (C:ℂ) (i-k,j-k,k)) := by
    rw [Complex.ofReal_exp]
    field_simp [hsC] <;> ring
  change _ = (phiRankEightGaussian X q i j:ℂ)
  rw [E]
  simp only [phiRankEightGaussian,Complex.ofReal_mul,Complex.ofReal_sum]
  rw [mul_comm (∑ k ∈ Finset.range (min i j+1), (phiRankEightGaussianTerm X q i j k:ℂ))]
  change (Real.exp A:ℂ) * _ = (Real.exp A:ℂ) * _
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold phiRankEightGaussianTerm
  simp only [bargmannTripleScalar,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rw [← Complex.ofReal_mul (-(q-1)) (Real.sqrt X)]
  change ((Real.sqrt d:ℂ) *
    ((((i-k).factorial:ℂ)⁻¹*(B:ℂ)^(i-k)) *
      ((((j-k).factorial:ℂ)⁻¹*(B:ℂ)^(j-k)) * ((k.factorial:ℂ)⁻¹*(C:ℂ)^k)))) =
    (Real.sqrt d:ℂ)*((B:ℂ)^((i-k)+(j-k)))*((C:ℂ)^k) /
      (((i-k).factorial:ℂ)*((j-k).factorial:ℂ)*(k.factorial:ℂ))
  have f₁ : ((i-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i-k)
  have f₂ : ((j-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j-k)
  have f₃ : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [pow_add (B:ℂ)]
  field_simp [f₁,f₂,f₃] <;> ring

theorem phiBargmannRealBlock_eq_gaussianMatrix (p : ℕ) (X q : ℝ) :
    phiBargmannRealBlock p q X = phiRankEightGaussianMatrix p X q := by
  ext i j
  simp only [phiBargmannRealBlock,phiRankEightGaussianMatrix,Matrix.of_apply]
  rw [bargmannNormalizedCoefficient_eq_gaussian,Complex.ofReal_re]

#print axioms phiBargmannRealBlock_eq_gaussianMatrix

end Nuttall
