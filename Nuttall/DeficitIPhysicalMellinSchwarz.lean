import Nuttall.DeficitIMellinMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Nuttall.DeficitI

open scoped ComplexConjugate
noncomputable section

private theorem realNonneg_cpow_conj {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    (x : ℂ) ^ conj z = conj ((x : ℂ) ^ z) := by
  have harg : Complex.arg (x : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx]
    exact Real.pi_pos.ne
  simpa only [Complex.conj_ofReal] using Complex.cpow_conj (x : ℂ) z harg

theorem dirichletTerm_schwarz (n : ℕ) (z : ℂ) :
    dirichletTerm n (conj z) = conj (dirichletTerm n z) := by
  unfold dirichletTerm
  rw [show (-(1 + conj z) / 2 : ℂ) = conj (-(1 + z) / 2) by simp [Complex.conj_ofNat]]
  simpa only [Complex.ofReal_natCast] using
    realNonneg_cpow_conj (Nat.cast_nonneg (α := ℝ) (n+1)) (-(1+z)/2)

theorem mellinZ_schwarz (z : ℂ) :
    mellinZ (conj z) = conj (mellinZ z) := by
  simp only [mellinZ, RCLike.conj_tsum, dirichletTerm_schwarz]

theorem mellinWeight_schwarz (m : ℕ) (z : ℂ) :
    mellinWeight m (conj z) = conj (mellinWeight m z) := by
  unfold mellinWeight
  rw [show (conj z + 5) / 4 = conj ((z+5)/4) by simp [Complex.conj_ofNat],
    show (-(conj z+1)/4 : ℂ) = conj (-(z+1)/4) by simp [Complex.conj_ofNat],
    Complex.Gamma_conj, realNonneg_cpow_conj Real.pi_pos.le, mellinZ_schwarz]
  simp [map_mul, map_div₀, map_pow, Complex.conj_ofNat]

/-- The full, normalized physical weight: Gamma and the entire theta
Dirichlet series are both retained. -/
theorem scaledMellinWeight_schwarz (q : ℕ) (τ d : ℝ) (w : ℂ) :
    scaledMellinWeight q τ d (conj w) = conj (scaledMellinWeight q τ d w) := by
  unfold scaledMellinWeight
  rw [show (d : ℂ)*conj w = conj ((d:ℂ)*w) by simp, mellinWeight_schwarz]
  rw [show -(conj ((d:ℂ)*w))*(τ:ℂ) = conj (-((d:ℂ)*w)*(τ:ℂ)) by simp,
    Complex.exp_conj]
  simp [map_mul]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.mellinZ_schwarz
#print axioms Nuttall.DeficitI.mellinWeight_schwarz
#print axioms Nuttall.DeficitI.scaledMellinWeight_schwarz
