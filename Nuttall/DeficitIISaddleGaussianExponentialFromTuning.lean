import Nuttall.DeficitIIPhaseDerivative20
import Nuttall.DeficitIILiteralGaussianApplication

namespace Nuttall.DeficitII

open Complex

noncomputable section

/-- The selected rank's tuned log-amplitude bounds the literal exponential
in the C14 Gaussian budget. Matching real parts suffice, since a period
shift in the action does not change this norm. -/
theorem d99_gauss_exponential_from_tuned_log
    (q : ℕ) (e D M : ℝ) (φ : ℂ → ℂ) (w S L : ℂ)
    (hq : 0 < q) (he : 0 < e)
    (hSame : (c13Action e φ w).re = S.re)
    (hLog : tempoLogAmplitude (q:ℝ) e S L ≤ D)
    (hL : -M ≤ L.re) :
    ‖Complex.exp ((q:ℂ)*c13Action e φ w)‖ ≤
      Real.exp (D+M) * Real.sqrt (q:ℝ) * e^(3/2:ℝ) := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hr : ((q:ℂ)*c13Action e φ w).re = (q:ℝ)*S.re := by
    simp [Complex.mul_re, hSame]
  rw [Complex.norm_exp, hr]
  unfold tempoLogAmplitude at hLog
  calc
    _ ≤ Real.exp (D+M + Real.log (q:ℝ)/2 + (3/2)*Real.log e) :=
      Real.exp_le_exp.mpr (by linarith only [hLog,hL])
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos hqR, Real.rpow_def_of_pos he]
      congr 2 <;> ring

end
end Nuttall.DeficitII
