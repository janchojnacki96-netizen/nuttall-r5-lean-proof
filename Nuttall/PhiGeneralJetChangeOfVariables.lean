import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

open PowerSeries
open scoped PowerSeries BigOperators

/-- Finite jet change from a one-variable substitution s vanishing
at zero, and multiplication by a gauge g. The factorial converts
derivatives to Taylor coefficients. -/
noncomputable def phiGeneralJetRows (p : ℕ) (s g : ℝ⟦X⟧) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => PowerSeries.coeff i.val (g*s^j.val)/(j.val.factorial:ℝ)

theorem phiGeneralJetRows_lowerTriangular {p : ℕ} {s g : ℝ⟦X⟧}
    (hs : s.constantCoeff = 0) : (phiGeneralJetRows p s g).IsLowerTriangular := by
  obtain ⟨t, hst⟩ := PowerSeries.X_dvd_iff.mpr hs
  intro i j hij
  have H : i.val < j.val := hij
  change PowerSeries.coeff i.val (g*s^j.val)/(j.val.factorial:ℝ) = 0
  rw [hst,mul_pow,show g*(PowerSeries.X^j.val*t^j.val) =
    PowerSeries.X^j.val*(g*t^j.val) by ring,PowerSeries.coeff_X_pow_mul',if_neg (not_le_of_gt H),zero_div]

theorem phiGeneralJetRows_diagonal {p : ℕ} {s g : ℝ⟦X⟧}
    (hs : s.constantCoeff = 0) (i : Fin p) :
    phiGeneralJetRows p s g i i =
      g.constantCoeff * (PowerSeries.coeff 1 s)^i.val/(i.val.factorial:ℝ) := by
  obtain ⟨t,hst⟩ := PowerSeries.X_dvd_iff.mpr hs
  have H : PowerSeries.coeff 1 s = t.constantCoeff := by
    rw [hst, ← pow_one (PowerSeries.X:ℝ⟦X⟧), PowerSeries.coeff_X_pow_mul']
    simp
  change PowerSeries.coeff i.val (g*s^i.val)/(i.val.factorial:ℝ) = _
  rw [H,hst,mul_pow,show g*(PowerSeries.X^i.val*t^i.val) =
    PowerSeries.X^i.val*(g*t^i.val) by ring,PowerSeries.coeff_X_pow_mul']
  simp

/-- The diagonal of the change of variables is always positive
under the same two positive initial factors as in the manuscript. -/
theorem phiGeneralJetRows_det_pos (p : ℕ) {s g : ℝ⟦X⟧}
    (hs : s.constantCoeff = 0) (h₁ : 0 < PowerSeries.coeff 1 s)
    (hg : 0 < g.constantCoeff) :
    0 < (phiGeneralJetRows p s g).det := by
  rw [Matrix.det_of_isLowerTriangular _ (phiGeneralJetRows_lowerTriangular hs)]
  apply Finset.prod_pos
  intro i _
  rw [phiGeneralJetRows_diagonal hs]
  positivity

#print axioms phiGeneralJetRows_det_pos

end Nuttall
