import Nuttall.PhiGeneralJetChangeOfVariables
import Nuttall.PhiGeneralJetSubstitution
import Nuttall.PhiGeneralLogGauge
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open PowerSeries Matrix
open scoped PowerSeries Matrix BigOperators

/-- The finite derivative vector is transformed by the exact jet
matrix into coefficients of the gauged substitution. -/
theorem phiGeneralJetRows_mulVec_derivativeCoeffs {p : ℕ} (f s g : ℝ⟦X⟧)
    (hs : s.constantCoeff=0) (i : Fin p) :
    (phiGeneralJetRows p s g *ᵥ
      (fun j : Fin p => (j.val.factorial:ℝ)*PowerSeries.coeff j.val f)) i =
      PowerSeries.coeff i.val (g*f.subst s) := by
  rw [phiGeneral_coeff_gaugedSubst_truncated f s g hs i.isLt]
  simp only [Matrix.mulVec,dotProduct,phiGeneralJetRows,Matrix.of_apply]
  let a (j : ℕ) := PowerSeries.coeff i.val (g*s^j)/(j.factorial:ℝ) *
    ((j.factorial:ℝ)*PowerSeries.coeff j f)
  change (∑ j : Fin p, a j.val) =
    ∑ j ∈ Finset.range p, PowerSeries.coeff j f*PowerSeries.coeff i.val (g*s^j)
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [a]
  field_simp [show (j.factorial:ℝ) ≠ 0 by positivity] <;> ring

theorem phiGeneralLogGauge_rows_det_pos (p : ℕ) (X : ℝ) :
    0 < (phiGeneralJetRows p phiGeneralLogStep (phiGeneralGauge X)).det := by
  apply phiGeneralJetRows_det_pos p phiGeneralLogStep_constantCoeff
  · rw [phiGeneralLogStep_coeff_one]; norm_num
  · rw [phiGeneralGauge_constantCoeff]; norm_num

#print axioms phiGeneralJetRows_mulVec_derivativeCoeffs
#print axioms phiGeneralLogGauge_rows_det_pos

end Nuttall
