import Nuttall.DeficitIAiryLowerReflection
import Nuttall.DeficitIPhysicalExteriorGReflection
import Nuttall.DeficitIPhysicalWeightLogSchwarz

namespace Nuttall.DeficitI

open Complex CurvedRoot LowerEndpointGraph OuterLog Airy Airy.Saddle
open scoped ComplexConjugate
noncomputable section

/-- Both vertical tails are upward. Reflection preserves West; after
restoring the upward orientation this is again the same trace label. -/
theorem lower_exit_west_label_reflection (a : ℝ) (w : ℂ) :
    decide ((conj w).re < a) = decide (w.re < a) := by
  simp only [Complex.conj_re]

/-- Actual lower physical exit coefficient, with the entire exponential
of the selected physical weight-log and the actual exterior phase. -/
theorem physical_exit_coefficient_height_reflection
    {q a b u h R lam eps d : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im)
    (hd : 0 < d) (hW : 128 ≤ d*w.re) :
    let coeff := fun z => d7ExitCoefficient (Complex.exp (weightLog d z))
      (phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)) q
    coeff (conj w) = conj (coeff w) := by
  intro coeff
  have hf : weightLog d (conj w) = conj (weightLog d w) :=
    physical_weightLog_schwarz hd hW
  have hphase :
      phaseWithRoot a u h R lam eps (conj w) (curvedRoot a b χ (conj w)) =
        conj (phaseWithRoot a u h R lam eps w (curvedRoot a b χ w)) :=
    physicalExteriorPhase_height_reflection hu hb hw
  dsimp only [coeff,d7ExitCoefficient]
  rw [hf,hphase]
  simp only [map_mul,Complex.conj_ofReal,← Complex.exp_conj]

/-- Manuscript section 8: reflect the unshifted upper model, then apply
the literal lower coefficient on the reflected wedge. P is the
unshifted upper model. West is the local regular-exit label; this is
not a definition of the wedge away from its ordinary vertical point. -/
def physicalLowerRegularExitP
    (a : ℝ) (P : ℂ → Mat) (lowerCoeff : ℂ → ℂ) (z : ℂ) : Mat :=
  d7ShiftExit (decide (z.re<a)) (d7Reflection false (P (conj z))) (lowerCoeff z)

/-- Lower exit shift at the physical reflected point is exactly the
reflected upper exit shift. Both use the true coefficient and the
labels restored by orienting the vertical tail upward. -/
theorem physicalLowerRegularExitP_height_reflection
    {q a b u h R lam eps d : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : b < w.im)
    (hd : 0 < d) (hW : 128 ≤ d*w.re) (P : ℂ → Mat) :
    let coeff := fun z => d7ExitCoefficient (Complex.exp (weightLog d z))
      (phaseWithRoot a u h R lam eps z (curvedRoot a b χ z)) q
    physicalLowerRegularExitP a P coeff (conj w) =
      d7Reflection false (d7ShiftExit (decide (w.re<a)) (P w) (coeff w)) := by
  intro coeff
  have hc : coeff (conj w) = conj (coeff w) :=
    physical_exit_coefficient_height_reflection hu hb hw hd hW
  unfold physicalLowerRegularExitP
  rw [lower_exit_west_label_reflection,Complex.conj_conj,hc]
  exact (d7_reflect_exit_shift (decide (w.re<a)) (P w) (coeff w)).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.lower_exit_west_label_reflection
#print axioms Nuttall.DeficitI.physical_exit_coefficient_height_reflection
#print axioms Nuttall.DeficitI.physicalLowerRegularExitP_height_reflection
