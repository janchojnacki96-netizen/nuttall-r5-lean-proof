import Nuttall.PointWitnessPositiveCenterGuard

namespace Nuttall.PointWitnessArithmeticData

/-- An independent integer implementation need not reproduce the archived
centers bit for bit. It must replay enough digits that its discrepancy
fits inside the remaining certified error margin. -/
def checkPositiveCenterReplay (d : PointWitnessArithmeticData) (extra m drift : ℕ)
    (offsets replay : Array ℤ) : Bool :=
  decide (replay.size=m) && ((List.range m).all fun j =>
    decide (|((2^extra:ℤ)*replay[j]?.getD 0)-
      d.positiveCenterUnits extra j (offsets[j]?.getD 0)| ≤ (drift:ℤ)))

/-- Combine an analytic error estimate for an independently computed
grid value with exact integer comparisons to the archived centers. -/
theorem enclosure_of_independent_replay (d : PointWitnessArithmeticData)
    {extra m margin drift j : ℕ} {offsets replay : Array ℤ}
    (hj : j<m) (hc : d.checkPositiveCenterMargins extra margin m offsets = true)
    (hr : d.checkPositiveCenterReplay extra m drift offsets replay = true)
    {scaledActual err : ℝ} (hbudget : err+(drift:ℝ) ≤ (margin:ℝ))
    (hreal : |scaledActual-(((2^extra:ℤ)*replay[j]?.getD 0:ℤ):ℝ)| ≤ err) :
    |scaledActual-(d.coefficients[j]?.getD 0:ℤ)| ≤ (d.errorBound:ℝ) := by
  let R : ℤ := (2^extra:ℤ)*replay[j]?.getD 0
  let C := d.positiveCenterUnits extra j (offsets[j]?.getD 0)
  simp only [checkPositiveCenterReplay,Bool.and_eq_true,decide_eq_true_eq] at hr
  have H := List.all_eq_true.mp hr.2 j (List.mem_range.mpr hj)
  simp only [decide_eq_true_eq] at H
  have Hd : |(R:ℝ)-(C:ℝ)| ≤ (drift:ℝ) := by exact_mod_cast H
  apply d.enclosure_of_positiveCenterMargin hj hc
  change |scaledActual-(C:ℝ)| ≤ _
  rw [show scaledActual-(C:ℝ) = (scaledActual-(R:ℝ))+((R:ℝ)-(C:ℝ)) by ring]
  exact (abs_add_le ..).trans ((add_le_add hreal Hd).trans hbudget)

#print axioms enclosure_of_independent_replay

end Nuttall.PointWitnessArithmeticData
