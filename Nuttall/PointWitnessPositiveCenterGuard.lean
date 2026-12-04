import Nuttall.PointWitnessArithmeticData

namespace Nuttall.PointWitnessArithmeticData

/-- An interpolation-center proposal at scale 2^P converted to the
arithmetic input scale 2^(P+extra). A short signed offset suffices to
store each proposed center. The true FFT output is a separate premise. -/
def positiveCenterUnits (d : PointWitnessArithmeticData) (extra j : ℕ) (offset : ℤ) : ℤ :=
  let u : ℤ := 2^extra
  let b := d.coefficients[j]?.getD 0
  (((2*b+(d.errorBound:ℤ)+u)/(2*u))+offset)*u

def readPositiveCenterOffsets (raw : String) : Array ℤ :=
  (((raw.splitOn "\n").filter (! ·.isEmpty)).mapM String.toInt?).getD [] |>.toArray

def checkPositiveCenterMargins (d : PointWitnessArithmeticData) (extra margin m : ℕ)
    (offsets : Array ℤ) : Bool :=
  decide (offsets.size=m) &&
  ((List.range m).all fun j =>
    decide (|d.positiveCenterUnits extra j (offsets[j]?.getD 0) -
      d.coefficients[j]?.getD 0| + (margin:ℤ) ≤ (d.errorBound:ℤ)))

/-- If the actual entry is within the certified margin of the proposed
center, it lies inside the radii consumed by the integer residual proof.
This implication does not assume the cache itself has true entries. -/
theorem enclosure_of_positiveCenterMargin (d : PointWitnessArithmeticData)
    {extra margin m j : ℕ} {offsets : Array ℤ} {scaledTrue : ℝ} (hj : j<m)
    (hc : d.checkPositiveCenterMargins extra margin m offsets = true)
    (hreal : |scaledTrue-(d.positiveCenterUnits extra j (offsets[j]?.getD 0):ℝ)| ≤
      (margin:ℝ)) :
    |scaledTrue-(d.coefficients[j]?.getD 0:ℤ)| ≤ (d.errorBound:ℝ) := by
  simp only [checkPositiveCenterMargins,Bool.and_eq_true,decide_eq_true_eq] at hc
  let C := d.positiveCenterUnits extra j (offsets[j]?.getD 0)
  let B := d.coefficients[j]?.getD 0
  have H := List.all_eq_true.mp hc.2 j (List.mem_range.mpr hj)
  simp only [decide_eq_true_eq] at H
  have hmargin : |(C:ℝ)-(B:ℝ)|+(margin:ℝ) ≤ (d.errorBound:ℝ) := by exact_mod_cast H
  change |scaledTrue-(B:ℝ)| ≤ _
  have hx : scaledTrue-(B:ℝ) = (scaledTrue-(C:ℝ))+((C:ℝ)-(B:ℝ)) := by ring
  rw [hx]
  calc
    _ ≤ |scaledTrue-(C:ℝ)|+|(C:ℝ)-(B:ℝ)| := abs_add_le .. 
    _ ≤ (margin:ℝ)+|(C:ℝ)-(B:ℝ)| := add_le_add hreal le_rfl
    _ ≤ (d.errorBound:ℝ) := by rwa [add_comm]

#print axioms enclosure_of_positiveCenterMargin

end Nuttall.PointWitnessArithmeticData
