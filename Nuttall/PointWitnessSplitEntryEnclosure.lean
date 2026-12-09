import Nuttall.PointWitnessPositiveCenterGuard
import Nuttall.PointWitnessInputFormula

namespace Nuttall

open MeasureTheory Set

/-- An arithmetic data set only sees the anti-diagonal index. This
theorem splits the actual Hankel enclosure into positive moments
(including the zeroth moment) and the negative-index derivative jet.
No statement about generated numbers is assumed internally. -/
theorem pointWitness_entries_of_split_enclosure (w : PointWitnessArithmeticData)
    {t L : ℝ} (ht : 0 ≤ t) (m extra margin : ℕ) (offsets : Array ℤ)
    (hC : w.checkPositiveCenterMargins extra margin m offsets = true)
    (hpos : ∀ a < m,
      |(w.scale:ℝ)*(∫ u in Ici (0:ℝ), W5.Phi (t+u)*((L*u)^(m-1-a)/((m-1-a).factorial:ℝ))) -
         (w.positiveCenterUnits extra a (offsets[a]?.getD 0):ℝ)| ≤ (margin:ℝ))
    (hneg : ∀ a, m ≤ a → a < 2*w.dimension-1 →
      |(w.scale:ℝ)*(L^(-1-((a-m:ℕ):ℤ))*((-1:ℝ)^(a-m)*iteratedDeriv (a-m) W5.Phi t)) -
        (w.coefficients[a]?.getD 0:ℤ)| ≤ (w.errorBound:ℝ)) :
    ∀ i j, |(w.scale:ℝ)*pointWitnessScaledHankel L m w.dimension t i j-(w.b i j:ℤ)| ≤
      (w.errorBound:ℝ) := by
  intro i j
  let a := i.val+j.val
  have ha : a < 2*w.dimension-1 := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [a]
    omega
  change |(w.scale:ℝ)*pointWitnessScaledHankel L m w.dimension t i j-
      (w.coefficients[a]?.getD 0:ℤ)| ≤ _
  by_cases h : a < m
  · have hJ : i.val+j.val+(m-1-a)+1=m := by
      change a+(m-1-a)+1=m
      omega
    rw [pointWitnessScaledHankel_eq_moment ht i j hJ]
    exact w.enclosure_of_positiveCenterMargin h hC (hpos a h)
  · have h' : m≤a := Nat.le_of_not_gt h
    have hJ : i.val+j.val=m+(a-m) := by
      change a=m+(a-m)
      omega
    rw [pointWitnessScaledHankel_eq_phi_deriv i j hJ]
    exact hneg a h' ha

#print axioms pointWitness_entries_of_split_enclosure

end Nuttall
