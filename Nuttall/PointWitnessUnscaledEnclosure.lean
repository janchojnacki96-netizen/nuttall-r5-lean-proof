import Nuttall.PointWitnessSplitEntryEnclosure

namespace Nuttall

open MeasureTheory Set

private theorem scale_abs_sub_ratio {s e x c : ℝ} (hs : 0 < s)
    (h : |x-c/s| ≤ e/s) : |s*x-c| ≤ e := by
  rw [show s*x-c = s*(x-c/s) by field_simp [hs.ne'] <;> ring]
  rw [abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by field_simp [hs.ne'])

/-- Formulate both obligations in the scale of the analytic moment and
derivative estimates, rather than multiplying them by the huge grid
scale used in integer residual checks. -/
theorem pointWitness_entries_of_unscaled_enclosure (w : PointWitnessArithmeticData)
    {t L : ℝ} (ht : 0 ≤ t) (hs : 0 < (w.scale:ℝ))
    (m extra margin : ℕ) (offsets : Array ℤ)
    (hC : w.checkPositiveCenterMargins extra margin m offsets = true)
    (hpos : ∀ a < m,
      |(∫ u in Ici (0:ℝ), W5.Phi (t+u)*((L*u)^(m-1-a)/((m-1-a).factorial:ℝ))) -
         (w.positiveCenterUnits extra a (offsets[a]?.getD 0):ℝ)/(w.scale:ℝ)| ≤
           (margin:ℝ)/(w.scale:ℝ))
    (hneg : ∀ a, m ≤ a → a < 2*w.dimension-1 →
      |L^(-1-((a-m:ℕ):ℤ))*((-1:ℝ)^(a-m)*iteratedDeriv (a-m) W5.Phi t) -
        (w.coefficients[a]?.getD 0:ℤ)/(w.scale:ℝ)| ≤
          (w.errorBound:ℝ)/(w.scale:ℝ)) :
    ∀ i j, |(w.scale:ℝ)*pointWitnessScaledHankel L m w.dimension t i j-(w.b i j:ℤ)| ≤
      (w.errorBound:ℝ) :=
  pointWitness_entries_of_split_enclosure w ht m extra margin offsets hC
    (fun a ha => scale_abs_sub_ratio hs (hpos a ha))
    (fun a h₁ h₂ => scale_abs_sub_ratio hs (hneg a h₁ h₂))

#print axioms pointWitness_entries_of_unscaled_enclosure

end Nuttall
