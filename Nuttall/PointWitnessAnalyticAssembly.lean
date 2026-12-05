import Nuttall.PointWitnessArithmeticLeading
import Nuttall.PointWitnessMixedJet

namespace Nuttall

open scoped BigOperators

private theorem leading_pointWitnessScaledHankel {L t : ℝ} (m : ℕ)
    {p n : ℕ} (hpn : p ≤ n) :
    (pointWitnessScaledHankel L m n t).submatrix (Fin.castLE hpn) (Fin.castLE hpn) =
      pointWitnessScaledHankel L m p t := by
  ext i j
  rfl

/-- Under a verified entrywise enclosure for the actual scaled Hankel
array, the arithmetic checker transfers every sign through the first
incorrect order and gives the lower bound on the integration level. -/
theorem pointWitness_signs_and_lower_of_checked_enclosure
    (d : PointWitnessArithmeticData) {m k : ℕ} {L t : ℝ}
    (hL : 0 < L) (ht : 0 ≤ t) (h : d.check (k+1) = true) (hq : k+1 ≤ d.dimension)
    (herr : ∀ i j, |(d.scale:ℝ)*pointWitnessScaledHankel L m d.dimension t i j
      -(d.b i j:ℝ)| ≤ (d.errorBound:ℝ)) :
    (∀ p : ℕ, p ≤ k → 0 < kernelMinorSign p * wronskian (psi m) p t) ∧
    kernelMinorSign (k+1) * wronskian (psi m) (k+1) t < 0 ∧
    ((m+1 : ℕ):ℕ∞) ≤ kernelIntegrationOrder (k+1) := by
  obtain ⟨hpos,hneg⟩ := d.leading_det_signed_witness_of_scaled_check h hq
    (pointWitnessScaledHankel L m d.dimension t) herr
  rw [leading_pointWitnessScaledHankel] at hneg
  have H := (pointWitnessScaledHankel_det_sign hL m (k+1) t (kernelMinorSign (k+1))).mp hneg
  rw [← wronskian_psi_eq_pointWitnessHankel_det] at H
  refine ⟨?_, H, kernelIntegrationOrder_succ_le_of_negative_wronskian (by omega) le_rfl ht H⟩
  intro p hpk
  have Hp := hpos p hpk
  rw [leading_pointWitnessScaledHankel] at Hp
  have Hp' : (-kernelMinorSign p) * (pointWitnessScaledHankel L m p t).det < 0 := by
    simpa only [neg_mul, neg_lt_zero, kernelMinorSign] using Hp
  have Ho := (pointWitnessScaledHankel_det_sign hL m p t (-kernelMinorSign p)).mp Hp'
  simpa only [neg_mul, neg_lt_zero, wronskian_psi_eq_pointWitnessHankel_det] using Ho

#print axioms pointWitness_signs_and_lower_of_checked_enclosure

end Nuttall
