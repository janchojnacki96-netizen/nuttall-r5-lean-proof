import Nuttall.PointWitnessIndependentReplayData
import Nuttall.PointWitnessRank142OriginAssembly
import Nuttall.PointWitnessRank142NegativeSound
import Nuttall.WeightedThetaDerivativeDirect

namespace Nuttall

open MeasureTheory Set

/-- Transfer a real moment estimate around the independently replayed
array to the centre required by the existing rank-142 origin assembly.
The checked replay distance is much smaller than the extra half radius. -/
theorem pointWitness142_of_origin_replay
    (hReplay : ∀ a : ℕ, a < 196 →
      |(∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^(195-a)/((195-a).factorial:ℝ))) -
         ((witness142IndependentReplay[a]?.getD 0:ℤ):ℝ)/(2:ℝ)^5000| ≤
          (2:ℝ)^(-3581:ℤ)) :
    (∀ p : ℕ, p ≤ 141 → 0 < kernelMinorSign p * wronskian (psi 196) p 0) ∧
    kernelMinorSign 142 * wronskian (psi 196) 142 0 < 0 ∧
    ((197 : ℕ):ℕ∞) ≤ kernelIntegrationOrder 142 := by
  apply pointWitness142_of_even_origin_enclosures phi_even_direct _ rank142_even_origin_enclosures
  intro a ha
  let R : ℤ := witness142IndependentReplay[a]?.getD 0
  let C : ℤ := centerArithmetic142.positiveCenterUnits 512 a
    (witness142PositiveCenterOffsets[a]?.getD 0)
  have hc : (centerArithmetic142.scale:ℝ) = (2:ℝ)^5512 := by
    rw [witness142_origin_data.2,Nat.cast_pow,Nat.cast_ofNat]
  have H := witness142_independent_replay_checked.2
  simp only [PointWitnessArithmeticData.checkPositiveCenterReplay,
    Bool.and_eq_true,decide_eq_true_eq] at H
  have H' := List.all_eq_true.mp H.2 a (List.mem_range.mpr ha)
  simp only [decide_eq_true_eq] at H'
  have hRaw : |(2^512:ℤ)*R-C| ≤ ((2^576:ℕ):ℤ) := H'
  have hCast : ((|(2^512:ℤ)*R-C|:ℤ):ℝ) ≤ (((2^576:ℕ):ℤ):ℝ) :=
    Int.cast_le.mpr hRaw
  have hD : |(2:ℝ)^512*(R:ℝ)-(C:ℝ)| ≤ (2:ℝ)^576 := by
    simpa only [Int.cast_abs,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
      Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat] using hCast
  have hscale : (2:ℝ)^512/(2:ℝ)^5512 = (2:ℝ)^(-5000:ℤ) := by
    rw [← zpow_natCast (2:ℝ) 512,← zpow_natCast (2:ℝ) 5512,
      ← zpow_sub₀ (by norm_num : (2:ℝ)≠0)] <;> rfl
  have hdrift : (2:ℝ)^576/(2:ℝ)^5512 = (2:ℝ)^(-4936:ℤ) := by
    rw [← zpow_natCast (2:ℝ) 576,← zpow_natCast (2:ℝ) 5512,
      ← zpow_sub₀ (by norm_num : (2:ℝ)≠0)] <;> rfl
  have hR : ((2:ℝ)^512*(R:ℝ))/(2:ℝ)^5512 = (R:ℝ)/(2:ℝ)^5000 := by
    rw [mul_comm, mul_div_assoc, hscale, zpow_neg, div_eq_mul_inv] <;> rfl
  have hNear : |(R:ℝ)/(2:ℝ)^5000 - (C:ℝ)/(centerArithmetic142.scale:ℝ)| ≤
      (2:ℝ)^(-4936:ℤ) := by
    rw [hc,← hR,← sub_div,abs_div,abs_of_nonneg (by positivity : 0≤(2:ℝ)^5512),← hdrift]
    exact div_le_div_of_nonneg_right hD (by positivity)
  have hRad : (2:ℝ)^(-3581:ℤ)+(2:ℝ)^(-4936:ℤ) ≤ (2:ℝ)^(-3580:ℤ) := by
    calc
      _ ≤ 2*(2:ℝ)^(-3581:ℤ) := by
        have h : (2:ℝ)^(-4936:ℤ) ≤ (2:ℝ)^(-3581:ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by decide)
        linarith only [h]
      _ = _ := by
        calc
          _ = (2:ℝ)^(1:ℤ)*(2:ℝ)^(-3581:ℤ) := by rw [zpow_one]
          _ = _ := by rw [← zpow_add₀ (by norm_num : (2:ℝ)≠0)] <;> rfl
  let I := ∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^(195-a)/((195-a).factorial:ℝ))
  change |I-(C:ℝ)/(centerArithmetic142.scale:ℝ)| ≤ _
  rw [show I-(C:ℝ)/(centerArithmetic142.scale:ℝ) =
    (I-(R:ℝ)/(2:ℝ)^5000)+((R:ℝ)/(2:ℝ)^5000-(C:ℝ)/(centerArithmetic142.scale:ℝ)) by ring]
  exact (abs_add_le ..).trans ((add_le_add (hReplay a ha) hNear).trans hRad)

#print axioms pointWitness142_of_origin_replay

end Nuttall
