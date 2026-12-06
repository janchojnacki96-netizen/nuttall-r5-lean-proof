import Nuttall.PointWitnessRank142OriginData
import Nuttall.PointWitnessRank142Enclosure
import Nuttall.PointWitnessUnscaledEnclosure
import Nuttall.WitnessParity

namespace Nuttall

open MeasureTheory Set

private theorem witness142_centerArithmetic_eq : centerArithmetic142 = arithmeticWitness142 := rfl

/-- After parity the 43 odd negative-index entries are no longer
numerical obligations. The remaining even jets and all positive moments
are stated with their original analytic rather than integer scaling. -/
theorem pointWitness142_of_even_origin_enclosures
    (hParity : Function.Even W5.Phi)
    (hpos : ∀ a < 196,
      |(∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^(195-a)/((195-a).factorial:ℝ))) -
         (centerArithmetic142.positiveCenterUnits 512 a
           (witness142PositiveCenterOffsets[a]?.getD 0):ℝ)/(centerArithmetic142.scale:ℝ)| ≤
            (2:ℝ)^(-3580:ℤ))
    (hneg : ∀ a, 196 ≤ a → a < 283 → Even (a-196) →
      |(256:ℝ)^(-1-((a-196:ℕ):ℤ))*
        ((-1:ℝ)^(a-196)*iteratedDeriv (a-196) W5.Phi 0) -
        (centerArithmetic142.coefficients[a]?.getD 0:ℤ)/(centerArithmetic142.scale:ℝ)| ≤
          (centerArithmetic142.errorBound:ℝ)/(centerArithmetic142.scale:ℝ)) :
    (∀ p : ℕ, p ≤ 141 → 0 < kernelMinorSign p * wronskian (psi 196) p 0) ∧
    kernelMinorSign 142 * wronskian (psi 196) 142 0 < 0 ∧
    ((197 : ℕ):ℕ∞) ≤ kernelIntegrationOrder 142 := by
  have hs : (centerArithmetic142.scale:ℝ) = (2:ℝ)^5512 := by
    exact_mod_cast witness142_origin_data.2
  have hs₀ : 0 < (centerArithmetic142.scale:ℝ) := by rw [hs]; positivity
  have hm : ((2^1932:ℕ):ℝ)/(centerArithmetic142.scale:ℝ) = (2:ℝ)^(-3580:ℤ) := by
    rw [hs, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast (2:ℝ) 1932,← zpow_natCast (2:ℝ) 5512,
      ← zpow_sub₀ (by norm_num : (2:ℝ)≠0)] <;> rfl
  have H := pointWitness_entries_of_unscaled_enclosure centerArithmetic142
    (t:=0) (L:=256) le_rfl hs₀ 196 512 (2^1932) witness142PositiveCenterOffsets
    witness142PositiveCenterMargins_checked (by
      intro a ha
      simpa only [zero_add,hm] using hpos a ha)
    (by
      intro a ha hb
      rw [witness142_origin_data.1] at hb
      have hb' : a < 283 := by omega
      rcases Nat.even_or_odd (a-196) with he|ho
      · exact hneg a ha hb' he
      · have Hzero := iteratedDeriv_even_origin_eq_zero_of_odd hParity ho
        rw [Hzero,witness142_coeff_zero_of_odd ha hb' ho]
        simp only [Int.cast_zero,mul_zero,zero_div,sub_self,abs_zero]
        positivity)
  rw [witness142_centerArithmetic_eq] at H
  exact pointWitness142_signs_and_lower_of_enclosure H

#print axioms pointWitness142_of_even_origin_enclosures

end Nuttall
