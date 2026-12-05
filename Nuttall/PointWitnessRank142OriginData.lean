import Nuttall.PointWitnessPositiveCenters142

namespace Nuttall

/-- Exact dimensions and dyadic grid scale used to interpret the
unscaled moment error bound. -/
theorem witness142_origin_data :
    centerArithmetic142.dimension = 142 ∧ centerArithmetic142.scale = 2^5512 := by
  native_decide

/-- Every stored coefficient corresponding to an odd derivative is
exactly zero, not just close to the dyadic center. -/
theorem witness142_origin_odd_coefficients :
    ∀ a : Fin 87, a.val%2=1 →
      centerArithmetic142.coefficients[196+a.val]?.getD 0 = 0 := by
  native_decide

theorem witness142_coeff_zero_of_odd {a : ℕ} (hm : 196 ≤ a) (ha : a < 283)
    (h : Odd (a-196)) : centerArithmetic142.coefficients[a]?.getD 0 = 0 := by
  have H := witness142_origin_odd_coefficients ⟨a-196,by omega⟩ (Nat.odd_iff.mp h)
  simpa only [Fin.val_mk,show 196+(a-196) = a by omega] using H

#print axioms witness142_origin_data
#print axioms witness142_origin_odd_coefficients

end Nuttall
