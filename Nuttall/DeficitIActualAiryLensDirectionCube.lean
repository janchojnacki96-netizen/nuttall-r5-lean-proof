import Nuttall.DeficitICauchyLensCircleMeet

namespace Nuttall.DeficitI
open Complex
open scoped ComplexConjugate
noncomputable section

/-- The two literal directions on the actual collar are conjugate
nontrivial cube roots of one. -/
theorem actual_airy_lens_direction_conj (side : Bool) :
    conj (cauchyAiryLensDirection side) = cauchyAiryLensDirection (!side) := by
  cases side <;> apply Complex.ext <;> simp [cauchyAiryLensDirection,neg_div]

theorem actual_airy_lens_direction_cube (side : Bool) :
    (cauchyAiryLensDirection side)^3=1 := by
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  let v := cauchyAiryLensDirection side
  have hh : v^2=conj v := by
    change (cauchyAiryLensDirection side)^2=conj (cauchyAiryLensDirection side)
    cases side <;> apply Complex.ext <;>
      simp [pow_two,cauchyAiryLensDirection,Complex.mul_re,Complex.mul_im,neg_div] <;>
      nlinarith only [hs]
  change v^3=1
  rw [pow_succ,hh,mul_comm,Complex.mul_conj,← Complex.sq_norm]
  change ((‖cauchyAiryLensDirection side‖^2 : ℝ):ℂ)=1
  rw [cauchyAiryLensDirection_unit]
  norm_num

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_airy_lens_direction_conj
#print axioms Nuttall.DeficitI.actual_airy_lens_direction_cube
