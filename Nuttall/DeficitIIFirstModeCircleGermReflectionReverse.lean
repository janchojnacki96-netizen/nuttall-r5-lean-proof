import Nuttall.DeficitIIFirstModeCircleCommonRowGerm

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI OuterReflection Airy Airy.Saddle
open scoped ComplexConjugate Matrix
noncomputable section
set_option autoImplicit false

/-- Recover precisely the upper germ at the reflected point, without
conjugating the lower source row or changing its coefficients. -/
theorem firstMode_circle_reflected_parametrix_germ_reverse
    (PU : ℂ → Mat) {w : ℂ}
    (hC : ContinuousAt (lowerParametrixReflection PU) w)
    (hU : IsUnit (lowerParametrixReflection PU w)) :
    ContinuousAt PU (conj w) ∧ IsUnit (PU (conj w)) := by
  have hInv : lowerParametrixReflection (lowerParametrixReflection PU)=PU := by
    funext z
    ext i j
    simp [lowerParametrixReflection]
  have h := firstMode_circle_reflected_parametrix_continuousAt_and_unit
    (lowerParametrixReflection PU) (w:=conj w)
      (by simpa only [Complex.conj_conj] using hC) (by simpa only [Complex.conj_conj] using hU)
  simpa only [hInv] using h

end
end Nuttall.DeficitII
