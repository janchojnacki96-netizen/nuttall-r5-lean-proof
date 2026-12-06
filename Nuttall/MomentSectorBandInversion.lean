import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic

namespace Nuttall

/-- An inversion supported on a tridiagonal band must swap two
consecutive locations, and both assignments must be off-diagonal. -/
theorem tridiagonal_inversion_forces_adjacent {a b x y : ℤ}
    (hab : a<b) (hxy : y<x) (ha : |x-a|≤1) (hb : |y-b|≤1) :
    b=a+1 ∧ y=a ∧ x=b := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  obtain ⟨hl',hu'⟩ := abs_le.mp hb
  omega

/-- Two ordered lists constrained to a single upper bidiagonal do
not admit an inverted assignment. -/
theorem bidiagonal_no_inversion {a b x y : ℤ}
    (hab : a<b) (ha : a≤x) (ha' : x≤a+1) (hb : b≤y)
    (_hb' : y≤b+1) : x≤y := by omega

#print axioms tridiagonal_inversion_forces_adjacent
#print axioms bidiagonal_no_inversion

end Nuttall
