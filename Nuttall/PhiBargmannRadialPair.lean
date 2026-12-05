import Nuttall.PhiBargmannRadialMoments
import Mathlib.Tactic.Ring

namespace Nuttall

open MeasureTheory Set

/-- Two radial integrations cancel the two factorial denominators
in the square of a normalized Bargmann coefficient. -/
theorem bargmann_radial_pair_factorial (i j : ℕ) (u : ℝ) :
    (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0,
      (u/((i.factorial:ℝ)*(j.factorial:ℝ))) *
      (((2*r)*((r^2)^i*Real.exp (-(r^2)))) *
       ((2*s)*((s^2)^j*Real.exp (-(s^2)))))) = u := by
  let c := u/((i.factorial:ℝ)*(j.factorial:ℝ))
  have inner (r : ℝ) :
      (∫ s : ℝ in Ioi 0, c *
        (((2*r)*((r^2)^i*Real.exp (-(r^2)))) *
         ((2*s)*((s^2)^j*Real.exp (-(s^2)))))) =
      c*((2*r)*((r^2)^i*Real.exp (-(r^2))))*(j.factorial:ℝ) := by
    simp_rw [integral_const_mul, bargmann_radial_factorial]
    ring
  change (∫ r : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, c * _) = u
  simp_rw [inner]
  rw [integral_mul_const,integral_const_mul,bargmann_radial_factorial]
  dsimp [c]
  field_simp [show (i.factorial:ℝ) ≠ 0 by positivity,
    show (j.factorial:ℝ) ≠ 0 by positivity]

#print axioms bargmann_radial_pair_factorial

end Nuttall
