import Nuttall.PhiBargmannGeneralWronskian

namespace Nuttall

/-- Uniform-rank part of the preprint's theta-kernel tail lemma:
the single cutoff suffices simultaneously for all orders up to r. -/
theorem phiBargmann_general_tail_through_rank (r : ℕ) (t : ℝ)
    (hX : max 144 ((r:ℝ)+2) ≤ phiThetaCoordinate t) :
    ∀ p : ℕ, p ≤ r → 0 < kernelMinorSign p * wronskian W5.Phi p t := by
  intro p hp
  have hrX : (r:ℝ)+2 ≤ phiThetaCoordinate t := (le_max_right _ _).trans hX
  have hp' : (p:ℝ) ≤ (r:ℝ) := by exact_mod_cast hp
  exact phiBargmann_general_wronskian t ((le_max_left _ _).trans hX)
    (by linarith [hp', hrX])

#print axioms phiBargmann_general_tail_through_rank

end Nuttall
