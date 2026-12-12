import Nuttall.DeficitISeparatedIdentity

namespace Nuttall.DeficitI

open Filter

/-- The verified real regions leave only the finite complex window. -/
theorem eventually_deficit_lower_of_complex_1400
    (hcomplex : ∀ k : ℝ, 0 < k → k < 1 → ComplexRegionInput 1400 k)
    (c : ℝ) (hc : 0 < c) (hc2 : c < 2) :
    ∀ᶠ r : ℕ in atTop,
      c * (r : ℝ) / Real.log (r : ℝ) ≤
        2 * (r : ℝ) - (kernelIntegrationOrder r).toNat :=
  eventually_deficit_lower_of_regions large_region_1400 hcomplex c hc hc2

end Nuttall.DeficitI
