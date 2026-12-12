import Nuttall.DeficitISecondOrderArithmetic
import Nuttall.ReverseSignRegularity

/-! The second-order arithmetic can be audited without the Mellin,
Airy, or Cauchy construction. The larger sign window is an explicit
conditional input, not a result of the first-order sign theorem. -/
namespace Nuttall.DeficitI

open Filter

/-- Turn the larger §10 Wronskian window into its claimed bound at
the actual weak reverse-sign-regular integration minimum. -/
theorem eventually_kernelIntegrationOrder_deficit_second_order_of_sign_window
    {δ η : ℝ} (hδη : δ < η)
    (hsign : ∀ᶠ q : ℕ in atTop,
      signRegularWronskians (2 * q)
        (q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊)) :
    ∀ᶠ r : ℕ in atTop,
      2 * (r : ℝ) / (Real.log (r : ℝ) - Real.log (Real.log (r : ℝ)) +
        1 - Real.log Real.pi + η) ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) := by
  obtain ⟨Q, hSign⟩ := eventually_atTop.1 hsign
  filter_upwards [eventually_secondOrderRankPullback hδη Q] with r hr
  obtain ⟨q, hq, hrank, hgain⟩ := hr
  have hrr := (hSign q hq).strictReverseSignRegular.reverseSignRegular.mono hrank
  have hm := kernelIntegrationOrder_le_of_reverseSignRegular hrr
  have hfinite : kernelIntegrationOrder r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hm
  rw [← ENat.natCast_toNat hfinite] at hm
  have hmN : (kernelIntegrationOrder r).toNat ≤ 2 * q := by exact_mod_cast hm
  have hmR : ((kernelIntegrationOrder r).toNat : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hmN
  have hD : Real.log (r : ℝ) - Real.log (Real.log (r : ℝ)) +
      1 - Real.log Real.pi + η = 1 + secondOrderWindowDenom η (r : ℝ) := by
    unfold secondOrderWindowDenom
    ring
  rw [hD, mul_div_assoc]
  linarith only [hgain, hmR]

/-- §10 with the manuscript's quantifiers. Its only analytic
premise is the larger sign window for every fixed positive δ. -/
theorem eventually_kernelIntegrationOrder_deficit_second_order_of_sign_windows
    (hsign : ∀ δ : ℝ, 0 < δ → ∀ᶠ q : ℕ in atTop,
      signRegularWronskians (2 * q)
        (q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊))
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      2 * (r : ℝ) / (Real.log (r : ℝ) - Real.log (Real.log (r : ℝ)) +
        1 - Real.log Real.pi + η) ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) :=
  eventually_kernelIntegrationOrder_deficit_second_order_of_sign_window (half_lt_self hη)
    (hsign (η/2) (half_pos hη))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.eventually_kernelIntegrationOrder_deficit_second_order_of_sign_window
#print axioms Nuttall.DeficitI.eventually_kernelIntegrationOrder_deficit_second_order_of_sign_windows
