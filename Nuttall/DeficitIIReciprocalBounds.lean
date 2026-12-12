import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Algebraic combination of the two deficit bounds. -/
namespace Nuttall.DeficitII

theorem reciprocal_deficit_error_le {r deficit L η : ℝ} (hr : 0 < r)
    (hminus : 0 < L + 1 - η) (hplus : 0 < L + 1 + η)
    (hlower : 2 * r / (L + 1 + η) ≤ deficit)
    (hupper : deficit ≤ 2 * r / (L + 1 - η)) :
    0 < deficit ∧ |2 * r / deficit - (L + 1)| ≤ η := by
  have hd : 0 < deficit :=
    (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hr) hplus).trans_le hlower
  have hleft : L + 1 - η ≤ 2 * r / deficit := by
    apply (le_div_iff₀ hd).2
    simpa only [mul_comm (L + 1 - η) deficit] using (le_div_iff₀ hminus).1 hupper
  have hright : 2 * r / deficit ≤ L + 1 + η := by
    apply (div_le_iff₀ hd).2
    simpa only [mul_comm (L + 1 + η) deficit] using (div_le_iff₀ hplus).1 hlower
  refine ⟨hd, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith only [hleft]
  · linarith only [hright]

end Nuttall.DeficitII
