import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Nuttall.DeficitII

noncomputable section

/-- Limiting real profile in Tempo (12). -/
def tempoLimitingProfile (B v : ℝ) : ℝ :=
  2 * B^2 * Real.sqrt v - (2/3) * (Real.sqrt v)^3 - (4/3) * B^3

theorem tempoLimitingProfile_factor (B v : ℝ) :
    tempoLimitingProfile B v =
      -(2/3) * (Real.sqrt v - B)^2 * (Real.sqrt v + 2*B) := by
  unfold tempoLimitingProfile
  ring

/-- Explicit quadratic gap on a bounded scaled interval.
This is the limiting profile only, not the physical phase. -/
theorem tempoLimitingProfile_gap {B v V : ℝ}
    (hB : 0 < B) (hv : 0 ≤ v) (hvV : v ≤ V) :
    tempoLimitingProfile B v ≤
      -(4*B / (3*(Real.sqrt V+B)^2)) * (v-B^2)^2 := by
  have hs : Real.sqrt v ≤ Real.sqrt V := Real.sqrt_le_sqrt hvV
  have hL : 0 ≤ Real.sqrt v + B := by positivity
  have hU : 0 < Real.sqrt V + B := by positivity
  have hsq : (Real.sqrt v + B)^2 ≤ (Real.sqrt V + B)^2 :=
    pow_le_pow_left₀ hL (by linarith) 2
  have hdiff : (v-B^2)^2 = (Real.sqrt v+B)^2 * (Real.sqrt v-B)^2 := by
    calc
      _ = ((Real.sqrt v)^2 - B^2)^2 := by rw [Real.sq_sqrt hv]
      _ = _ := by ring
  have hd : (v-B^2)^2 ≤ (Real.sqrt V+B)^2*(Real.sqrt v-B)^2 := by
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hc : (4*B / (3*(Real.sqrt V+B)^2)) * (v-B^2)^2
      ≤ (4*B/3)*(Real.sqrt v-B)^2 := by
    calc
      _ ≤ (4*B/(3*(Real.sqrt V+B)^2)) *
          ((Real.sqrt V+B)^2*(Real.sqrt v-B)^2) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp [hU.ne'] <;> ring
  have hshape : tempoLimitingProfile B v ≤ -(4*B/3)*(Real.sqrt v-B)^2 := by
    rw [tempoLimitingProfile_factor]
    have hn := mul_nonneg (Real.sqrt_nonneg v) (sq_nonneg (Real.sqrt v-B))
    nlinarith only [hn]
  linarith only [hshape, hc]

end
end Nuttall.DeficitII
