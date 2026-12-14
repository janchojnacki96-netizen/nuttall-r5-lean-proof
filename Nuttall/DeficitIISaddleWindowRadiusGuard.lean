import Nuttall.DeficitIISaddleRealWindowAction
import Nuttall.DeficitIISaddlePhysicalTaylorBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

/-- The entire C13 window eventually lies inside the D89 Taylor radius,
uniformly for the physical epsilons. This is obtained from the stronger
D85 scale bound without a new Lambert estimate. -/
theorem eventually_d90_c13_width_le_saddle_radius (t₀ : ℝ) :
    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        let e₀ := tempoPhysicalEps q hq t₀
        ∀ e : ℝ, e₀/2 ≤ e → e ≤ 1/4 →
          c13Width (q:ℝ) ≤ tempoSaddleWindowRadius (2*Real.log 2) e := by
  let B := 2*Real.log 2
  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  filter_upwards [eventually_d85_physical_saddle_scale_small t₀
    (η := B/16) (by positivity)] with q H
  intro hq e₀ e he heSmall
  have he₀ : 0 < e₀ := by
    change 0 < 1 / tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have hePos : 0 < e := (half_pos he₀).trans_le he
  have he1 : e ≤ 1 := by linarith
  have he01 : e₀ ≤ 1 := by linarith
  have he2 : e^2 ≤ 1 := (pow_le_pow_left₀ hePos.le he1 2).trans_eq (one_pow 2)
  have he02 : e₀^2 ≤ 1 := (pow_le_pow_left₀ he₀.le he01 2).trans_eq (one_pow 2)
  have hp : e^3*e₀^2 ≤ e := by
    have hh := mul_le_mul he2 he02 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    have hmul := mul_le_mul_of_nonneg_left hh hePos.le
    nlinarith only [hmul]
  have hScale : c13Scale (q:ℝ) ≤ B*e/16 := by
    have h0 := (div_lt_iff₀ (by positivity : 0 < e^3*e₀^2)).mp (H hq e he)
    have hh := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ B/16)
    linarith only [h0,hh]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hsquare := pow_le_pow_left₀ (c13_scale_pos hqR).le hScale 2
  change (c13Scale (q:ℝ))^2 ≤ (B*e)^2/32
  nlinarith only [hsquare,sq_nonneg (B*e)]

end
end Nuttall.DeficitII
