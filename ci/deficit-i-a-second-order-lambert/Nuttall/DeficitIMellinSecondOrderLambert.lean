import Nuttall.DeficitIMellinSaddleClearance
import Mathlib.Analysis.SpecificLimits.Basic

/-! The sharp uniform upper Lambert scale needed in §10. Compare
against a test value of (w+log w), rather than import an inversion
or assume a limiting choice of the saddle parameters. -/

noncomputable section

namespace Nuttall.DeficitI

open Filter
open scoped Topology

set_option autoImplicit false

def mellinSecondOrderLambertOffset : ℝ := 5/4 - Real.log (4*Real.pi)

private theorem mellinW_log_add_le_secondOrderOffset
    {q : ℕ} {X : ℝ} (hq : 0 < q) (hX : 0 < X) (hπ : Real.pi ≤ X) :
    let W := mellinW q X hq hX
    W + Real.log W ≤ Real.log (q:ℝ) + mellinSecondOrderLambertOffset := by
  intro W
  obtain ⟨hW,hWe⟩ := mellinW_spec hq hX
  change 0 < W at hW
  change W * Real.exp W = Real.exp (5/4) * (q:ℝ) / (4*X) at hWe
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hCap : W * Real.exp W ≤ Real.exp (5/4) * (q:ℝ) / (4*Real.pi) := by
    rw [hWe]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hπ (by norm_num))
  have H := Real.log_le_log (mul_pos hW (Real.exp_pos _)) hCap
  rw [Real.log_mul hW.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_div (mul_pos (Real.exp_pos _) hqR).ne' (by positivity : (4*Real.pi:ℝ) ≠ 0),
    Real.log_mul (Real.exp_pos _).ne' hqR.ne', Real.log_exp] at H
  unfold mellinSecondOrderLambertOffset
  linarith only [H]

/-- Uniform in every (Xgepi). The error margin can be any fixed
positive real number; the rank threshold is chosen before X. -/
theorem eventually_mellinW_le_secondOrder_envelope (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq : 0 < q) {X : ℝ} (hX : 0 < X), Real.pi ≤ X →
      mellinW q X hq hX ≤
        Real.log (q:ℝ) - Real.log (Real.log (q:ℝ)) + mellinSecondOrderLambertOffset + σ := by
  let L (q : ℕ) := Real.log (q:ℝ)
  let Y (q : ℕ) := L q - Real.log (L q) + mellinSecondOrderLambertOffset + σ
  let G (q : ℕ) := Y q / L q
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun q : ℕ => Real.log (L q) / L q) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hC : Tendsto (fun q : ℕ => (mellinSecondOrderLambertOffset+σ) / L q)
      atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=mellinSecondOrderLambertOffset+σ)).div_atTop hL
  have hRatio : Tendsto G atTop (𝓝 1) := by
    have H := ((tendsto_const_nhds (x:=(1:ℝ))).sub hLL).add hC
    simp only [sub_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with q hLp
    change 1 - Real.log (L q)/L q + (mellinSecondOrderLambertOffset+σ)/L q = Y q/L q
    dsimp only [Y]
    field_simp [hLp.ne'] <;> ring
  have hlogG : Tendsto (fun q : ℕ => Real.log (G q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hRatio
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
    (tendsto_order.1 hRatio).1 0 zero_lt_one,
    (tendsto_order.1 hlogG).1 (-σ) (neg_lt_zero.mpr hσ)] with q hLp hGp hg
  intro hq X hX hπ
  have hYp : 0 < Y q := by
    simpa only [zero_mul] using (lt_div_iff₀ hLp).1 (show 0 < Y q/L q from hGp)
  have hlogY : Real.log (Y q) = Real.log (L q) + Real.log (G q) := by
    dsimp only [G]
    rw [Real.log_div hYp.ne' hLp.ne']
    ring
  have hYC : L q + mellinSecondOrderLambertOffset ≤ Y q + Real.log (Y q) := by
    have hY : Y q = L q - Real.log (L q) + mellinSecondOrderLambertOffset + σ := rfl
    linarith only [hlogY,hY,hg]
  change mellinW q X hq hX ≤ Y q
  by_contra! hBad
  have hMono := Real.log_le_log hYp hBad.le
  have hUpper : mellinW q X hq hX + Real.log (mellinW q X hq hX) ≤
      L q + mellinSecondOrderLambertOffset :=
    mellinW_log_add_le_secondOrderOffset hq hX hπ
  linarith only [hMono,hBad,hUpper,hYC]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.eventually_mellinW_le_secondOrder_envelope
