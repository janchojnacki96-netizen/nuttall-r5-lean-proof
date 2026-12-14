import Nuttall.DeficitIISaddleGaussianRemainderFromAction
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI TruncatedDeformation CurvedRoot PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Preserve the quantitative Lambert cap before the Taylor estimate
is weakened to a tolerance relative to epsilon-zero. -/
theorem eventually_d103_physical_lambert_cap (t₀ : ℝ) :
    ∀ᶠ q : ℕ in atTop, 1 ≤ Real.log (q:ℝ) ∧
      ∀ hq : 0 < q, tempoPhysicalW q hq t₀ ≤ 2*Real.log (q:ℝ) := by
  have hLog : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually (eventually_ge_atTop (max 1 (tempoLambertOffset t₀)))]
    with q hLarge
  have hL : 1 ≤ Real.log (q:ℝ) := (le_max_left _ _).trans hLarge
  have hOff : tempoLambertOffset t₀ ≤ Real.log (q:ℝ) := (le_max_right _ _).trans hLarge
  refine ⟨hL,?_⟩
  intro hq
  have hEq := tempo_physicalW_log_eq q hq t₀
  by_cases hw : 1 ≤ tempoPhysicalW q hq t₀
  · linarith only [hEq,hOff,Real.log_nonneg hw]
  · linarith only [hL,lt_of_not_ge hw]

def d103TaylorCoeff (A M B : ℝ) : ℝ :=
  64*(2048*(M*(A+B)+B)/B^4)

/-- The literal C13 Taylor remainder with the stronger log-degree-three
rate consumed by C11c, on the same physical saddle as D91. -/
theorem eventually_d103_literal_taylor_log_rate
    (t₀ A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) :
    let B := 2*Real.log 2
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      ∀ {e lam r₀ : ℝ} (S : TempoA16Saddle e lam)
        (χ : ℝ → ℝ) (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α),
      e₀/2 ≤ e → e ≤ 1/4 →
      A52StationaryData S χ z B →
      0 < z.re → |z.im| ≤ z.re →
      ‖z‖ ≤ A*e →
      ‖tempoSaddleH S.a S.b S.u S.h S.R e (z^2)-1‖ ≤ 1/16 →
      S.a < (c18W S.a S.b z).re →
      0 < S.u → 0 < S.R → S.R = S.u+S.h → lam = S.h*(2/S.R+e) →
      ContinuousOn χ (Icc (-S.b) S.b) →
      χ (-S.b) = S.a → χ S.b = S.a →
      (∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) →
      let H := tempoSaddleH S.a S.b S.u S.h S.R e
      let φ := c18LiteralPhi S.a S.b S.u S.h S.R lam e χ
      let J := (H (z^2) + 2*z^2*deriv H (z^2))/(2*I*z)
      (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
      ((A+B)*e)^2 < r₀ →
      ∀ s : ℝ, |s| ≤ c13Width (q:ℝ) →
        ‖c13Remainder q e φ (c18W S.a S.b z) ((q:ℂ)*J/2) s‖ ≤
          d103TaylorCoeff A M B * (Real.log (q:ℝ))^3 * c13Scale (q:ℝ) := by
  intro B
  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hBhi : B ≤ 2 := by
    unfold B
    linarith only [Real.log_two_lt_d9]
  filter_upwards [eventually_d90_c13_width_le_saddle_radius t₀,
    eventually_d103_physical_lambert_cap t₀] with q HWin HW
  intro hq e₀ e lam r₀ S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    H φ J hBound hRadius s hs
  have he₀ : 0 < e₀ := by
    change 0 < 1 / tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have he : 0 < e := (half_pos he₀).trans_le heLo
  have hWin := HWin hq e heLo heSmall
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hse : c13Scale (q:ℝ) ≤ e := by
    have hh := pow_le_pow_left₀ (mul_nonneg hB.le he.le)
      (mul_le_mul_of_nonneg_right hBhi he.le) 2
    have hW : (c13Scale (q:ℝ))^2 ≤ (B*e)^2/32 := hWin
    apply le_of_not_gt
    intro ht
    have ht' := (sq_lt_sq₀ he.le (c13_scale_pos hqR).le).mpr ht
    nlinarith only [hh,hW,ht',sq_nonneg e]
  have hLocal := d89_literal_action_on_c13_window q S χ α z disk hData
    hzre hsector he heSmall hA hM hz hq (hs.trans hWin) hs hse
    hV hRight hu hR hS hl hχc hL hRχ hχ
  have hw : 0 < tempoPhysicalW q hq t₀ := tempo_physicalW_pos q hq t₀
  have hInv : 1/e ≤ 4*Real.log (q:ℝ) := by
    calc
      _ ≤ 1/(e₀/2) := one_div_le_one_div_of_le (half_pos he₀) heLo
      _ = 2*tempoPhysicalW q hq t₀ := by
        change 1/((1/tempoPhysicalW q hq t₀)/2) = _
        field_simp [hw.ne']
        <;> ring
      _ ≤ _ := by linarith only [HW.2 hq]
  have hRate : c13Scale (q:ℝ)/e^3 ≤
      (4*Real.log (q:ℝ))^3*c13Scale (q:ℝ) := by
    calc
      _ = (1/e)^3*c13Scale (q:ℝ) := by field_simp [he.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (one_div_nonneg.mpr he.le) hInv 3)
        (c13_scale_pos hqR).le
  have hLocal' := hLocal hBound hRadius
  change _ ≤ (2*((M*(A+B)+B)*e)/(tempoSaddleWindowRadius B e)^2) *
    (q:ℝ)^(-1/5:ℝ) at hLocal'
  rw [d84_saddle_window_remainder_scale hB he] at hLocal'
  have hScale : (q:ℝ)^(-1/5:ℝ) = c13Scale (q:ℝ) := by
    unfold c13Scale
    congr 1 <;> ring
  rw [hScale] at hLocal'
  rw [d92_c13_remainder_exact]
  refine hLocal'.trans ?_
  unfold d103TaylorCoeff
  calc
    _ ≤ (2048*(M*(A+B)+B)/B^4)*((4*Real.log (q:ℝ))^3*c13Scale (q:ℝ)) :=
      mul_le_mul_of_nonneg_left hRate (by positivity)
    _ = _ := by ring


end
end Nuttall.DeficitII
