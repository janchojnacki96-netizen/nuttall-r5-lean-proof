import Nuttall.DeficitIISaddleLiteralVerticalScaledTaylor

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Analytic rate control on the fixed physical-scale disk, while imposing
literal right/upper geometry only on the convex trace. -/
theorem d80_literal_vertical_action_physical_radius
    {e lam r₀ A M q s : ℝ} (S : TempoA16Saddle e lam) (χ : ℝ → ℝ)
    (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (K : Set ℂ) (hK : Convex ℝ K) (hc : z^2 ∈ K) (htK : z^2 + (s:ℂ) ∈ K)
    (he : 0 < e) (hA : 0 ≤ A) (hM : 0 ≤ M) (hz : ‖z‖ ≤ A*e)
    (ht : |s| ≤ tempoSaddleWindowRadius (2*Real.log 2) e)
    (hq : 0 < q) (hs : |s| ≤ q ^ (-2/5 : ℝ))
    (hTrace : ∀ v ∈ K ∩ closedBall (z^2) (tempoSaddleWindowRadius (2*Real.log 2) e),
      S.a < (cartPoint S.a S.b + I*v).re ∧
        S.b < (cartPoint S.a S.b + I*v).im)
    (hRate : ∀ w : ℂ, S.b < w.im →
      HasDerivAt (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (curvedRoot S.a S.b χ w * phaseM S.u S.h S.R e w) w) :
    let B := 2*Real.log 2
    let r := tempoSaddleWindowRadius B e
    let H := tempoSaddleH S.a S.b S.u S.h S.R e
    let F := fun v : ℂ =>
      c13Action e (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (cartPoint S.a S.b + I*v)
    let J := (H (z^2) + 2*z^2*deriv H (z^2))/(2*I*z)
    z * H (z^2) = ((B*e : ℝ) : ℂ) →
    ‖H (z^2)‖ ≤ 2 →
    (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
    ((A+B)*e)^2 < r₀ →
    ‖(q:ℂ) * (F (z^2+(s:ℂ)) - F (z^2) + (s:ℂ)^2/2 * J)‖
      ≤ (2*((M*(A+B)+B)*e)/r^2) * q ^ (-1/5 : ℝ) := by
  intro B r H F J hStation hCenter hBound hSmall
  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hBe : 0 < B*e := mul_pos hB he
  have hr : 0 < r := by
    unfold r tempoSaddleWindowRadius
    positivity
  have hProd : ‖z‖ * ‖H (z^2)‖ = B*e := by
    simpa only [Complex.norm_mul, Complex.norm_of_nonneg hBe.le] using
      congrArg norm hStation
  have hlo : B*e/2 ≤ ‖z‖ := by
    have h := mul_le_mul_of_nonneg_left hCenter (norm_nonneg z)
    linarith only [h,hProd]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ B*e/2) hlo 2
  have hrad : r < ‖z‖^2/2 := by
    unfold r tempoSaddleWindowRadius
    nlinarith only [hsq, pow_pos hBe 2]
  have hA2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hcross : 0 ≤ (A*e)*(B*e) := by positivity
  have hsmall' (v : ℂ) (hv : v ∈ closedBall (z^2) r) : v ∈ ball (0:ℂ) r₀ := by
    have hm : ‖v-z^2‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hv
    have htri := norm_add_le (v-z^2) (z^2)
    rw [sub_add_cancel, Complex.norm_pow] at htri
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_lt _ hSmall
    unfold r tempoSaddleWindowRadius at hm
    nlinarith only [hm, htri, hA2, hcross, sq_nonneg (B*e)]
  have hDisk : ∀ v ∈ ball (0:ℂ) r₀, AnalyticAt ℂ H v ∧ ‖H v‖ ≤ M :=
    fun v hv => ⟨disk.multiplier v hv, hBound v hv⟩
  have hG := tempoSaddleWindow_rate_bound H hB he hA hM hz hStation hCenter hDisk hSmall
  have htD : z^2+(s:ℂ) ∈ closedBall (z^2) r := by
    have hv : z^2+(s:ℂ)-z^2=(s:ℂ) := by ring
    simpa only [mem_closedBall, dist_eq_norm, hv, Complex.norm_real, Real.norm_eq_abs] using ht
  have hTrace' : ∀ v ∈ K ∩ closedBall (z^2) r,
      v ∈ ball (z^2) (‖z‖^2/2) ∧ v ∈ ball (0:ℂ) r₀ ∧
        S.a < (cartPoint S.a S.b + I*v).re ∧
        S.b < (cartPoint S.a S.b + I*v).im := by
    intro v hv
    exact ⟨mem_ball.mpr ((mem_closedBall.mp hv.2).trans_lt hrad),
      hsmall' v hv.2, hTrace v hv⟩
  exact d79_literal_vertical_action_scaled_remainder S χ α z disk
    hzre hsector K hK hc htK hr (by positivity) htD hq hs hTrace' hRate hStation
    (disk.multiplier _ (hsmall' _ (mem_closedBall_self hr.le))) hG

end
end Nuttall.DeficitII
