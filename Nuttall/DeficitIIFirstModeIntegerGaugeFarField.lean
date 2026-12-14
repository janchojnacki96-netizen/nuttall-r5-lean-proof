import Nuttall.DeficitIIFirstModeIntegerGaugeAnalytic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory Metric Bornology
open Nuttall.DeficitI TruncatedDeformation CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- On the far field the physical analytic gauge has both local
guards from B95. The proof uses the very same rationalized sheet
as the checked normalization at infinity. -/
theorem firstMode_physical_outer_exp_eventually_analytic
    {a b u h R lam ε q : ℝ} {χ : ℝ → ℝ} {p : ℕ} (ell : ℂ)
    (hb : 0 < b) (hu : 0 < u) (hh : 0 < h)
    (hb₂ : b^2 = 4*u*h) (hp : q*lam = (p:ℝ))
    (hc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y∈Ioo (-b) b, a < χ y) :
    ∀ᶠ w in cocompact ℂ,
      AnalyticAt ℂ (fun z => physicalMellinOuterExponential a b u h R lam ε q χ ell z) w := by
  let T (w : ℂ) := curvedRoot a b χ w
  let v (w : ℂ) := rootSheet a u w (T w)
  have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hNZ (z : ℂ) : ∀ᶠ w in cocompact ℂ, w ≠ z :=
    (isCompact_singleton (x := z)).compl_mem_cocompact
  have hT : Tendsto (fun w => T w / w) (cocompact ℂ) (𝓝 1) := curvedRoot_at_infinity hb hc hχ
  have hAlg : ∀ᶠ w in cocompact ℂ, v w = (2 * (h:ℂ))/(w-(a:ℂ)+T w) := by
    filter_upwards [hNZ (cartPoint a b), hNZ (cartPoint a (-b))] with w hA hB
    unfold v rootSheet
    apply physical_rational_sheet_eq hu hh
    have H := curvedRoot_square (χ := χ) hA hB
    have hbc : (b:ℂ)^2 = 4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb₂
    dsimp [T]
    rw [H,←hbc]
    unfold cartPoint
    push_cast
    linear_combination -(b:ℂ)^2 * Complex.I_sq
  have hwv : Tendsto (fun w : ℂ => w*v w) (cocompact ℂ) (𝓝 (h:ℂ)) := by
    apply (physical_rational_sheet_tendsto (a := a) (h := h) hi hT (hNZ 0)).congr'
    exact hAlg.mono fun w hw => by
      change w * ((2 * (h:ℂ))/(w-(a:ℂ)+T w)) = w * v w
      rw [hw]
  have hv : Tendsto v (cocompact ℂ) (𝓝 0) := by
    have H : Tendsto (fun w : ℂ => w⁻¹ * (w*v w)) (cocompact ℂ) (𝓝 0) := by
      simpa using hi.mul hwv
    apply H.congr'
    filter_upwards [hNZ 0] with w hw
    rw [←mul_assoc,inv_mul_cancel₀ hw,one_mul]
  have hvNZ : ∀ᶠ w in cocompact ℂ, v w ≠ 0 := by
    have H := hwv.eventually (isOpen_compl_singleton.mem_nhds (show (h:ℂ) ∈ ({(0:ℂ)} : Set ℂ)ᶜ by
      simpa using hh.ne'))
    filter_upwards [H] with w hw h
    exact hw (by simp [h])
  have hOff : ∀ᶠ w in cocompact ℂ, w ∉ curvedCut b χ := by
    have H := (closedBand_compact (a:=a) hc).compl_mem_cocompact
    filter_upwards [H] with w hw hcut
    change w ∉ closedBand a b χ at hw
    have ha : a ≤ χ w.im := by
      by_cases h₁ : w.im = -b
      · rw [h₁,hL]
      by_cases h₂ : w.im = b
      · rw [h₂,hR]
      exact (hχ _ ⟨lt_of_le_of_ne hcut.1.1 (fun e => h₁ e.symm),lt_of_le_of_ne hcut.1.2 h₂⟩).le
    exact hw ⟨hcut.1,by rw [hcut.2]; exact ha,hcut.2.le⟩
  have hNear : ∀ᶠ w in cocompact ℂ, ‖v w‖ < 1 := by
    have hBall : ball (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ zero_lt_one
    filter_upwards [hv.eventually hBall] with w hw
    simpa [mem_ball,dist_zero_right] using hw
  filter_upwards [hOff,hNear,hvNZ] with w hoff hnear hv0
  have hSlit : 1-v w ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm (v w)).trans_lt hnear)
  exact firstMode_physical_outer_exp_analyticAt_integer hb hh hp hc hL hR hχ hoff hv0 hSlit

end
end Nuttall.DeficitII
