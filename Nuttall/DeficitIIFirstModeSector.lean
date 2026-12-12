import Nuttall.DeficitIIFirstModeAnalytic
import Nuttall.DeficitIPhysicalCutClearance
import Nuttall.LimitTwoGammaSectorShift
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.LimitTwo

noncomputable section

set_option autoImplicit false

/-- Exact shifted Stirling formula in the sector
    Re v >= -|v|/2, including negative Re v. -/
theorem gammaRatio_eq_exp_sector
    {v : ℂ}
    (hsector : -‖v‖ / 2 ≤ v.re)
    (hlarge : 9 ≤ ‖v‖) :
    gammaRatio v =
      Complex.exp
        (gammaSectorStirlingShiftRemainder v (5/4)) ∧
    ‖gammaSectorStirlingShiftRemainder v (5/4)‖
      ≤ 9 / ‖v‖ := by

  have hv0 : v ≠ 0 := by
    intro H
    subst v
    norm_num at hlarge

  obtain ⟨hGamma, herror⟩ :=
    Gamma_pos_shift_eq_sectorStirling
      (w := v)
      (η := (1/4 : ℝ))
      (s := (5/4 : ℝ))
      (by norm_num)
      (by norm_num)
      (by linarith only [hsector])
      hv0
      (by norm_num)
      (le_trans (by norm_num) hlarge)

  have hC :
      (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by positivity [Real.pi_pos])).ne'

  have hden :
      (Real.sqrt (2 * Real.pi) : ℂ) *
        Complex.exp
          ((v + ((5/4 : ℝ) : ℂ) - 1/2) *
            Complex.log v - v) ≠ 0 :=
    mul_ne_zero hC (Complex.exp_ne_zero _)

  constructor
  · unfold gammaRatio
    rw [hGamma, Complex.exp_add, ← mul_assoc,
      mul_div_cancel_left₀ _ hden]
  · exact herror.trans
      (div_le_div_of_nonneg_right
        (by norm_num) (norm_nonneg _))

/-- Uniform relative error for the actual shifted
    Gamma ratio, not the unshifted Stirling ratio. -/
theorem gammaRatio_error_sector
    {v : ℂ}
    (hsector : -‖v‖ / 2 ≤ v.re)
    (hlarge : 9 ≤ ‖v‖) :
    ‖gammaRatio v - 1‖ ≤ 18 / ‖v‖ := by

  obtain ⟨heq, herr⟩ :=
    gammaRatio_eq_exp_sector hsector hlarge

  have hvpos : 0 < ‖v‖ := by
    linarith

  have hsmall :
      ‖gammaSectorStirlingShiftRemainder v (5/4)‖
        ≤ 1 :=
    herr.trans ((div_le_one hvpos).2 hlarge)

  rw [heq]

  exact (Complex.norm_exp_sub_one_le hsmall).trans
    ((mul_le_mul_of_nonneg_left
      herr (by norm_num)).trans_eq (by ring))

/-- A correction factor within distance 1/2 of one
    lies in the principal logarithm domain. -/
private theorem slit_of_half
    {z : ℂ}
    (hz : ‖z - 1‖ ≤ 1/2) :
    z ∈ Complex.slitPlane := by
  have H :=
    Complex.mem_slitPlane_of_norm_lt_one
      (show ‖z - 1‖ < 1 by linarith)
  rw [show (1 : ℂ) + (z - 1) = z by ring] at H
  exact H

/-- The first-mode factors on a sector extending
    into the left half-plane. The large parameter
    is d*|w|, not d*Re w. -/
theorem firstMode_sector_factor_data
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hsector : -‖w‖ / 2 ≤ w.re)
    (hlarge : 144 ≤ d * ‖w‖) :
    w ∈ Complex.slitPlane ∧
    ‖ratFactor d w - 1‖ ≤ 1/2 ∧
    ‖gammaFactor d w - 1‖ ≤ 1/2 := by

  have hw0 : w ≠ 0 := by
    intro H
    subst w
    norm_num at hlarge

  have hs : w ∈ Complex.slitPlane := by
    simpa using
      (translated_slit_of_sector
        (w := w) (η := (1/4 : ℝ))
        (u := (0 : ℝ))
        (by norm_num) (by norm_num)
        (by linarith only [hsector])
        hw0 (by norm_num))

  let v : ℂ := (d : ℂ) * w / 4

  have hvn : ‖v‖ = d * ‖w‖ / 4 := by
    dsimp [v]
    rw [show (d : ℂ) * w / 4 =
        ((d / 4 : ℝ) : ℂ) * w by
          push_cast
          ring]
    rw [norm_mul, Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_nonneg
        (show 0 ≤ d / 4 by positivity)]
    ring

  have hvre : v.re = d * w.re / 4 := by
    dsimp [v]
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.div_ofReal_re]
    simp [Complex.mul_re]

  have hvs : -‖v‖ / 2 ≤ v.re := by
    rw [hvn, hvre]
    have H :=
      mul_le_mul_of_nonneg_left hsector hd.le
    linarith only [H]

  have hvlarge : 36 ≤ ‖v‖ := by
    rw [hvn]
    linarith only [hlarge]

  have hvpos : 0 < ‖v‖ := by
    linarith only [hvlarge]

  have hG : ‖gammaFactor d w - 1‖ ≤ 1/2 := by
    change ‖gammaRatio v - 1‖ ≤ 1/2
    exact (gammaRatio_error_sector hvs
      (by linarith only [hvlarge])).trans
      ((div_le_iff₀ hvpos).2
        (by linarith only [hvlarge]))

  have hA : ‖ratFactor d w - 1‖ ≤ 1/2 := by
    unfold ratFactor
    rw [show
      1 - ((d : ℂ) * w)⁻¹ - 1 =
        -((d : ℂ) * w)⁻¹ by ring,
      norm_neg, norm_inv, norm_mul,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, ← one_div]
    exact
      (div_le_iff₀
        (show 0 < d * ‖w‖ by
          linarith only [hlarge])).2
        (by linarith only [hlarge])

  exact ⟨hs, hA, hG⟩

/-- Sector criterion for the explicit logarithm
    of the first-mode prefactor from B2. -/
theorem firstModeLogDomain_of_sector
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hsector : -‖w‖ / 2 ≤ w.re)
    (hlarge : 144 ≤ d * ‖w‖) :
    w ∈ firstModeLogDomain d := by

  obtain ⟨hs, hA, hG⟩ :=
    firstMode_sector_factor_data hd hsector hlarge

  change w ∈ Complex.slitPlane ∧
    ratFactor d w ∈ Complex.slitPlane ∧
    gammaFactor d w ∈ Complex.slitPlane

  exact ⟨hs, slit_of_half hA, slit_of_half hG⟩

/-- Pointwise domain criterion for the cubic
    endpoint shift and radius rho = epsilon^8.
    No hypothesis a >= 0. -/
theorem firstModeLogDomain_of_cubic_clearance
    {d a C₁ ε M δ : ℝ} {w : ℂ}
    (hd : 0 < d)
    (ha : |a| ≤ C₁ * ε^3)
    (hre : a - M * ε^8 ≤ w.re)
    (hnorm : δ ≤ ‖w‖)
    (hroom : 2 * (C₁ * ε^3 + M * ε^8) ≤ δ)
    (hlarge : 144 ≤ d * δ) :
    w ∈ firstModeLogDomain d := by

  have hleft :
      -(C₁ * ε^3 + M * ε^8) ≤ w.re := by
    linarith only [neg_abs_le a, ha, hre]

  have hsector : -‖w‖ / 2 ≤ w.re := by
    linarith only [hleft, hroom, hnorm]

  have hscaled : 144 ≤ d * ‖w‖ :=
    hlarge.trans
      (mul_le_mul_of_nonneg_left hnorm hd.le)

  exact firstModeLogDomain_of_sector
    hd hsector hscaled

/-- Transfer the criterion to the actual metric
    tube around a compact cut.

    PhysicalCutGeometry is used only as a geometric
    interface; its old positive-a constructor is
    not invoked. -/
theorem firstModeLogDomain_on_cubic_tube
    {K : Set ℂ}
    {d a C₁ ε M δ₀ δ Kmax : ℝ}
    (H : PhysicalCutGeometry a δ₀ Kmax K)
    (hd : 0 < d)
    (he : 0 < ε)
    (hM : 0 < M)
    (ha : |a| ≤ C₁ * ε^3)
    (hnorm : δ ≤ δ₀ - M * ε^8)
    (hroom : 2 * (C₁ * ε^3 + M * ε^8) ≤ δ)
    (hlarge : 144 ≤ d * δ) :
    K ⊆ physicalCutTube K (M * ε^8) ∧
    physicalCutTube K (M * ε^8) ⊆
      firstModeLogDomain d := by

  refine ⟨subset_physicalCutTube
    (by positivity), ?_⟩

  intro w hw

  obtain ⟨hRe, hN, _⟩ :=
    H.tube_pointwise hw

  exact firstModeLogDomain_of_cubic_clearance
    hd ha hRe (hnorm.trans hN) hroom hlarge

end
end Nuttall.DeficitII
