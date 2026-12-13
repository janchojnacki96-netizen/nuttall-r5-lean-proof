import Nuttall.DeficitIIReferenceToCentral
import Nuttall.DeficitIIPhysicalMultiplierGuards
import Nuttall.DeficitIIUpperRingQuadratic
import Nuttall.DeficitIISameStationaryShift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Actual quadratic decay on an arbitrary
    fixed large physical transition band.

    V and K are chosen before the common tail.

    The original A59 disk, graph and stationary
    root are preserved.

    No window amplitude or mass is estimated. -/
theorem eventually_a64_large_transition_band
    (t₀ M A r V K : ℝ)
    (α : ℂ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)

    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (hV : 26 ≤ V)
    (hK : 0 < K)

    (hcap :
      V+3*(2*Real.log 2)^2 ≤ K^2) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec e lam : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        |lam-(1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) →

        ∀ {δ m X J d U s ND : ℝ}

          (S : TempoA16Saddle e lam)
          (f : ℝ → ℝ)
          (z : ℂ),

          0 < m →

          |S.a| ≤ A*e^3 →

          A44PhysicalCutData
            S f δ m X J d U →

          A52StationaryData S f z B →

          A59D33WindowData
            S f z B r s ND α →

          C28SaddleRoom
            S (c18W S.a S.b z).re c D →

          let w := c18W S.a S.b z

          let φ :=
            c18LiteralPhi
              S.a S.b S.u S.h S.R lam e f

          S.a+e^6 ≤ w.re ∧

          ∀ y ∈ Ioc S.b (S.b+e^2*V),

            (c13Action e φ
              (cartPoint w.re y)).re ≤

              (c13Action e φ
                (cartPoint w.re w.im)).re -
                  (y-w.im)^2/(16*K) := by

  intro B c D

  have hBLo : (4/3:ℝ) ≤ B := by
    unfold B
    linarith only [Real.log_two_gt_d9]

  have hBHi : B ≤ 2 := by
    unfold B
    linarith only [Real.log_two_lt_d9]

  have hB : 0 < B := by
    linarith only [hBLo]

  have hD : 0 ≤ D := by
    unfold D
    positivity

  have hV0 : 0 ≤ V := by
    linarith only [hV]

  -- A60 for the LARGE K.
  -- NL remains independent of D33's ND.

  obtain ⟨ρ,hρ,C,hC,NL,hNL,hLip,H60⟩ :=
    eventually_a60_physical_multiplier_guards
      t₀ M B A K r
      ht₀ hM hB hA hK hr

  -- Existing A49 shift, on a supplied root.

  obtain ⟨εmax,hεmax,hShift⟩ :=
    a49_uniform_actual_stationary_shift
      A B hA hB

  filter_upwards [

    H60,

    eventually_c27_window_small
      t₀ M εmax ht₀ hM hεmax

    ] with q HG HSmall

  intro hq ec e lam e₀
    hcenter hwin hnear
    δ m X J d U s ND
    S f z hm ha hCut hData hDisk hRoom
    w φ

  obtain ⟨he,he1,hSmall,hSize,hD30,
    hCenter,hSmallRe,hSmallIm,_⟩ :=
    HG hq ec e lam
      hcenter hwin hnear
      S z ha hData.size

  -- Horizontal endpoint room.
  -- SAME actual stationary root z.

  obtain ⟨hShiftLo,_⟩ :=
    hShift S z he he1
      (HSmall hq ec e hcenter hwin).2
      ha hData.size hData.equation

  have he3 : e^3 ≤ 1 := by

    simpa using
      pow_le_pow_left₀ he.le he1 3

  have hBsqLo : (1:ℝ) ≤ B^2 := by

    simpa using
      pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 1)
        (show 1 ≤ B by
          linarith only [hBLo]) 2

  have hEndpoint :
      S.a+e^6 ≤ w.re := by

    have H :
        e^3 ≤ (3/2)*B^2 := by

      linarith only [he3,hBsqLo]

    have H' :=
      mul_le_mul_of_nonneg_right
        H (pow_nonneg he.le 3)

    nlinarith only [H',hShiftLo]

  -- Only locate the stationary CENTER.
  -- No repetition of A63 window clearances.

  have hz5 : ‖z‖ ≤ 5*e := by

    have H := hData.size

    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at H

    have H' :=
      mul_le_mul_of_nonneg_right
        hBHi he.le

    linarith only [H,H',he]

  have hHeight :
      w.im-S.b = (z^2).re := by

    simp only [
      w,c18W,Complex.add_im,
      cartPoint_im,Complex.I_mul_im] <;> ring

  have hHeightCap :
      w.im-S.b ≤ 25*e^2 := by

    rw [hHeight]

    calc
      _ ≤ ‖z^2‖ :=
        Complex.re_le_norm _

      _ = ‖z‖^2 :=
        norm_pow _ _

      _ ≤ (5*e)^2 :=
        pow_le_pow_left₀
          (norm_nonneg _) hz5 2

      _ = _ := by ring

  have hStar :
      w.im ∈ Ioc S.b (S.b+e^2*V) := by

    refine ⟨hDisk.above,?_⟩

    have H :=
      mul_le_mul_of_nonneg_left
        (show 25 ≤ V by
          linarith only [hV])
        (sq_nonneg e)

    linarith only [H,hHeightCap]

  have hStarPoint :
      c18W S.a S.b z =
        cartPoint w.re w.im := by

    change w = cartPoint w.re w.im

    apply Complex.ext <;>
      simp only [cartPoint_re,cartPoint_im]

  -- Strict physical interior from A44.

  have hInterior :
      ∀ y ∈ Ioo (-S.b) S.b, S.a < f y := by

    intro y hy

    have H :=
      (hCut.level_depth y
        (Ioo_subset_Icc_self hy)).2.2

    have hAbs : |y| < S.b :=
      abs_lt.mpr ⟨hy.1,hy.2⟩

    linarith only [
      H,mul_pos hm (sub_pos.mpr hAbs)]

  -- C41a on the actual LARGE band.
  -- The disk is exactly the A59 disk.

  refine ⟨hEndpoint,?_⟩

  exact
    c41_upper_quadratic_decay
      S f w.re w.im
      D V K r A C NL ρ α z

      he he1 hD hV0 hK

      hr hr1 hα

      hcap hSmall hDisk.disk

      hEndpoint hRoom.shift

      hCut.cont hCut.ends hInterior

      hA hC.le hNL.le ha

      hSize hD30 hLip hCenter

      hSmallRe hSmallIm

      hStarPoint hStar hDisk.stationary

end
end Nuttall.DeficitII
