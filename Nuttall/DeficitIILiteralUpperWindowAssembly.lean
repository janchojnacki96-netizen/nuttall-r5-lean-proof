import Nuttall.DeficitIILiteralUpperWindowMeasurable
import Nuttall.DeficitIIPhysicalMultiplierGuards
import Nuttall.DeficitIIGaussianWindowScalarGuards
import Nuttall.DeficitIIGaussianAbsoluteUpper
import Nuttall.DeficitIISameStationaryShift
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Literal upper-window receipts for the
    supplied actual A44/A59 stationary point.

    A60 supplies the multiplier smallness.
    A57 supplies the actual measurability.
    C41 supplies the quadratic decay.
    C45 integrates the SAME literal density.

    No new saddle or root is selected. -/
theorem eventually_a61_literal_upper_window_with_band
    (t₀ M A r : ℝ)
    (α : ℂ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2

    let Cplus :=
      ‖c12Normalizer‖*
        (36*(D+5)^(7/4:ℝ))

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

          let W := c14Window q w.im

          let ν := a51CentralDensity S q f w

          let φ :=
            c18LiteralPhi
              S.a S.b S.u S.h S.R lam e f

          let Nstar :=
            a54CentralNormalizer S q f w

          W ⊆ Ioc S.b (S.b+26*e^2) ∧

          AEStronglyMeasurable ν
            (volume.restrict W) ∧

          (∀ y ∈ W,

            (c13Action e φ
              (cartPoint w.re y)).re ≤

              (c13Action e φ
                (cartPoint w.re w.im)).re -
                  (y-w.im)^2/(16*7)) ∧

          IntegrableOn ν W volume ∧

          (‖c12Normalizer‖/2)*
            Real.exp (-10*(D+8))*
            (Nstar/(q:ℝ)) ≤

              c8AbsMass volume ν W ∧

          c8AbsMass volume ν W ≤

            Cplus*Nstar*
              Real.sqrt
                (Real.pi/((q:ℝ)/(16*7))) ∧

          -- Full C41a conclusion.
          (∀ y ∈ Ioc S.b (S.b+e^2*26),

            (c13Action e φ
              (cartPoint w.re y)).re ≤

              (c13Action e φ
                (cartPoint w.re w.im)).re -
                  (y-w.im)^2/(16*7)) ∧

          -- Exact strict window clearances.
          S.b+c13Width (q:ℝ) < w.im ∧

          w.im+c13Width (q:ℝ) <
            S.b+e^2*26 := by


  intro B c D Cplus

  have hBLo : (4/3:ℝ) ≤ B := by
    unfold B
    linarith only [Real.log_two_gt_d9]

  have hBHi : B ≤ 2 := by
    unfold B
    linarith only [Real.log_two_lt_d9]

  have hB : 0 < B := by
    linarith only [hBLo]

  have hc : 0 < c := by
    unfold c
    positivity

  have hD : 0 ≤ D := by
    unfold D
    positivity

  -- A60: a common joint Lipschitz packet.
  -- NL is NOT the derivative constant ND.

  obtain ⟨ρ,hρ,C,hC,NL,hNL,hLip,H60⟩ :=
    eventually_a60_physical_multiplier_guards
      t₀ M B A 7 r
      ht₀ hM hB hA
      (by norm_num) hr

  -- Existing actual horizontal shift A49.

  obtain ⟨εmax,hεmax,hShift⟩ :=
    a49_uniform_actual_stationary_shift
      A B hA hB

  let η :=
    min εmax (1/(384*(A+1)))

  have hη : 0 < η :=
    lt_min hεmax (by positivity)

  filter_upwards [

    H60,

    eventually_a58_gaussian_window_guards
      t₀ M c ht₀ hM hc,

    eventually_c27_window_small
      t₀ M η ht₀ hM hη

    ] with q HG H58 HSmall

  intro hq ec e lam e₀ hcenter hwin hnear
    δ m X J d U s ND
    S f z hm ha hCut hData hDisk hRoom
    w W ν φ Nstar

  obtain ⟨he,he1,hSmall,hSize,hD30,
    hCenter,hSmallRe,hSmallIm,hV⟩ :=
    HG hq ec e lam
      hcenter hwin hnear S z ha hData.size

  obtain ⟨_,heSmall,hse,hLarge,hTail⟩ :=
    H58 hq ec e hcenter hwin

  have hηsmall :=
    (HSmall hq ec e hcenter hwin).2

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  -- Recover the C45 signed geometry budget.

  have hAe : 384*A*e ≤ 1 := by

    have H :=
      (lt_div_iff₀
        (show 0 < 384*(A+1)
          by positivity)).mp
        (hηsmall.trans_le
          (min_le_right _ _))

    nlinarith only [H,he.le]

  have he2 : e^2 ≤ e := by
    nlinarith only [
      mul_nonneg he.le
        (sub_nonneg.mpr he1)]

  have hBudget : 384*|S.a| ≤ e := by

    calc
      _ ≤ 384*(A*e^3) :=
        mul_le_mul_of_nonneg_left
          ha (by norm_num)

      _ = (384*A*e)*e^2 := by ring

      _ ≤ 1*e^2 :=
        mul_le_mul_of_nonneg_right
          hAe (sq_nonneg e)

      _ ≤ e := by simpa using he2

  -- A49, on the very same root z.

  obtain ⟨hShiftLo,_⟩ :=
    hShift S z he he1
      (hηsmall.trans_le (min_le_left _ _))
      ha hData.size hData.equation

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

  have hStrip :
      1 < 4*(q:ℝ)*e*w.re := by

    have H :=
      mul_le_mul_of_nonneg_left
        hRoom.lower
        (show 0 ≤ 4*(q:ℝ)*e
          by positivity)

    nlinarith only [H,hLarge]

  -- A57: exact literal measurability.

  obtain ⟨hRoomWin,_,hMeas⟩ :=
    a57_literal_upper_window_measurable
      S f z q hCut hData
      hq he hm heSmall
      hBLo hBHi hV hse
      hEndpoint hStrip

  have hWidth :
      c13Width (q:ℝ) ≤ e^2 := by

    unfold c13Width

    exact pow_le_pow_left₀
      (c13_scale_pos hqR).le hse 2

  have hWidth₀ :
      0 ≤ c13Width (q:ℝ) :=
    sq_nonneg _

  have hGap :
      S.b+c13Width (q:ℝ) < w.im := by

    have hy : w.im-c13Width (q:ℝ) ∈ W :=
      ⟨le_rfl,by linarith only [hWidth₀]⟩

    have H := (hRoomWin hy).1

    linarith only [H]

  -- Locate the entire window inside
  -- the physical quadratic band V = 26.

  have hz5 : ‖z‖ < 5*e := by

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
      w.im-S.b < 25*e^2 := by

    rw [hHeight]

    calc
      _ ≤ ‖z^2‖ :=
        Complex.re_le_norm _

      _ = ‖z‖^2 := norm_pow _ _

      _ < (5*e)^2 :=
        (sq_lt_sq₀
          (norm_nonneg z)
          (show 0 ≤ 5*e by positivity)).mpr
            hz5

      _ = _ := by ring

  have hUpperStrict :
      w.im+c13Width (q:ℝ) <
        S.b+e^2*26 := by

    linarith only [hHeightCap,hWidth]

  have hBand :
      W ⊆ Ioc S.b (S.b+26*e^2) := by

    intro y hy

    exact ⟨(hRoomWin hy).1,by
      change y ≤ S.b+26*e^2

      have H :
          y ≤ w.im+c13Width (q:ℝ) :=
        hy.2

      linarith only [
        H,hWidth,hHeightCap]⟩

  have hStar :
      w.im ∈ Ioc S.b (S.b+26*e^2) :=
    hBand
      ⟨by linarith only [hWidth₀],
       by linarith only [hWidth₀]⟩

  have hBsqHi : B^2 ≤ 4 := by

    simpa only [
      show (2:ℝ)^2=4 by norm_num] using
        pow_le_pow_left₀ hB.le hBHi 2

  have hCap : 26+D ≤ (7:ℝ)^2 := by

    unfold D

    linarith only [hBsqHi]

  have hStarPoint :
      c18W S.a S.b z =
        cartPoint w.re w.im := by

    change w = cartPoint w.re w.im

    apply Complex.ext <;>
      simp only [cartPoint_re,cartPoint_im]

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

  -- C41a, preserving the original disk,
  -- literal stationary point and cut.

  have hQuadBand :=
    c41_upper_quadratic_decay
      S f w.re w.im
      D 26 7 r A C NL ρ α z
      he he1 hD
      (by norm_num) (by norm_num)
      hr hr1 hα
      hCap hSmall hDisk.disk
      hEndpoint hRoom.shift
      hCut.cont hCut.ends hInterior
      hA hC.le hNL.le ha
      hSize hD30 hLip hCenter
      hSmallRe hSmallIm
      hStarPoint (by simpa only [mul_comm (26:ℝ) (e^2)] using hStar) hDisk.stationary

  have hQuad :
      ∀ y ∈ W,

        (c13Action e φ
          (cartPoint w.re y)).re ≤

          (c13Action e φ
            (cartPoint w.re w.im)).re -
              (y-w.im)^2/(16*7) :=
    fun y hy => hQuadBand y (by simpa only [mul_comm (26:ℝ) (e^2)] using hBand hy)

  -- C29: the literal amplitude upper cap.

  obtain ⟨haBox,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hBudget

  have hx : 0 < w.re :=
    (mul_pos hc (pow_pos he 3)).trans_le
      hRoom.lower

  have hMove : w.re-S.a ≤ D := by

    exact hRoom.shift.trans
      (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left he3 hD))

  have hAmp :
      ∀ y ∈ W,

        ‖c12Normalizer‖*
          ‖c13Amplitude q e
            (cartPoint w.re y) 0‖ ≤ Cplus := by

    intro y hy

    have hyB := hRoomWin hy

    have H :=
      c23_cart_distance 0 w.re y 0

    have hzero : cartPoint 0 0 = 0 := by
      simp [cartPoint]

    simp only [
      hzero,sub_zero,
      abs_of_nonneg hx.le,
      abs_of_pos (S.b_pos.trans hyB.1)]
      at H

    have hNorm :
        ‖cartPoint w.re y‖ ≤ D+5 := by

      linarith only [
        H,hMove,(abs_le.mp haBox).2,
        hb3,hyB.2]

    have hA' :=
      c29_amplitude_cap
        hq he hc hRoom.lower
        (show w.re ≤
          (cartPoint w.re y).re by
            simp only [cartPoint_re,le_refl])
        hNorm
        (by linarith only [hLarge])

    exact
      mul_le_mul_of_nonneg_left
        hA' (norm_nonneg _)

  have hlo : f (-S.b)+e^6 ≤ w.re := by
    rw [hCut.ends.1]
    exact hEndpoint

  have hhi : f S.b+e^6 ≤ w.re := by
    rw [hCut.ends.2]
    exact hEndpoint

  have hCplus : 0 ≤ Cplus := by
    unfold Cplus
    positivity

  -- C45b: integrability and Gaussian
  -- upper mass on the ORIGINAL window.

  obtain ⟨hI,hUpper⟩ :=
    c45_upper_absolute_upper
      q e S.b w.re w.im 7 Cplus f

      (c18LiteralG
        S.a S.b S.u S.h S.R lam e f)

      (calibratedMellinLevel
        S.a S.u S.h S.R lam e)

      hq S.b_pos.le (by norm_num) hCplus
      hlo hhi hGap
      hMeas hQuad hAmp

  -- Exact C22 derivative for C45a.
  -- No second phase is introduced.

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hs : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  have hRate :
      ∀ y ∈ W,

        HasDerivAt φ

          (curvedRoot S.a S.b f
            (cartPoint w.re y) *
            phaseM S.u S.h S.R e
              (cartPoint w.re y))

          (cartPoint w.re y) := by

    intro y hy

    have hWing :
        cartPoint w.re y ∈ c22Wing S.b 1 := by

      simpa only [
        c22Wing,if_pos rfl, if_true,
        mem_setOf_eq,cartPoint_im]
        using (hRoomWin hy).1

    exact c22_literal_wing_rate
      hu S.h_pos S.b_pos hR
      S.a_eq S.b_eq hs
      (a18_lambda_eq S he.le)
      hsolve (Or.inl rfl)
      hCut.cont hCut.ends.1
      hCut.ends.2 hInterior
      _ hWing

  -- C45a: literal lower absolute mass,
  -- with exactly the same Nstar.

  have hLower :=
    c45_upper_absolute_lower
      S q f w.re w.im c D
      hq he he1 hc hD hBudget
      hRoom.lower hEndpoint hRoom.shift
      hCut.ends hRoomWin
      hLarge hTail
      hRate hI

  exact ⟨hBand,hMeas,hQuad,
    hI,hLower,hUpper,
    hQuadBand,hGap,hUpperStrict⟩


theorem eventually_a61_literal_upper_window
    (t₀ M A r : ℝ)
    (α : ℂ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2

    let Cplus :=
      ‖c12Normalizer‖*
        (36*(D+5)^(7/4:ℝ))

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

          let W := c14Window q w.im

          let ν := a51CentralDensity S q f w

          let φ :=
            c18LiteralPhi
              S.a S.b S.u S.h S.R lam e f

          let Nstar :=
            a54CentralNormalizer S q f w

          W ⊆ Ioc S.b (S.b+26*e^2) ∧

          AEStronglyMeasurable ν
            (volume.restrict W) ∧

          (∀ y ∈ W,

            (c13Action e φ
              (cartPoint w.re y)).re ≤

              (c13Action e φ
                (cartPoint w.re w.im)).re -
                  (y-w.im)^2/(16*7)) ∧

          IntegrableOn ν W volume ∧

          (‖c12Normalizer‖/2)*
            Real.exp (-10*(D+8))*
            (Nstar/(q:ℝ)) ≤

              c8AbsMass volume ν W ∧

          c8AbsMass volume ν W ≤

            Cplus*Nstar*
              Real.sqrt
                (Real.pi/((q:ℝ)/(16*7))) := by

  intro B c D Cplus

  have H :=
    eventually_a61_literal_upper_window_with_band
      t₀ M A r α
      ht₀ hM hA hr hr1 hα

  filter_upwards [H] with q HQ

  intro hq ec e lam e₀
    hcenter hwin hnear
    δ m X J d U s ND
    S f z hm ha hCut hData hDisk hRoom

  obtain ⟨hBand,hMeas,hQuad,
    hI,hLower,hUpper,_,_,_⟩ :=
    HQ hq ec e lam
      hcenter hwin hnear
      S f z hm ha
      hCut hData hDisk hRoom

  exact ⟨hBand,hMeas,hQuad,
    hI,hLower,hUpper⟩

/-- The actual upper window remains strictly
    inside every larger transition band.

    Only geometric clearance is transported.
    Quadratic decay is NOT extended here. -/
theorem a63_transition_clearance_mono
    {q : ℕ}
    {e b ystar V : ℝ}

    (hV : 26 ≤ V)

    (hlo :
      b+c13Width (q:ℝ) < ystar)

    (hhi :
      ystar+c13Width (q:ℝ) <
        b+e^2*26) :

    b+c13Width (q:ℝ) < ystar ∧

    ystar+c13Width (q:ℝ) <
      b+e^2*V := by

  refine ⟨hlo,hhi.trans_le ?_⟩

  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      hV (sq_nonneg e)) b

end
end Nuttall.DeficitII
