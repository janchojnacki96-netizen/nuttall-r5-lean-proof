import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIIGaussianWindowScalarGuards
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Extend C29's amplitude cap to the
    ENTIRE physical transition band.

    No phase, integrability or Gaussian
    estimate is used. -/
theorem a62_transition_amplitude_cap
    {e lam c D V : ℝ}

    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (xstar : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hD : 0 ≤ D)

    (ha : S.a ≤ 1)
    (hVsmall : e^2*V ≤ 1)

    (hRoom :
      C28SaddleRoom S xstar c D)

    (hLarge :
      32 ≤ 4*(q:ℝ)*c*e^4) :

    ∀ y ∈ Ioc S.b (S.b+e^2*V),

      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint xstar y) 0‖ ≤

        ‖c12Normalizer‖ *
          (36*(D+5)^(7/4:ℝ)) := by

  have hb3 : S.b ≤ 3 :=
    (a18_b_le_R S).trans S.R_box.2

  have he3 : e^3 ≤ 1 := by

    simpa using
      pow_le_pow_left₀ he.le he1 3

  have hx : 0 < xstar :=
    (mul_pos hc (pow_pos he 3)).trans_le
      hRoom.lower

  have hMove : xstar-S.a ≤ D :=

    hRoom.shift.trans
      (by simpa using
        mul_le_mul_of_nonneg_left
          he3 hD)

  intro y hy

  have hyPos : 0 < y :=
    S.b_pos.trans hy.1

  have hy4 : y ≤ 4 := by
    linarith only [hy.2,hb3,hVsmall]

  have H :=
    c23_cart_distance 0 xstar y 0

  have hzero : cartPoint 0 0 = 0 := by
    simp [cartPoint]

  simp only [
    hzero,sub_zero,
    abs_of_pos hx,abs_of_pos hyPos] at H

  have hNorm :
      ‖cartPoint xstar y‖ ≤ D+5 := by

    linarith only [H,hMove,ha,hy4]

  have hAmp :=
    c29_amplitude_cap
      hq he hc hRoom.lower
      (show xstar ≤
        (cartPoint xstar y).re by
          rw [cartPoint_re])
      hNorm hLarge

  exact mul_le_mul_of_nonneg_left
    hAmp (norm_nonneg _)

/-- Uniform producer of the full
    transition amplitude input.

    Same physical tuning window and
    same supplied A59 stationary room.

    V may be chosen as 26. -/
theorem eventually_a62_transition_amplitude
    (t₀ M A c D V : ℝ)

    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hV : 0 ≤ V) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |er-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        e^2*V ≤ 1 ∧

        ∀ {lam : ℝ}
          (S : TempoA16Saddle e lam)
          (xstar : ℝ),

          |S.a| ≤ A*e^3 →

          C28SaddleRoom S xstar c D →

          ∀ y ∈ Ioc S.b (S.b+e^2*V),

            ‖c12Normalizer‖ *
              ‖c13Amplitude q e
                (cartPoint xstar y) 0‖ ≤

              ‖c12Normalizer‖ *
                (36*(D+5)^(7/4:ℝ)) := by

  let η :=
    min (1:ℝ)
      (min (1/(A+1)) (1/(V+1)))

  have hη : 0 < η :=
    lt_min zero_lt_one
      (lt_min (by positivity)
        (by positivity))

  filter_upwards [

    eventually_a58_gaussian_window_guards
      t₀ M c ht₀ hM hc,

    eventually_c27_window_small
      t₀ M η ht₀ hM hη

    ] with q H58 HSmall

  intro hq er e e₀ hcenter hwin

  obtain ⟨he,heSmall,_,hLarge,_⟩ :=
    H58 hq er e hcenter hwin

  have he1 : e ≤ 1 :=
    heSmall.trans (by norm_num)

  have hSmall :=
    (HSmall hq er e hcenter hwin).2

  have he2 : e^2 ≤ e := by

    nlinarith only [
      mul_nonneg he.le
        (sub_nonneg.mpr he1)]

  have he3 : e^3 ≤ e := by

    have H :=
      mul_le_mul_of_nonneg_right
        he2 he.le

    nlinarith only [H,he2]

  have hVe : V*e ≤ 1 := by

    have H :=
      (lt_div_iff₀
        (show 0 < V+1 by positivity)).mp
        (hSmall.trans_le
          ((min_le_right _ _).trans
            (min_le_right _ _)))

    nlinarith only [H,he.le]

  have hVsmall : e^2*V ≤ 1 := by

    have H :=
      mul_le_mul_of_nonneg_right
        he2 hV

    nlinarith only [H,hVe]

  have hAe : A*e ≤ 1 := by

    have H :=
      (lt_div_iff₀
        (show 0 < A+1 by positivity)).mp
        (hSmall.trans_le
          ((min_le_right _ _).trans
            (min_le_left _ _)))

    nlinarith only [H,he.le]

  refine ⟨hVsmall,?_⟩

  intro lam S xstar ha hRoom

  have ha1 : S.a ≤ 1 := by

    calc
      _ ≤ |S.a| := le_abs_self _

      _ ≤ A*e^3 := ha

      _ ≤ A*e :=
        mul_le_mul_of_nonneg_left
          he3 hA

      _ ≤ _ := hAe

  exact a62_transition_amplitude_cap
    S q xstar
    hq he he1 hc hD ha1
    hVsmall hRoom
    (by linarith only [hLarge])

end
end Nuttall.DeficitII
