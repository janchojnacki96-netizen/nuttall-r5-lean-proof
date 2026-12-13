import Nuttall.DeficitIIMiddleNormalizedBudget
import Nuttall.DeficitIICentralEventualGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Uniform C45a thresholds on the actual
    physical tuning windows.

    Reuse C31 and C15, without another
    Lambert asymptotic argument.

    No saddle or contour is selected. -/
theorem eventually_a58_gaussian_window_guards
    (t₀ M c : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hc : 0 < c) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        0 < e ∧

        e ≤ 1/4 ∧

        c13Scale (q:ℝ) ≤ e ∧

        258 ≤ 4*(q:ℝ)*c*e^4 ∧

        5*Real.exp
          (-2*c*Real.log (3/2)*
            (q:ℝ)*e^4) ≤ 1/2 := by

  let a : ℝ := 2*c*Real.log (3/2)

  have ha : 0 < a := by
    unfold a
    exact mul_pos
      (mul_pos (by norm_num) hc)
      (Real.log_pos (by norm_num))

  let K : ℝ :=
    max (258/(4*c)) (10/a)

  have hK : 0 < K := by
    unfold K
    exact
      (show 0 < 258/(4*c)
        by positivity).trans_le
          (le_max_left _ _)

  let r : ℝ :=
    min (1/4:ℝ) (1/K)

  have hr : 0 < r :=
    lt_min (by norm_num)
      (one_div_pos.mpr hK)

  filter_upwards [

    eventually_c31_window_scale
      t₀ M ht₀ hM,

    eventually_c27_window_small
      t₀ M r ht₀ hM hr

    ] with q HScale HSmall

  intro hq ec e e₀ hcenter hwin

  have hse :=
    HScale hq ec e hcenter hwin

  obtain ⟨he,her⟩ :=
    HSmall hq ec e hcenter hwin

  have heSmall : e ≤ 1/4 :=
    her.le.trans (min_le_left _ _)

  let s := c13Scale (q:ℝ)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hsSmall : s < 1/K :=
    hse.trans_lt
      (her.trans_le (min_le_right _ _))

  have hKs : K ≤ 1/s := by

    have H :=
      (lt_div_iff₀ hK).mp hsSmall

    apply (le_div_iff₀ hs).mpr

    nlinarith only [H]

  -- C15 exact identity, transported
  -- to the actual physical epsilon.

  have hQuartic :
      1/s ≤ (q:ℝ)*e^4 := by

    calc
      _ = (q:ℝ)*s^4 :=
        (c15_scale_four hq).symm

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.le hse 4)
          hqR.le

  have hKq : K ≤ (q:ℝ)*e^4 :=
    hKs.trans hQuartic

  -- C45a: literal first-mode
  -- prefactor threshold.

  have hLarge :
      258 ≤ 4*(q:ℝ)*c*e^4 := by

    have H :
        258/(4*c) ≤ (q:ℝ)*e^4 :=
      (show 258/(4*c) ≤ K
        from le_max_left _ _).trans hKq

    have H' :=
      (div_le_iff₀
        (show 0 < 4*c by positivity)).mp H

    nlinarith only [H']

  -- C45a: complete relative
  -- Dirichlet-tail threshold.

  let v : ℝ := a*((q:ℝ)*e^4)

  have hv : 10 ≤ v := by

    have H :
        10/a ≤ (q:ℝ)*e^4 :=
      (show 10/a ≤ K
        from le_max_right _ _).trans hKq

    have H' :=
      (div_le_iff₀ ha).mp H

    unfold v

    nlinarith only [H']

  have hExp : 10 ≤ Real.exp v := by

    have H := Real.add_one_le_exp v

    linarith only [hv,H]

  have hTail :
      5*Real.exp (-v) ≤ 1/2 := by

    calc
      _ = 5/Real.exp v := by
        rw [Real.exp_neg,div_eq_mul_inv]

      _ ≤ _ :=
        (div_le_iff₀
          (Real.exp_pos v)).mpr
            (by linarith only [hExp])

  refine ⟨he,heSmall,hse,hLarge,?_⟩

  rw [show
    -2*c*Real.log (3/2)*(q:ℝ)*e^4 =
      -v by
        dsimp [v,a]
        ring]

  exact hTail

end
end Nuttall.DeficitII
