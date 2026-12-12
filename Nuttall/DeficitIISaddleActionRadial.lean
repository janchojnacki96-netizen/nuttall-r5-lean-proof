import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set

noncomputable section

/-- Fifth-order action remainder on the regular
radial lift. The exact radial derivative is an
explicit physical input, not an asymptotic claim. -/
theorem tempoSaddle_action_radial_error
    (H : ℂ → ℂ)
    (P : ℝ → ℂ)
    (z A w : ℂ)
    {M : ℝ}
    (hM : 0 ≤ M)
    (hP0 : P 0 = 0)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt P
        (2 * Complex.I * z ^ 3 * (s : ℂ) ^ 2 *
          H (((s : ℂ) * z) ^ 2))
        (Icc (0 : ℝ) 1) s)
    (hlocal : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖H (((s : ℂ) * z) ^ 2) - H 0‖ ≤
        M * ‖((s : ℂ) * z) ^ 2‖)
    (hstation : w = z * H (z ^ 2)) :
    ‖(P 1 - w * (A + Complex.I * z ^ 2)) +
      w * A + Complex.I * (H 0 * z ^ 3 / 3)‖
      ≤ 3 * M * ‖z‖ ^ 5 := by

  let L : ℂ := (2 / 3 : ℂ) * Complex.I * z ^ 3 * H 0

  let G : ℝ → ℂ :=
    fun s => P s - L * (s : ℂ) ^ 3

  let G' : ℝ → ℂ :=
    fun s =>
      2 * Complex.I * z ^ 3 * (s : ℂ) ^ 2 *
        (H (((s : ℂ) * z) ^ 2) - H 0)

  have hG : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt G (G' s) (Icc (0 : ℝ) 1) s := by

    intro s hs

    have hp0 :
        HasDerivAt (fun x : ℝ => x ^ 3)
          (3 * s ^ 2) s := by
      simpa using hasDerivAt_pow 3 s

    have hp :
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ 3)
          (3 * (s : ℂ) ^ 2) s := by
      simpa only [Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
        using hp0.ofReal_comp

    have hh :=
      (hderiv s hs).sub
        ((hp.const_mul L).hasDerivWithinAt)

    change HasDerivWithinAt G
      (2 * Complex.I * z ^ 3 * (s : ℂ) ^ 2 *
        H (((s : ℂ) * z) ^ 2) -
          L * (3 * (s : ℂ) ^ 2))
      (Icc (0 : ℝ) 1) s at hh

    have hid :
        2 * Complex.I * z ^ 3 * (s : ℂ) ^ 2 *
          H (((s : ℂ) * z) ^ 2) -
            L * (3 * (s : ℂ) ^ 2) =
          G' s := by
      dsimp only [L, G']
      ring

    rwa [hid] at hh

  have hbound : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖G' s‖ ≤ 2 * M * ‖z‖ ^ 5 := by

    intro s hs

    have hsNorm : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.1]
      exact hs.2.le

    have hsSq : ‖(s : ℂ)‖ ^ 2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀
          (norm_nonneg (s : ℂ)) hsNorm 2

    have hloc := hlocal s
      (Ico_subset_Icc_self hs)

    rw [Complex.norm_pow, Complex.norm_mul, mul_pow] at hloc

    have hloc' :
        ‖H (((s : ℂ) * z) ^ 2) - H 0‖ ≤
          M * ‖z‖ ^ 2 := by

      rw [mul_pow]
      apply hloc.trans
      apply mul_le_mul_of_nonneg_left _ hM
      rw [mul_pow]

      calc
        _ ≤ 1 * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsSq (sq_nonneg _)
        _ = _ := one_mul _

    calc
      ‖G' s‖ =
          2 * ‖z‖ ^ 3 * ‖(s : ℂ)‖ ^ 2 *
            ‖H (((s : ℂ) * z) ^ 2) - H 0‖ := by
        norm_num [G', Complex.norm_mul,
          Complex.norm_pow, Complex.norm_I]
      _ ≤
          (2 * ‖z‖ ^ 3 * 1) *
            (M * ‖z‖ ^ 2) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hsSq (by positivity))
          hloc' (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have hGdist :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      hG hbound

  have hphase : ‖P 1 - L‖ ≤ 2 * M * ‖z‖ ^ 5 := by
    simpa [G, hP0] using hGdist

  have hcenter :
      ‖H (z ^ 2) - H 0‖ ≤ M * ‖z‖ ^ 2 := by
    have hh := hlocal 1
      (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    simpa only [Complex.ofReal_one,
      one_mul, Complex.norm_pow] using hh

  have hterm :
      ‖Complex.I * z ^ 3 * (H (z ^ 2) - H 0)‖ ≤
        M * ‖z‖ ^ 5 := by

    simp only [Complex.norm_mul, Complex.norm_I,
      one_mul, Complex.norm_pow]

    calc
      _ ≤ ‖z‖ ^ 3 * (M * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcenter (by positivity)
      _ = _ := by ring

  have hid :
      (P 1 - w * (A + Complex.I * z ^ 2)) +
        w * A + Complex.I * (H 0 * z ^ 3 / 3) =
        (P 1 - L) -
          Complex.I * z ^ 3 * (H (z ^ 2) - H 0) := by
    rw [hstation]
    dsimp only [L]
    ring

  rw [hid]

  calc
    _ ≤ ‖P 1 - L‖ +
          ‖Complex.I * z ^ 3 * (H (z ^ 2) - H 0)‖ :=
      norm_sub_le _ _
    _ ≤ 2 * M * ‖z‖ ^ 5 + M * ‖z‖ ^ 5 :=
      add_le_add hphase hterm
    _ = _ := by ring

end

end Nuttall.DeficitII
