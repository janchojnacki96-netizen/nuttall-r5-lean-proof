import Nuttall.DeficitIAirySaddleGaussianMoments

namespace Nuttall.DeficitI.Airy.Saddle

noncomputable section

def saddleRelativeR0 (s : ℂ) : ℂ :=
  saddleR0 s / saddleGaussianIntegral s

def saddleRelativeR1 (s : ℂ) : ℂ :=
  saddleR1 s / (s * saddleGaussianIntegral s)

def saddleRatio (s : ℂ) : ℝ :=
  ‖s‖ / s.re

/-- Gaussian modulus from the square identity.
No complex square-root branch is selected. -/
theorem saddleGaussianIntegral_norm
    (s : ℂ) (ha : 0 < s.re) :
    ‖saddleGaussianIntegral s‖ =
      Real.sqrt (Real.pi / ‖s‖) := by

  have H :
      (saddleGaussianIntegral s)^2 =
        (Real.pi : ℂ) / s :=
    integral_gaussian_sq_complex ha

  have hn :
      ‖saddleGaussianIntegral s‖^2 =
        Real.pi / ‖s‖ := by

    simpa only [
      norm_pow, norm_div,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg Real.pi_pos.le
    ] using
      congrArg (fun w : ℂ => ‖w‖) H

  calc
    _ = Real.sqrt
          (‖saddleGaussianIntegral s‖^2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm

    _ = _ := by rw [hn]

private theorem saddle_norm_pos
    (s : ℂ) (ha : 0 < s.re) :
    0 < ‖s‖ := by

  have H := Complex.abs_re_le_norm s
  rw [abs_of_pos ha] at H
  exact ha.trans_le H

theorem saddleGaussianIntegral_ne_zero
    (s : ℂ) (ha : 0 < s.re) :
    saddleGaussianIntegral s ≠ 0 := by

  apply norm_pos_iff.mp
  rw [saddleGaussianIntegral_norm s ha]

  exact Real.sqrt_pos.mpr
    (div_pos Real.pi_pos (saddle_norm_pos s ha))

/-- General relative bounds, before restricting
the angle or selecting any branch. -/
theorem saddle_relative_scaled_bounds
    (s : ℂ) (ha : 0 < s.re) :

    (‖saddleRelativeR0 s‖ * ‖s‖^3 ≤
      (5 / 48 : ℝ) *
        Real.sqrt (saddleRatio s) *
          (saddleRatio s)^3) ∧

    (‖saddleRelativeR1 s‖ * ‖s‖^3 ≤
      (5 / 48 : ℝ) *
        Real.sqrt (saddleRatio s) *
          (saddleRatio s)^3 +
      (1 / 4 : ℝ) *
        Real.sqrt (saddleRatio s) *
          (saddleRatio s)^2) := by

  let r : ℝ := ‖s‖
  let a : ℝ := s.re
  let q : ℝ := r / a
  let g : ℝ := ‖saddleGaussianIntegral s‖

  have hr : 0 < r := saddle_norm_pos s ha
  have ha' : 0 < a := ha

  have hg : 0 < g :=
    norm_pos_iff.mpr
      (saddleGaussianIntegral_ne_zero s ha)

  have hq : 0 ≤ q :=
    div_nonneg hr.le ha'.le

  have hratio :
      Real.sqrt (Real.pi / a) =
        Real.sqrt q * g := by

    change
      Real.sqrt (Real.pi / a) =
        Real.sqrt q * ‖saddleGaussianIntegral s‖

    rw [saddleGaussianIntegral_norm s ha,
      ← Real.sqrt_mul hq]

    congr 1

    change Real.pi / a =
      (r / a) * (Real.pi / r)

    field_simp [ha'.ne', hr.ne'] <;> ring

  have H0 :
      ‖saddleR0 s‖ ≤
        (5 / 48 : ℝ) *
          Real.sqrt (Real.pi / a) / a^3 :=
    saddleR0_explicit_bound s ha

  have H1 :
      ‖saddleR1 s‖ ≤
        r * ((5 / 48 : ℝ) *
          Real.sqrt (Real.pi / a) / a^3) +
        (1 / 4 : ℝ) *
          Real.sqrt (Real.pi / a) / a^2 :=
    saddleR1_explicit_bound s ha

  rw [hratio] at H0 H1

  constructor

  · unfold saddleRelativeR0
    rw [norm_div]

    change
      (‖saddleR0 s‖ / g)*r^3 ≤
        (5 / 48 : ℝ)*Real.sqrt q*q^3

    calc
      _ ≤ (((5 / 48 : ℝ) *
            (Real.sqrt q*g) / a^3) / g)*r^3 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right H0 hg.le)
          (pow_nonneg hr.le 3)

      _ = _ := by
        dsimp only [q]
        field_simp [ha'.ne', hg.ne'] <;> ring

  · unfold saddleRelativeR1
    rw [norm_div, norm_mul]

    change
      (‖saddleR1 s‖ / (r*g))*r^3 ≤
        (5 / 48 : ℝ)*Real.sqrt q*q^3 +
        (1 / 4 : ℝ)*Real.sqrt q*q^2

    calc
      _ ≤
          ((r * ((5 / 48 : ℝ) *
              (Real.sqrt q*g) / a^3) +
            (1 / 4 : ℝ) *
              (Real.sqrt q*g) / a^2) /
            (r*g))*r^3 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right H1
            (mul_pos hr hg).le)
          (pow_nonneg hr.le 3)

      _ = _ := by
        dsimp only [q]
        field_simp [ha'.ne', hr.ne', hg.ne'] <;>
          ring

/-- Uniform rational constants in the requested
s-sector, avoiding fractional powers. -/
theorem saddle_relative_sector_bounds
    (s : ℂ) (ha : 0 < s.re)
    (hsector : ‖s‖ / Real.sqrt 2 ≤ s.re) :

    (‖saddleRelativeR0 s‖ ≤
      (3 / 8 : ℝ) / ‖s‖^3) ∧

    (‖saddleRelativeR1 s‖ ≤
      (39 / 40 : ℝ) / ‖s‖^3) := by

  let q : ℝ := saddleRatio s

  have hr := saddle_norm_pos s ha

  have hq0 : 0 ≤ q :=
    div_nonneg (norm_nonneg _) ha.le

  have hs2 : 0 < Real.sqrt 2 := by positivity

  have hq : q ≤ Real.sqrt 2 := by
    change ‖s‖ / s.re ≤ Real.sqrt 2
    apply (div_le_iff₀ ha).2

    simpa only [mul_comm] using
      (div_le_iff₀ hs2).mp hsector

  have hq2 : q^2 ≤ 2 := calc
    _ ≤ (Real.sqrt 2)^2 :=
      pow_le_pow_left₀ hq0 hq 2
    _ = _ := Real.sq_sqrt (by norm_num)

  have hq15 : q ≤ (3 / 2 : ℝ) := by
    apply (sq_le_sq₀ hq0 (by norm_num)).mp
    nlinarith only [hq2]

  have hq3 : q^3 ≤ 3 := calc
    _ = q^2*q := by ring
    _ ≤ 2*(3 / 2 : ℝ) :=
      mul_le_mul hq2 hq15 hq0 (by norm_num)
    _ = _ := by norm_num

  have hq144 : q ≤ (6 / 5 : ℝ)^2 := by
    apply (sq_le_sq₀ hq0 (by norm_num)).mp
    nlinarith only [hq2]

  have hroot : Real.sqrt q ≤ 6 / 5 := by
    apply (sq_le_sq₀
      (Real.sqrt_nonneg q) (by norm_num)).mp
    rw [Real.sq_sqrt hq0]
    exact hq144

  have hA :
      (5 / 48 : ℝ)*Real.sqrt q*q^3 ≤ 3 / 8 := by

    calc
      _ = (5 / 48 : ℝ)*
            (Real.sqrt q*q^3) := by ring
      _ ≤ (5 / 48 : ℝ)*((6 / 5 : ℝ)*3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hroot hq3
            (pow_nonneg hq0 3) (by norm_num))
          (by norm_num)
      _ = _ := by norm_num

  have hB :
      (1 / 4 : ℝ)*Real.sqrt q*q^2 ≤ 3 / 5 := by

    calc
      _ = (1 / 4 : ℝ)*
            (Real.sqrt q*q^2) := by ring
      _ ≤ (1 / 4 : ℝ)*((6 / 5 : ℝ)*2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hroot hq2
            (sq_nonneg q) (by norm_num))
          (by norm_num)
      _ = _ := by norm_num

  have H := saddle_relative_scaled_bounds s ha

  constructor

  · apply (le_div_iff₀ (pow_pos hr 3)).2
    exact H.1.trans hA

  · apply (le_div_iff₀ (pow_pos hr 3)).2
    refine H.2.trans ?_

    calc
      _ ≤ (3 / 8 : ℝ) + 3 / 5 :=
        add_le_add hA hB
      _ = _ := by norm_num

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.saddleGaussianIntegral_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleGaussianIntegral_ne_zero
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_relative_scaled_bounds
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_relative_sector_bounds
