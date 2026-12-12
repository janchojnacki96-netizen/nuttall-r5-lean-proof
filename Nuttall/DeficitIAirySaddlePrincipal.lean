import Nuttall.DeficitIAirySaddleRelativeBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

noncomputable section

/-- Principal square root, using Mathlib's cpow. -/
def principalSaddle (z : ℂ) : ℂ :=
  z ^ (1 / 2 : ℂ)

theorem principalSaddle_sq (z : ℂ) :
    (principalSaddle z)^2 = z := by

  unfold principalSaddle

  calc
    _ = z ^ ((2 : ℂ) * (1 / 2 : ℂ)) :=
      (Complex.cpow_nat_mul z 2
        (1 / 2 : ℂ)).symm

    _ = z := by
      rw [show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring,
        Complex.cpow_one]

theorem principalSaddle_cube (z : ℂ) :
    (principalSaddle z)^3 =
      z ^ (3 / 2 : ℂ) := by

  unfold principalSaddle

  calc
    _ = z ^ ((3 : ℂ) * (1 / 2 : ℂ)) :=
      (Complex.cpow_nat_mul z 3
        (1 / 2 : ℂ)).symm
    _ = _ := by congr 1 <;> ring

theorem principalQuarter_sq (z : ℂ) :
    (z ^ (1 / 4 : ℂ))^2 =
      principalSaddle z := by

  unfold principalSaddle

  calc
    _ = z ^ ((2 : ℂ) * (1 / 4 : ℂ)) :=
      (Complex.cpow_nat_mul z 2
        (1 / 4 : ℂ)).symm
    _ = _ := by congr 1 <;> ring

/-- Nested principal square roots require an
explicit argument-range check. -/
theorem principalSaddle_half (z : ℂ) :
    (principalSaddle z) ^ (1 / 2 : ℂ) =
      z ^ (1 / 4 : ℂ) := by

  have him :
      (Complex.log z * (1 / 2 : ℂ)).im =
        z.arg / 2 := by

    rw [show (1 / 2 : ℂ) =
        ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.mul_im]

    simp only [Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_im,
      mul_zero, zero_add]

    ring

  have hlo :
      -Real.pi <
        (Complex.log z * (1 / 2 : ℂ)).im := by

    rw [him]
    linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

  have hhi :
      (Complex.log z * (1 / 2 : ℂ)).im ≤
        Real.pi := by

    rw [him]
    linarith [Complex.arg_le_pi z, Real.pi_pos]

  unfold principalSaddle

  calc
    _ = z ^ ((1 / 2 : ℂ)*(1 / 2 : ℂ)) :=
      (Complex.cpow_mul
        (x := z) (y := (1 / 2 : ℂ))
        (1 / 2 : ℂ) hlo hhi).symm

    _ = _ := by congr 1 <;> ring

theorem principalSaddle_re (z : ℂ) :
    (principalSaddle z).re =
      Real.sqrt ((‖z‖ + z.re) / 2) := by

  simpa only [principalSaddle, one_div] using
    Complex.cpow_inv_two_re z

theorem principalSaddle_norm_sq (z : ℂ) :
    ‖principalSaddle z‖^2 = ‖z‖ := by

  simpa only [norm_pow] using
    congrArg (fun w : ℂ => ‖w‖)
      (principalSaddle_sq z)

theorem principalSaddle_norm_cube (z : ℂ) :
    ‖principalSaddle z‖^3 =
      ‖z‖ ^ (3 / 2 : ℝ) := by

  calc
    _ = ‖principalSaddle z‖ ^ (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm

    _ = ‖principalSaddle z‖ ^
          ((2 : ℝ)*(3 / 2 : ℝ)) := by
      congr 1 <;> norm_num

    _ = (‖principalSaddle z‖^2) ^
          (3 / 2 : ℝ) :=
      Real.rpow_natCast_mul
        (norm_nonneg _) 2 (3 / 2)

    _ = _ := by rw [principalSaddle_norm_sq]

theorem principalSaddle_re_pos
    (z : ℂ) (hcut : 0 < ‖z‖ + z.re) :
    0 < (principalSaddle z).re := by

  rw [principalSaddle_re]
  exact Real.sqrt_pos.mpr (by linarith)

/-- Sector |arg z| ≤ π/2, expressed first
through its equivalent real-part condition. -/
theorem principalSaddle_right_sector
    (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) :
    ‖principalSaddle z‖ / Real.sqrt 2 ≤
      (principalSaddle z).re := by

  have hn := norm_pos_iff.mpr hz

  have ha :
      0 < (principalSaddle z).re :=
    principalSaddle_re_pos z (by linarith)

  apply (sq_le_sq₀
    (by positivity) ha.le).mp

  rw [div_pow, principalSaddle_norm_sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    principalSaddle_re,
    Real.sq_sqrt
      (show 0 ≤ (‖z‖ + z.re)/2 by linarith)]

  linarith

/-- Exact Gaussian factor with the correct branch.
The square identity alone is not used to select
the sign of the square root. -/
theorem saddleGaussianIntegral_factor
    (s : ℂ) (ha : 0 < s.re) :
    saddleGaussianIntegral s =
      (Real.sqrt Real.pi : ℂ) /
        (s ^ (1 / 2 : ℂ)) := by

  have hs : s ≠ 0 := by
    intro h
    simp [h] at ha

  have hp : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have harg : s.arg ≠ Real.pi := by
    intro h
    have H := (Complex.arg_eq_pi_iff.mp h).1
    linarith

  have hlog :
      Complex.log ((Real.pi : ℂ) / s) =
        Complex.log (Real.pi : ℂ) -
          Complex.log s := by

    rw [div_eq_mul_inv,
      Complex.log_ofReal_mul Real.pi_pos
        (inv_ne_zero hs),
      Complex.log_inv s harg,
      Complex.ofReal_log Real.pi_pos.le]

    ring

  have hpiroot :
      (Real.sqrt Real.pi : ℂ) =
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by

    rw [Real.sqrt_eq_rpow,
      Complex.ofReal_cpow Real.pi_pos.le] <;>
      norm_num

  calc
    saddleGaussianIntegral s =
        ((Real.pi : ℂ) / s) ^
          (1 / 2 : ℂ) :=
      integral_gaussian_complex ha

    _ = (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          (s ^ (1 / 2 : ℂ))⁻¹ := by

      rw [Complex.cpow_def_of_ne_zero
            (div_ne_zero hp hs),
          hlog,
          Complex.cpow_def_of_ne_zero hp,
          Complex.cpow_def_of_ne_zero hs,
          ← Complex.exp_neg,
          ← Complex.exp_add]

      congr 1 <;> ring

    _ = _ := by
      rw [← hpiroot]
      exact (div_eq_mul_inv _ _).symm

/-- Leading factors in the principal z-branch. -/
def principalAiLeading (z : ℂ) : ℂ :=
  (1 / (2 * (Real.sqrt Real.pi : ℂ) *
    z ^ (1 / 4 : ℂ))) *
      Complex.exp
        (-(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))

def principalAiDerivLeading (z : ℂ) : ℂ :=
  -(z ^ (1 / 4 : ℂ) /
    (2 * (Real.sqrt Real.pi : ℂ))) *
      Complex.exp
        (-(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))

def principalRelativeR0 (z : ℂ) : ℂ :=
  saddleRelativeR0 (principalSaddle z)

def principalRelativeR1 (z : ℂ) : ℂ :=
  saddleRelativeR1 (principalSaddle z)

/-- Both exact physical formulas, on the domain
where the principal saddle lies in Re s > 0. -/
theorem AiVertical_principal_formulas
    (z : ℂ) (hz : z ≠ 0)
    (hcut : 0 < ‖z‖ + z.re) :

    (AiVertical z =
      principalAiLeading z *
        (1 + principalRelativeR0 z)) ∧

    (deriv AiVertical z =
      principalAiDerivLeading z *
        (1 + principalRelativeR1 z)) := by

  let s : ℂ := principalSaddle z
  let w : ℂ := z ^ (1 / 4 : ℂ)
  let p : ℂ := (Real.sqrt Real.pi : ℂ)

  let E : ℂ :=
    Complex.exp
      (-(2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))

  have ha : 0 < s.re :=
    principalSaddle_re_pos z hcut

  have hs2 : s^2 = z :=
    principalSaddle_sq z

  have hs : s ≠ 0 := by
    intro h
    simp [h] at ha

  have hw : w ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hz)

  have hw2 : w^2 = s :=
    principalQuarter_sq z

  have hp : p ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne'

  have hp2 : p^2 = (Real.pi : ℂ) := by
    change (Real.sqrt Real.pi : ℂ)^2 =
      (Real.pi : ℂ)

    rw [← Complex.ofReal_pow,
      Real.sq_sqrt Real.pi_pos.le]

  have hGne : saddleGaussianIntegral s ≠ 0 :=
    saddleGaussianIntegral_ne_zero s ha

  have hG : saddleGaussianIntegral s = p / w := by
    rw [saddleGaussianIntegral_factor s ha]
    change p / ((principalSaddle z) ^
      (1 / 2 : ℂ)) = p / w
    rw [principalSaddle_half z]

  have hE : saddlePrefactor s = E := by
    change Complex.exp
      (-(2 / 3 : ℂ)*(principalSaddle z)^3) = E
    rw [principalSaddle_cube z]

  have h0 :
      saddleGaussianIntegral s + saddleR0 s =
        saddleGaussianIntegral s *
          (1 + saddleRelativeR0 s) := by

    unfold saddleRelativeR0
    field_simp [hGne] <;> ring

  have h1 :
      s * saddleGaussianIntegral s + saddleR1 s =
        (s * saddleGaussianIntegral s) *
          (1 + saddleRelativeR1 s) := by

    unfold saddleRelativeR1
    field_simp [hs, hGne] <;> ring

  have hc0 :
      (1 / (2 * (Real.pi : ℂ))) * (p / w) =
        1 / (2*p*w) := by

    rw [← hp2]
    field_simp [hp, hw] <;> ring

  have hc1 :
      -(1 / (2 * (Real.pi : ℂ))) *
          (s * (p / w)) =
        -(w / (2*p)) := by

    rw [← hp2, ← hw2]
    field_simp [hp, hw] <;> ring

  change
    (AiVertical z =
      (1 / (2*p*w))*E *
        (1 + saddleRelativeR0 s)) ∧
    (deriv AiVertical z =
      -(w / (2*p))*E *
        (1 + saddleRelativeR1 s))

  constructor

  · rw [AiVertical_saddle_remainder z s hs2 ha,
      h0, hG, hE]

    calc
      _ = ((1 / (2 * (Real.pi : ℂ))) *
          (p / w)) * E *
            (1 + saddleRelativeR0 s) := by ring

      _ = _ := by rw [hc0]

  · rw [AiVertical_deriv_saddle_remainder
      z s hs2 ha, h1, hG, hE]

    calc
      _ = (-(1 / (2 * (Real.pi : ℂ))) *
          (s * (p / w))) * E *
            (1 + saddleRelativeR1 s) := by ring

      _ = _ := by rw [hc1]

/-- Transfer the already proved relative bounds
to the principal z-branch. -/
theorem principal_relative_right_bounds
    (z : ℂ) (hz : z ≠ 0)
    (hre : 0 ≤ z.re) :

    (‖principalRelativeR0 z‖ ≤
      (3 / 8 : ℝ) / ‖z‖^(3 / 2 : ℝ)) ∧

    (‖principalRelativeR1 z‖ ≤
      (39 / 40 : ℝ) / ‖z‖^(3 / 2 : ℝ)) := by

  have hn := norm_pos_iff.mpr hz

  have ha :=
    principalSaddle_re_pos z
      (by linarith : 0 < ‖z‖ + z.re)

  have H :=
    saddle_relative_sector_bounds
      (principalSaddle z) ha
      (principalSaddle_right_sector z hz hre)

  simpa only [principalRelativeR0,
    principalRelativeR1,
    principalSaddle_norm_cube] using H

/-- Final scalar asymptotics on |arg z| ≤ π/2.
Both formulas and both quantitative bounds. -/
theorem AiVertical_asymptotics_right
    (z : ℂ) (hz : z ≠ 0)
    (harg : abs z.arg ≤ Real.pi / 2) :

    ((AiVertical z =
      principalAiLeading z *
        (1 + principalRelativeR0 z)) ∧
      ‖principalRelativeR0 z‖ ≤
        (3 / 8 : ℝ) / ‖z‖^(3 / 2 : ℝ)) ∧

    ((deriv AiVertical z =
      principalAiDerivLeading z *
        (1 + principalRelativeR1 z)) ∧
      ‖principalRelativeR1 z‖ ≤
        (39 / 40 : ℝ) / ‖z‖^(3 / 2 : ℝ)) := by

  have hre : 0 ≤ z.re :=
    Complex.abs_arg_le_pi_div_two_iff.mp harg

  have hn := norm_pos_iff.mpr hz

  have F := AiVertical_principal_formulas
    z hz (by linarith)

  have B := principal_relative_right_bounds
    z hz hre

  exact ⟨⟨F.1, B.1⟩, ⟨F.2, B.2⟩⟩

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.principalSaddle_half
#print axioms Nuttall.DeficitI.Airy.Saddle.saddleGaussianIntegral_factor
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_principal_formulas
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_asymptotics_right

