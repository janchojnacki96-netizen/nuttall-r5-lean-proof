import Nuttall.DeficitIAirySaddlePrincipal
import Nuttall.DeficitIAiryModel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

noncomputable section

/-- Wide-sector condition for the principal saddle. -/
theorem principalSaddle_wide_sector
    (w : ℂ) (hw : w ≠ 0)
    (hwide : -‖w‖ / 2 ≤ w.re) :
    0 < (principalSaddle w).re ∧
      ‖principalSaddle w‖ / 2 ≤
        (principalSaddle w).re := by

  have hn := norm_pos_iff.mpr hw

  have ha : 0 < (principalSaddle w).re :=
    principalSaddle_re_pos w (by linarith)

  refine ⟨ha, ?_⟩

  apply (sq_le_sq₀
    (by positivity) ha.le).mp

  rw [div_pow, principalSaddle_norm_sq,
    principalSaddle_re,
    Real.sq_sqrt
      (show 0 ≤ (‖w‖ + w.re)/2 by linarith)]

  linarith

/-- Specialize the existing relative estimate
to q ≤ 2, without repeating any integral bound. -/
theorem saddle_relative_wide_bounds
    (s : ℂ) (ha : 0 < s.re)
    (hsector : ‖s‖ / 2 ≤ s.re) :

    (‖saddleRelativeR0 s‖ ≤
      (5 / 4 : ℝ) / ‖s‖^3) ∧

    (‖saddleRelativeR1 s‖ ≤
      (11 / 4 : ℝ) / ‖s‖^3) := by

  let q : ℝ := saddleRatio s

  have hr : 0 < ‖s‖ := by
    have H := Complex.abs_re_le_norm s
    rw [abs_of_pos ha] at H
    exact ha.trans_le H

  have hq0 : 0 ≤ q :=
    div_nonneg (norm_nonneg _) ha.le

  have hq : q ≤ 2 := by
    change ‖s‖ / s.re ≤ 2
    apply (div_le_iff₀ ha).2
    linarith

  have hq2 : q^2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ)^2 :=
        pow_le_pow_left₀ hq0 hq 2
      _ = _ := by norm_num

  have hq3 : q^3 ≤ 8 := by
    calc
      _ ≤ (2 : ℝ)^3 :=
        pow_le_pow_left₀ hq0 hq 3
      _ = _ := by norm_num

  have hroot : Real.sqrt q ≤ 3 / 2 := by
    apply (sq_le_sq₀
      (Real.sqrt_nonneg q)
      (by norm_num)).mp

    rw [Real.sq_sqrt hq0]
    linarith only [hq]

  have hA :
      (5 / 48 : ℝ)*Real.sqrt q*q^3 ≤
        5 / 4 := by

    calc
      _ = (5 / 48 : ℝ) *
            (Real.sqrt q*q^3) := by ring

      _ ≤ (5 / 48 : ℝ) *
            ((3 / 2 : ℝ)*8) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hroot hq3
            (pow_nonneg hq0 3) (by norm_num))
          (by norm_num)

      _ = _ := by norm_num

  have hB :
      (1 / 4 : ℝ)*Real.sqrt q*q^2 ≤
        3 / 2 := by

    calc
      _ = (1 / 4 : ℝ) *
            (Real.sqrt q*q^2) := by ring

      _ ≤ (1 / 4 : ℝ) *
            ((3 / 2 : ℝ)*4) :=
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
      _ ≤ (5 / 4 : ℝ) + 3 / 2 :=
        add_le_add hA hB
      _ = _ := by norm_num

/-- Transfer the existing bounds from s to w. -/
theorem principal_relative_wide_bounds
    (w : ℂ) (hw : w ≠ 0)
    (hwide : -‖w‖ / 2 ≤ w.re) :

    (‖principalRelativeR0 w‖ ≤
      (5 / 4 : ℝ) / ‖w‖^(3 / 2 : ℝ)) ∧

    (‖principalRelativeR1 w‖ ≤
      (11 / 4 : ℝ) / ‖w‖^(3 / 2 : ℝ)) := by

  obtain ⟨ha, hs⟩ :=
    principalSaddle_wide_sector w hw hwide

  have H :=
    saddle_relative_wide_bounds
      (principalSaddle w) ha hs

  simpa only [
    principalRelativeR0,
    principalRelativeR1,
    principalSaddle_norm_cube
  ] using H

/-- The angular condition implies the real-part
condition used by the saddle estimate. -/
theorem wide_realpart_of_arg
    (w : ℂ)
    (harg : abs w.arg ≤ 2 * Real.pi / 3) :
    -‖w‖ / 2 ≤ w.re := by

  have hc :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg w.arg)
      (show 2 * Real.pi / 3 ≤ Real.pi by
        linarith [Real.pi_pos])
      harg

  rw [Real.cos_abs,
    show 2 * Real.pi / 3 =
      Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub,
    Real.cos_pi_div_three] at hc

  have H :=
    mul_le_mul_of_nonneg_left hc (norm_nonneg w)

  rw [Complex.norm_mul_cos_arg] at H

  linarith

/-- Scalar asymptotics with a common reference radius.
This allows the same estimate for every active rotation. -/
def WideScalarAsymptotics (w : ℂ) (r : ℝ) : Prop :=
  ((AiVertical w =
    principalAiLeading w *
      (1 + principalRelativeR0 w)) ∧
    ‖principalRelativeR0 w‖ ≤
      (5 / 4 : ℝ) / r^(3 / 2 : ℝ)) ∧

  ((deriv AiVertical w =
    principalAiDerivLeading w *
      (1 + principalRelativeR1 w)) ∧
    ‖principalRelativeR1 w‖ ≤
      (11 / 4 : ℝ) / r^(3 / 2 : ℝ))

theorem AiVertical_asymptotics_wide
    (w : ℂ) (hw : w ≠ 0)
    (harg : abs w.arg ≤ 2 * Real.pi / 3) :
    WideScalarAsymptotics w ‖w‖ := by

  have hwide := wide_realpart_of_arg w harg
  have hn := norm_pos_iff.mpr hw

  have F := AiVertical_principal_formulas
    w hw (by linarith)

  have B := principal_relative_wide_bounds
    w hw hwide

  exact ⟨⟨F.1, B.1⟩, ⟨F.2, B.2⟩⟩

/-! Geometry of exactly the active arguments
in the four sector matrices of D7. -/

def d7Phase (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

theorem d7Phase_norm (θ : ℝ) :
    ‖d7Phase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem d7Phase_add (x y : ℝ) :
    d7Phase (x+y) = d7Phase x * d7Phase y := by
  unfold d7Phase
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1 <;> ring

private theorem d7Phase_two_pi :
    d7Phase (2 * Real.pi) = 1 := by

  simpa only [
    d7Phase, Complex.ofReal_mul,
    Complex.ofReal_ofNat
  ] using Complex.exp_two_pi_mul_I

private theorem d7Phase_sub_two_pi (θ : ℝ) :
    d7Phase (θ - 2 * Real.pi) = d7Phase θ := by

  have H := d7Phase_add
    (θ - 2 * Real.pi) (2 * Real.pi)

  rw [show θ - 2 * Real.pi + 2 * Real.pi =
        θ by ring,
      d7Phase_two_pi, mul_one] at H

  exact H.symm

private theorem omega_phase :
    omega = d7Phase (2 * Real.pi / 3) := by

  unfold omega d7Phase
  congr 1
  simp only [Complex.ofReal_div,
    Complex.ofReal_mul,
    Complex.ofReal_ofNat] <;> ring

private theorem omega_sq_phase :
    omega^2 = d7Phase (4 * Real.pi / 3) := by

  rw [pow_two, omega_phase, ← d7Phase_add]
  congr 1 <;> ring

private theorem omega_phase_negative :
    omega = d7Phase (-(4 * Real.pi / 3)) := by

  rw [omega_phase,
    show -(4 * Real.pi / 3) =
      2 * Real.pi / 3 - 2 * Real.pi by ring,
    d7Phase_sub_two_pi]

private theorem omega_sq_phase_negative :
    omega^2 = d7Phase (-(2 * Real.pi / 3)) := by

  rw [omega_sq_phase,
    show -(2 * Real.pi / 3) =
      4 * Real.pi / 3 - 2 * Real.pi by ring,
    d7Phase_sub_two_pi]

/-- Closed angular intervals, including both
one-sided descriptions of the negative ray. -/
def d7SectorAngle (S : Sector) (θ : ℝ) : Prop :=
  match S with
  | .upperRight =>
      0 ≤ θ ∧ θ ≤ 2 * Real.pi / 3
  | .upperLeft =>
      2 * Real.pi / 3 ≤ θ ∧ θ ≤ Real.pi
  | .lowerLeft =>
      -Real.pi ≤ θ ∧ θ ≤ -(2 * Real.pi / 3)
  | .lowerRight =>
      -(2 * Real.pi / 3) ≤ θ ∧ θ ≤ 0

/-- Exactly the indices occurring in sectorMatrix.
Column signs do not affect the scalar arguments. -/
def d7UsesRotation (S : Sector) (j : ℕ) : Prop :=
  match S with
  | .upperRight => j = 0 ∨ j = 2
  | .upperLeft  => j = 1 ∨ j = 2
  | .lowerLeft  => j = 2 ∨ j = 1
  | .lowerRight => j = 0 ∨ j = 1

/-- All eight active argument reductions.
No estimate is asserted for an unused rotation. -/
theorem d7_active_phase
    (S : Sector) (θ : ℝ)
    (hθ : d7SectorAngle S θ)
    (j : ℕ) (hj : d7UsesRotation S j) :
    ∃ φ : ℝ,
      abs φ ≤ 2 * Real.pi / 3 ∧
      omega^j * d7Phase θ = d7Phase φ := by

  have go (δ : ℝ)
      (hd : omega^j = d7Phase δ)
      (hlo : -(2 * Real.pi / 3) ≤ θ+δ)
      (hhi : θ+δ ≤ 2 * Real.pi / 3) :
      ∃ φ : ℝ,
        abs φ ≤ 2 * Real.pi / 3 ∧
        omega^j * d7Phase θ = d7Phase φ := by

    refine ⟨θ+δ, abs_le.mpr ⟨hlo, hhi⟩, ?_⟩
    rw [hd, ← d7Phase_add]
    congr 1 <;> ring

  cases S <;>
    simp only [d7SectorAngle, d7UsesRotation]
      at hθ hj

  all_goals rcases hj with rfl | rfl

  -- Upper-right: 0, 2.
  · apply go 0 (by simp [d7Phase]) <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  · apply go (-(2 * Real.pi / 3))
      omega_sq_phase_negative <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  -- Upper-left: 1, 2.
  · apply go (-(4 * Real.pi / 3))
      (by simpa only [pow_one] using
        omega_phase_negative) <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  · apply go (-(2 * Real.pi / 3))
      omega_sq_phase_negative <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  -- Lower-left: 2, 1.
  · apply go (4 * Real.pi / 3)
      omega_sq_phase <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  · apply go (2 * Real.pi / 3)
      (by simpa only [pow_one] using
        omega_phase) <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  -- Lower-right: 0, 1.
  · apply go 0 (by simp [d7Phase]) <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

  · apply go (2 * Real.pi / 3)
      (by simpa only [pow_one] using
        omega_phase) <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

/-- Actual principal arguments and unchanged radii
for all active rotations, including boundary values. -/
theorem d7_active_argument
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ) * d7Phase θ)
    (j : ℕ) (hj : d7UsesRotation S j) :

    abs (omega^j * z).arg ≤
      2 * Real.pi / 3 ∧
    ‖omega^j * z‖ = ‖z‖ := by

  obtain ⟨φ, hφ, hp⟩ :=
    d7_active_phase S θ hθ j hj

  have hrep :
      omega^j*z =
        (‖z‖ : ℂ) * d7Phase φ := calc

    _ = omega^j *
          ((‖z‖ : ℂ) * d7Phase θ) :=
      congrArg (fun w : ℂ => omega^j*w) hpolar

    _ = (‖z‖ : ℂ) *
          (omega^j * d7Phase θ) := by ring

    _ = _ := by rw [hp]

  have hioc : φ ∈ Set.Ioc (-Real.pi) Real.pi := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hφ

    exact ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩

  have harg : (omega^j*z).arg = φ := by

    rw [hrep, d7Phase, Complex.exp_mul_I]

    exact Complex.arg_mul_cos_add_sin_mul_I
      (norm_pos_iff.mpr hz) hioc

  have hnorm : ‖omega^j*z‖ = ‖z‖ := by

    rw [hrep, norm_mul, d7Phase_norm,
      Complex.norm_of_nonneg (norm_nonneg z),
      mul_one]

  exact ⟨by rw [harg]; exact hφ, hnorm⟩

/-- Final scalar interface for precisely the
arguments used in D7, at a common radius |z|. -/
theorem d7_active_scalar_asymptotics
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ) * d7Phase θ)
    (j : ℕ) (hj : d7UsesRotation S j) :
    WideScalarAsymptotics
      (omega^j*z) ‖z‖ := by

  obtain ⟨harg, hnorm⟩ :=
    d7_active_argument S z hz θ hθ hpolar j hj

  have hw : omega^j*z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hnorm]
    exact norm_ne_zero_iff.mpr hz

  simpa only [hnorm] using
    AiVertical_asymptotics_wide
      (omega^j*z) hw harg

/-- Convenient interface for points whose actual
principal argument lies in the specified sector. -/
theorem d7_active_scalar_asymptotics_arg
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (hθ : d7SectorAngle S z.arg)
    (j : ℕ) (hj : d7UsesRotation S j) :
    WideScalarAsymptotics
      (omega^j*z) ‖z‖ := by

  apply d7_active_scalar_asymptotics
    S z hz z.arg hθ ?_ j hj

  exact (Complex.norm_mul_exp_arg_mul_I z).symm

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.principalSaddle_wide_sector
#print axioms Nuttall.DeficitI.Airy.Saddle.saddle_relative_wide_bounds
#print axioms Nuttall.DeficitI.Airy.Saddle.AiVertical_asymptotics_wide
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_active_phase
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_active_argument
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_active_scalar_asymptotics

