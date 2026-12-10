import Nuttall.DeficitIAiryWideSectorBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

noncomputable section

/-- Polar power with an explicitly chosen angle.
At the negative ray, θ = π and θ = -π must
remain distinct. -/
def d7PolarPower (r θ α : ℝ) : ℂ :=
  Complex.ofReal (r ^ α) * d7Phase (θ * α)

private theorem phase_add_local (x y : ℝ) :
    d7Phase (x+y) = d7Phase x * d7Phase y := by
  unfold d7Phase
  rw [← Complex.exp_add, Complex.ofReal_add]
  congr 1 <;> ring

private theorem phase_neg_local (x : ℝ) :
    d7Phase (-x) = (d7Phase x)⁻¹ := by
  simp only [d7Phase, Complex.ofReal_neg,
    neg_mul, Complex.exp_neg]

private theorem phase_pi_local :
    d7Phase Real.pi = -1 :=
  Complex.exp_pi_mul_I

private theorem phase_neg_pi_local :
    d7Phase (-Real.pi) = -1 := by
  rw [phase_neg_local, phase_pi_local]
  norm_num

private theorem phase_two_pi_local :
    d7Phase (2 * Real.pi) = 1 := by
  simpa only [d7Phase, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
      Complex.exp_two_pi_mul_I

private theorem phase_neg_two_pi_local :
    d7Phase (-(2 * Real.pi)) = 1 := by
  rw [phase_neg_local, phase_two_pi_local, inv_one]

private theorem phase_half_pi_local :
    d7Phase (Real.pi / 2) = Complex.I := by
  simpa only [d7Phase, Complex.ofReal_div,
    Complex.ofReal_ofNat] using
      Complex.exp_pi_div_two_mul_I

private theorem phase_neg_half_pi_local :
    d7Phase (-(Real.pi / 2)) = -Complex.I := by
  rw [phase_neg_local, phase_half_pi_local,
    Complex.inv_I]

private theorem phase_period_local (θ : ℝ) :
    d7Phase (θ - 2 * Real.pi) = d7Phase θ := by

  have H :=
    phase_add_local
      (θ - 2 * Real.pi) (2 * Real.pi)

  rw [show θ - 2 * Real.pi + 2 * Real.pi = θ
        by ring,
      phase_two_pi_local, mul_one] at H

  exact H.symm

/-- The polar power agrees with principal cpow
on the genuine principal angular interval. -/
theorem d7_polar_cpow
    (r θ α : ℝ) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ((r : ℂ) * d7Phase θ) ^ (α : ℂ) =
      d7PolarPower r θ α := by

  have hn : ‖(r : ℂ) * d7Phase θ‖ = r := by
    rw [norm_mul, d7Phase_norm,
      Complex.norm_of_nonneg hr.le, mul_one]

  have ha :
      ((r : ℂ) * d7Phase θ).arg = θ := by

    rw [d7Phase, Complex.exp_mul_I]

    exact
      Complex.arg_mul_cos_add_sin_mul_I hr hθ

  rw [Complex.cpow_ofReal, hn, ha,
    d7PolarPower, d7Phase,
    Complex.exp_ofReal_mul_I]

/-- A column specification records its rotation,
its sign, and its reduced angular displacement. -/
structure D7PhaseColumn where
  rotation : ℕ
  coeff : ℂ
  angleShift : ℝ

/-- false = first column, true = second column. -/
def d7PhaseColumn : Sector → Bool → D7PhaseColumn
  | .upperRight, false => ⟨0, 1, 0⟩
  | .upperRight, true  =>
      ⟨2, -1, -(2 * Real.pi / 3)⟩
  | .upperLeft, false  =>
      ⟨1, -1, -(4 * Real.pi / 3)⟩
  | .upperLeft, true   =>
      ⟨2, -1, -(2 * Real.pi / 3)⟩
  | .lowerLeft, false  =>
      ⟨2, -1, 4 * Real.pi / 3⟩
  | .lowerLeft, true   =>
      ⟨1, 1, 2 * Real.pi / 3⟩
  | .lowerRight, false => ⟨0, 1, 0⟩
  | .lowerRight, true  =>
      ⟨1, 1, 2 * Real.pi / 3⟩

theorem d7_column_is_active
    (S : Sector) (second : Bool) :
    d7UsesRotation S
      (d7PhaseColumn S second).rotation := by

  cases S <;> cases second <;>
    simp [d7PhaseColumn, d7UsesRotation]

/-- Explicit phase identity for the selected
rotation, including the negative shifts. -/
theorem d7_column_rotation_phase
    (S : Sector) (second : Bool) :
    omega ^ (d7PhaseColumn S second).rotation =
      d7Phase (d7PhaseColumn S second).angleShift := by

  have h1 :
      omega = d7Phase (2 * Real.pi / 3) := by
    unfold omega d7Phase
    congr 1
    simp only [Complex.ofReal_div,
      Complex.ofReal_mul,
      Complex.ofReal_ofNat] <;> ring

  have h2 :
      omega^2 = d7Phase (4 * Real.pi / 3) := by
    rw [pow_two, h1, ← phase_add_local]
    congr 1 <;> ring

  have hm1 :
      omega = d7Phase (-(4 * Real.pi / 3)) := by
    rw [h1,
      show -(4 * Real.pi / 3) =
        2 * Real.pi / 3 - 2 * Real.pi by ring,
      phase_period_local]

  have hm2 :
      omega^2 = d7Phase (-(2 * Real.pi / 3)) := by
    rw [h2,
      show -(2 * Real.pi / 3) =
        4 * Real.pi / 3 - 2 * Real.pi by ring,
      phase_period_local]

  cases S <;> cases second

  · simp [d7PhaseColumn, d7Phase]
  · exact hm2
  · simpa only [d7PhaseColumn, pow_one] using hm1
  · exact hm2
  · exact h2
  · simpa only [d7PhaseColumn, pow_one] using h1
  · simp [d7PhaseColumn, d7Phase]
  · simpa only [d7PhaseColumn, pow_one] using h1

/-- The explicit reduced angle stays in the
closed wide sector for every active column. -/
theorem d7_column_reduced_angle
    (S : Sector) (second : Bool)
    (θ : ℝ) (hθ : d7SectorAngle S θ) :
    abs (θ + (d7PhaseColumn S second).angleShift)
      ≤ 2 * Real.pi / 3 := by

  apply abs_le.mpr

  cases S <;> cases second <;>
    simp only [d7SectorAngle, d7PhaseColumn]
      at hθ ⊢ <;>
    constructor <;>
      linarith [hθ.1, hθ.2, Real.pi_pos]

/-- All active rotated powers, with the original
angle θ retained explicitly on the right. -/
theorem d7_active_power
    (S : Sector) (second : Bool)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ) * d7Phase θ)
    (α : ℝ) :

    (omega ^ (d7PhaseColumn S second).rotation * z)
      ^ (α : ℂ) =

    d7Phase
      ((d7PhaseColumn S second).angleShift * α) *
        d7PolarPower ‖z‖ θ α := by

  let c := d7PhaseColumn S second

  change
    (omega^c.rotation*z) ^ (α : ℂ) =
      d7Phase (c.angleShift*α) *
        d7PolarPower ‖z‖ θ α

  have hω : omega^c.rotation =
      d7Phase c.angleShift :=
    d7_column_rotation_phase S second

  have hangle :
      abs (θ+c.angleShift) ≤
        2 * Real.pi / 3 :=
    d7_column_reduced_angle S second θ hθ

  have hioc :
      θ+c.angleShift ∈
        Set.Ioc (-Real.pi) Real.pi := by

    obtain ⟨hlo, hhi⟩ := abs_le.mp hangle

    exact ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩

  have hrot :
      omega^c.rotation*z =
        (‖z‖ : ℂ) *
          d7Phase (θ+c.angleShift) := calc

    _ = omega^c.rotation *
          ((‖z‖ : ℂ)*d7Phase θ) :=
      congrArg (fun w : ℂ =>
        omega^c.rotation*w) hpolar

    _ = _ := by
      rw [hω, phase_add_local]
      ring

  rw [hrot, d7_polar_cpow
    ‖z‖ (θ+c.angleShift) α
    (norm_pos_iff.mpr hz) hioc]

  unfold d7PolarPower

  rw [show (θ+c.angleShift)*α =
      c.angleShift*α + θ*α by ring,
    phase_add_local]

  ring

/-- The signed top-row and exponential factors
reduce to the same constants in every sector. -/
private theorem d7_eta_top_constants
    (S : Sector) (second : Bool) :
    let c := d7PhaseColumn S second
    (d7Phase (c.angleShift*(3/2)) =
      if second then (-1 : ℂ) else 1) ∧
    (c.coeff * d7Phase (c.angleShift*(3/4)) =
      if second then Complex.I else 1) := by

  have h0 :
      d7Phase (0*(3/2)) = 1 ∧
      (1 : ℂ)*d7Phase (0*(3/4)) = 1 := by
    simp [d7Phase]

  have hm1 :
      d7Phase (-(2*Real.pi/3)*(3/2)) = -1 ∧
      (-1 : ℂ) *
        d7Phase (-(2*Real.pi/3)*(3/4)) =
          Complex.I := by

    rw [show -(2*Real.pi/3)*(3/2) =
        -Real.pi by ring,
      phase_neg_pi_local,
      show -(2*Real.pi/3)*(3/4) =
        -(Real.pi/2) by ring,
      phase_neg_half_pi_local]

    constructor <;> ring

  have hm2 :
      d7Phase (-(4*Real.pi/3)*(3/2)) = 1 ∧
      (-1 : ℂ) *
        d7Phase (-(4*Real.pi/3)*(3/4)) = 1 := by

    rw [show -(4*Real.pi/3)*(3/2) =
        -(2*Real.pi) by ring,
      phase_neg_two_pi_local,
      show -(4*Real.pi/3)*(3/4) =
        -Real.pi by ring,
      phase_neg_pi_local]

    constructor <;> ring

  have hp2 :
      d7Phase (4*Real.pi/3*(3/2)) = 1 ∧
      (-1 : ℂ) *
        d7Phase (4*Real.pi/3*(3/4)) = 1 := by

    rw [show 4*Real.pi/3*(3/2) =
        2*Real.pi by ring,
      phase_two_pi_local,
      show 4*Real.pi/3*(3/4) =
        Real.pi by ring,
      phase_pi_local]

    constructor <;> ring

  have hp1 :
      d7Phase (2*Real.pi/3*(3/2)) = -1 ∧
      (1 : ℂ) *
        d7Phase (2*Real.pi/3*(3/4)) =
          Complex.I := by

    rw [show 2*Real.pi/3*(3/2) =
        Real.pi by ring,
      phase_pi_local,
      show 2*Real.pi/3*(3/4) =
        Real.pi/2 by ring,
      phase_half_pi_local]

    constructor <;> ring

  cases S <;> cases second <;>
    first
    | exact h0
    | exact hm1
    | exact hm2
    | exact hp2
    | exact hp1

/-- Exact constants for the exponential, upper row
and lower row of each signed active column.

The factor I in the third identity incorporates
the minus sign of the physical Ai derivative. -/
theorem d7_column_phase_constants
    (S : Sector) (second : Bool) :
    let c := d7PhaseColumn S second

    (d7Phase (c.angleShift*(3/2)) =
      if second then (-1 : ℂ) else 1) ∧

    (c.coeff * omega^c.rotation *
        d7Phase (c.angleShift*(-(1/4 : ℝ))) =
      if second then Complex.I else 1) ∧

    (Complex.I * c.coeff * (omega^c.rotation)^2 *
        d7Phase (c.angleShift*(1/4)) =
      if second then 1 else Complex.I) := by

  let c := d7PhaseColumn S second

  have H :
      (d7Phase (c.angleShift*(3/2)) =
        if second then (-1 : ℂ) else 1) ∧
      (c.coeff*d7Phase (c.angleShift*(3/4)) =
        if second then Complex.I else 1) :=
    d7_eta_top_constants S second

  have hω :
      omega^c.rotation = d7Phase c.angleShift :=
    d7_column_rotation_phase S second

  have hA :
      c.coeff * omega^c.rotation *
        d7Phase (c.angleShift*(-(1/4 : ℝ))) =
      c.coeff * d7Phase (c.angleShift*(3/4)) := by

    rw [hω, mul_assoc, ← phase_add_local]

    rw [show c.angleShift +
        c.angleShift*(-(1/4 : ℝ)) =
        c.angleShift*(3/4) by ring]

  have hQ :
      d7Phase (c.angleShift*(-(1/4 : ℝ))) *
        d7Phase (c.angleShift*(3/2)) =
      d7Phase c.angleShift *
        d7Phase (c.angleShift*(1/4)) := by

    rw [← phase_add_local, ← phase_add_local]
    congr 1 <;> ring

  refine ⟨H.1, hA.trans H.2, ?_⟩

  change
    Complex.I * c.coeff * (omega^c.rotation)^2 *
      d7Phase (c.angleShift*(1/4)) =
    if second then 1 else Complex.I

  calc
    _ = Complex.I *
          ((c.coeff*omega^c.rotation) *
            (d7Phase
              (c.angleShift*(-(1/4 : ℝ))) *
             d7Phase (c.angleShift*(3/2)))) := by

      rw [hQ, ← hω]
      ring

    _ = Complex.I *
          (c.coeff*omega^c.rotation *
            d7Phase
              (c.angleShift*(-(1/4 : ℝ)))) *
          d7Phase (c.angleShift*(3/2)) := by ring

    _ = _ := by
      rw [hA, H.2, H.1]

      cases second

      · simp

      · change Complex.I * Complex.I * (-1) = 1
        rw [← pow_two, Complex.I_sq]
        norm_num

/-- Principal rotated powers with all signed
column factors already evaluated. -/
theorem d7_active_signed_powers
    (S : Sector) (second : Bool)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ) * d7Phase θ) :
    let c := d7PhaseColumn S second
    let w := omega^c.rotation*z

    (w ^ (3/2 : ℂ) =
      (if second then (-1 : ℂ) else 1) *
        d7PolarPower ‖z‖ θ (3/2)) ∧

    (c.coeff * omega^c.rotation *
        w ^ (-(1/4 : ℂ)) =
      (if second then Complex.I else 1) *
        d7PolarPower ‖z‖ θ (-(1/4))) ∧

    (Complex.I * c.coeff * (omega^c.rotation)^2 *
        w ^ (1/4 : ℂ) =
      (if second then 1 else Complex.I) *
        d7PolarPower ‖z‖ θ (1/4)) := by

  let c := d7PhaseColumn S second
  let w := omega^c.rotation*z

  have H := d7_column_phase_constants S second

  have h3 :
      w ^ (3/2 : ℂ) =
        d7Phase (c.angleShift*(3/2)) *
          d7PolarPower ‖z‖ θ (3/2) := by

    simpa only [Complex.ofReal_div,
      Complex.ofReal_ofNat] using
        d7_active_power S second z hz
          θ hθ hpolar (3/2)

  have hm :
      w ^ (-(1/4 : ℂ)) =
        d7Phase
          (c.angleShift*(-(1/4 : ℝ))) *
          d7PolarPower ‖z‖ θ (-(1/4)) := by

    simpa only [Complex.ofReal_neg,
      Complex.ofReal_div,
      Complex.ofReal_one,
      Complex.ofReal_ofNat] using
        d7_active_power S second z hz
          θ hθ hpolar (-(1/4))

  have hp :
      w ^ (1/4 : ℂ) =
        d7Phase (c.angleShift*(1/4)) *
          d7PolarPower ‖z‖ θ (1/4) := by

    simpa only [Complex.ofReal_div,
      Complex.ofReal_one,
      Complex.ofReal_ofNat] using
        d7_active_power S second z hz
          θ hθ hpolar (1/4)

  change
    (w ^ (3/2 : ℂ) =
      (if second then (-1 : ℂ) else 1) *
        d7PolarPower ‖z‖ θ (3/2)) ∧

    (c.coeff * omega^c.rotation *
        w ^ (-(1/4 : ℂ)) =
      (if second then Complex.I else 1) *
        d7PolarPower ‖z‖ θ (-(1/4))) ∧

    (Complex.I * c.coeff * (omega^c.rotation)^2 *
        w ^ (1/4 : ℂ) =
      (if second then 1 else Complex.I) *
        d7PolarPower ‖z‖ θ (1/4))

  refine ⟨?_, ?_, ?_⟩

  · rw [h3, H.1]

  · rw [hm, ← mul_assoc, H.2.1]

  · rw [hp, ← mul_assoc, H.2.2]

/-! Negative-ray boundary values. -/

/-- The polar power is continuous in the
explicit angle, including both endpoints. -/
theorem d7PolarPower_continuous_angle
    (r α : ℝ) :
    Continuous (fun θ : ℝ =>
      d7PolarPower r θ α) := by

  unfold d7PolarPower d7Phase
  fun_prop

theorem d7_negative_ray_representations (r : ℝ) :
    (r : ℂ)*d7Phase Real.pi = -(r : ℂ) ∧
    (r : ℂ)*d7Phase (-Real.pi) = -(r : ℂ) := by

  rw [phase_pi_local, phase_neg_pi_local]
  constructor <;> ring

/-- The exact multiplicative discontinuity between
the two angular boundary values. -/
theorem d7PolarPower_boundary_jump (r α : ℝ) :
    d7PolarPower r Real.pi α =
      d7Phase (2*Real.pi*α) *
        d7PolarPower r (-Real.pi) α := by

  unfold d7PolarPower

  calc
    _ = Complex.ofReal (r^α) *
          d7Phase
            (2*Real.pi*α + (-Real.pi)*α) := by
      congr 1 <;> ring

    _ = _ := by
      rw [phase_add_local]
      ring

/-- The three specific boundary relations
required by the Airy model. -/
theorem d7PolarPower_boundary_values (r : ℝ) :

    (d7PolarPower r Real.pi (1/4) =
      Complex.I *
        d7PolarPower r (-Real.pi) (1/4)) ∧

    (d7PolarPower r Real.pi (-(1/4)) =
      -Complex.I *
        d7PolarPower r (-Real.pi) (-(1/4))) ∧

    (d7PolarPower r Real.pi (3/2) =
      -d7PolarPower r (-Real.pi) (3/2)) := by

  have h3pi :
      d7Phase (3*Real.pi) = -1 := by

    rw [show 3*Real.pi =
        2*Real.pi+Real.pi by ring,
      phase_add_local,
      phase_two_pi_local,
      phase_pi_local, one_mul]

  refine ⟨?_, ?_, ?_⟩

  · rw [d7PolarPower_boundary_jump r (1/4),
      show 2*Real.pi*(1/4) =
        Real.pi/2 by ring,
      phase_half_pi_local]

  · rw [d7PolarPower_boundary_jump r (-(1/4)),
      show 2*Real.pi*(-(1/4 : ℝ)) =
        -(Real.pi/2) by ring,
      phase_neg_half_pi_local]

  · rw [d7PolarPower_boundary_jump r (3/2),
      show 2*Real.pi*(3/2) =
        3*Real.pi by ring,
      h3pi, neg_one_mul]

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_polar_cpow
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_column_rotation_phase
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_active_power
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_column_phase_constants
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_active_signed_powers
#print axioms Nuttall.DeficitI.Airy.Saddle.d7PolarPower_boundary_values

