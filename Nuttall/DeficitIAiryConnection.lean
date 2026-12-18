import Nuttall.DeficitIAiryUniqueness
import Nuttall.DeficitIAiryJumps
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy

noncomputable section

/-- Chain rule with an independent prefactor
and an independent scaling of the argument. -/
private theorem weighted_hasDerivAt
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (d c z : ℂ) :
    HasDerivAt
      (fun x : ℂ => d * f (c * x))
      (d * c * deriv f (c * z)) z := by

  have hl :
      HasDerivAt (fun x : ℂ => c * x) c z :=
    hasDerivAt_const_mul c

  have h :
      HasDerivAt
        (fun x : ℂ => d * f (c * x))
        (d * (deriv f (c * z) * c)) z :=
    ((hf (c * z)).hasDerivAt.comp z hl).const_mul d

  rw [show d * (deriv f (c * z) * c) =
      d * c * deriv f (c * z) by ring] at h

  exact h

/-- Connection formula for every entire solution
of the Airy ODE and every primitive cube root.
The assumptions on w are explicit. -/
theorem airy_connection_of_ode
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (w : ℂ)
    (hw3 : w^3 = 1)
    (hwSum : 1 + w + w^2 = 0)
    (z : ℂ) :
    f z + w * f (w * z) +
      w^2 * f (w^2 * z) = 0 := by

  let F : ℂ → ℂ :=
    fun x => f x + w * f (w * x) +
      w^2 * f (w^2 * x)

  let G : ℂ → ℂ :=
    fun x => deriv f x +
      (w * w) * deriv f (w * x) +
      (w^2 * w^2) * deriv f (w^2 * x)

  -- First derivative of F.
  have hF (x : ℂ) :
      HasDerivAt F (G x) x := by
    exact
      ((hf x).hasDerivAt.add
        (weighted_hasDerivAt f hf w w x)).add
          (weighted_hasDerivAt f hf
            (w^2) (w^2) x)

  have hdF : Differentiable ℂ F :=
    fun x => (hF x).differentiableAt

  have hder : deriv F = G :=
    funext fun x => (hF x).deriv

  -- The derivative of an entire function is entire.
  have hdf : Differentiable ℂ (deriv f) :=
    hf.deriv

  have hc1 : w * w * w = 1 := calc
    _ = w^3 := by ring
    _ = 1 := hw3

  have hc2 : w^2 * w^2 * w^2 = 1 := calc
    _ = (w^3)^2 := by ring
    _ = 1 := by rw [hw3, one_pow]

  -- Apply the chain rule again, now to deriv f.
  have hG (x : ℂ) :
      HasDerivAt G (x * F x) x := by

    have H :
        HasDerivAt G
          (deriv (deriv f) x +
            (w * w * w) *
              deriv (deriv f) (w * x) +
            (w^2 * w^2 * w^2) *
              deriv (deriv f) (w^2 * x)) x :=
      ((hdf x).hasDerivAt.add
        (weighted_hasDerivAt
          (deriv f) hdf (w * w) w x)).add
            (weighted_hasDerivAt
              (deriv f) hdf
              (w^2 * w^2) (w^2) x)

    have hv :
        deriv (deriv f) x +
          (w * w * w) *
            deriv (deriv f) (w * x) +
          (w^2 * w^2 * w^2) *
            deriv (deriv f) (w^2 * x) =
          x * F x := by
      simp only [hc1, hc2, one_mul, hode]
      dsimp [F]
      ring

    rw [hv] at H
    exact H

  -- F satisfies the same Airy equation.
  have hodeF (x : ℂ) :
      deriv (deriv F) x = x * F x := by
    rw [hder]
    exact (hG x).deriv

  -- F(0) = 0.
  have hF0 : F 0 = 0 := by
    simp only [F, mul_zero]
    calc
      f 0 + w * f 0 + w^2 * f 0 =
          (1 + w + w^2) * f 0 := by ring
      _ = 0 := by rw [hwSum, zero_mul]

  have hc4 : w^2 * w^2 = w := calc
    _ = w^3 * w := by ring
    _ = w := by rw [hw3, one_mul]

  -- G(0) = F'(0) = 0.
  have hG0 : G 0 = 0 := by
    simp only [G, mul_zero, hc4]
    calc
      deriv f 0 +
          (w * w) * deriv f 0 +
          w * deriv f 0 =
        (1 + w + w^2) * deriv f 0 := by ring
      _ = 0 := by rw [hwSum, zero_mul]

  have hF1 : deriv F 0 = 0 := by
    rw [hder]
    exact hG0

  -- Reuse the previously verified uniqueness theorem.
  exact airy_zero_initial_uniqueness
    F hdF hodeF hF0 hF1 z

/-- The project-specific omega is a cube root
of unity. -/
theorem omega_cube_eq_one :
    omega^3 = 1 := by

  calc
    omega^3 =
        Complex.exp
          ((3 : ℂ) *
            (2 * (Real.pi : ℂ) * Complex.I / 3)) := by
      unfold omega
      simpa using
        (Complex.exp_nat_mul
          (2 * (Real.pi : ℂ) * Complex.I / 3)
          3).symm
    _ = Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I) := by
      congr 1
      ring
    _ = 1 := Complex.exp_two_pi_mul_I

/-- The chosen root is in the upper half-plane. -/
theorem omega_im_pos :
    0 < omega.im := by

  have harg :
      2 * (Real.pi : ℂ) * Complex.I / 3 =
        ((2 * Real.pi / 3 : ℝ) : ℂ) *
          Complex.I := by
    simp only [Complex.ofReal_div,
      Complex.ofReal_mul,
      Complex.ofReal_ofNat] <;> ring

  unfold omega
  rw [harg, Complex.exp_ofReal_mul_I_im]

  exact Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])

theorem omega_ne_one :
    omega ≠ 1 := by
  intro h
  have hp := omega_im_pos
  simpa [h] using hp

theorem omega_sum_eq_zero :
    1 + omega + omega^2 = 0 := by

  have hp :
      (omega - 1) *
        (1 + omega + omega^2) = 0 := calc
    _ = omega^3 - 1 := by ring
    _ = 0 := by rw [omega_cube_eq_one, sub_self]

  rcases mul_eq_zero.mp hp with h | h
  · exact (omega_ne_one (sub_eq_zero.mp h)).elim
  · exact h

/-- Exact adapter to the existing hconn parameter
of DeficitIAiryModel and DeficitIAiryJumps. -/
theorem airy_rotated_connection_of_ode
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z) :
    ∀ z, rotated f 0 z + rotated f 1 z +
      rotated f 2 z = 0 := by

  intro z

  simpa only [rotated, pow_zero, pow_one, one_mul]
    using
      airy_connection_of_ode f hf hode omega
        omega_cube_eq_one omega_sum_eq_zero z

/-- Both rows of the existing column relation
now follow from the ODE. -/
theorem airy_column_connection_of_ode
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (z : ℂ) :
    airyColumn f 0 z + airyColumn f 1 z +
      airyColumn f 2 z = 0 :=
  airyColumn_connection f hf
    (airy_rotated_connection_of_ode f hf hode) z

/-- Reuse all four previously verified jump matrices
without an independent connection assumption. -/
theorem airy_jump_of_ode
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (z : ℂ) (r : Ray) :
    let A :=
      sectorMatrix
        (airyColumn f 0 z)
        (airyColumn f 1 z)
        (airyColumn f 2 z)
    A r.plusSide = A r.minusSide * r.jump :=
  airy_jump f hf
    (airy_rotated_connection_of_ode f hf hode)
    z r

end

end Nuttall.DeficitI.Airy

