import Nuttall.DeficitIAiryConnection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitI.Airy

noncomputable section

def airyWronskian (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * deriv g z - deriv f z * g z

/-- Abel identity specialized to the Airy ODE. -/
theorem airy_wronskian_hasDerivAt_zero
    (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g)
    (hfode : ∀ z, deriv (deriv f) z = z * f z)
    (hgode : ∀ z, deriv (deriv g) z = z * g z)
    (z : ℂ) :
    HasDerivAt (airyWronskian f g) 0 z := by
  have hdf : Differentiable ℂ (deriv f) := hf.deriv
  have hdg : Differentiable ℂ (deriv g) := hg.deriv
  have H :
      HasDerivAt (airyWronskian f g)
        (deriv f z * deriv g z +
          f z * deriv (deriv g) z -
          (deriv (deriv f) z * g z +
            deriv f z * deriv g z)) z :=
    ((hf z).hasDerivAt.mul
      (hdg z).hasDerivAt).sub
        ((hdf z).hasDerivAt.mul
          (hg z).hasDerivAt)
  have hz :
      deriv f z * deriv g z +
        f z * deriv (deriv g) z -
        (deriv (deriv f) z * g z +
          deriv f z * deriv g z) = 0 := by
    rw [hfode z, hgode z]
    ring
  rw [hz] at H
  exact H

theorem airy_wronskian_const
    (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g)
    (hfode : ∀ z, deriv (deriv f) z = z * f z)
    (hgode : ∀ z, deriv (deriv g) z = z * g z)
    (z w : ℂ) :
    airyWronskian f g z =
      airyWronskian f g w := by
  have H (x : ℂ) :
      HasDerivAt (airyWronskian f g) 0 x :=
    airy_wronskian_hasDerivAt_zero
      f g hf hg hfode hgode x
  exact is_const_of_deriv_eq_zero
    (fun x => (H x).differentiableAt)
    (fun x => (H x).deriv)
    z w

/-- The derivative includes both rotation factors. -/
theorem airy_rotated_hasDerivAt
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (j : ℕ) (z : ℂ) :
    HasDerivAt (rotated f j)
      ((omega^j)^2 * deriv f (omega^j * z)) z := by
  let c : ℂ := omega^j
  change HasDerivAt
    (fun x : ℂ => c * f (c * x))
    (c^2 * deriv f (c * z)) z
  have hl :
      HasDerivAt (fun x : ℂ => c * x) c z :=
    hasDerivAt_const_mul c
  have H :
      HasDerivAt (fun x : ℂ => c * f (c * x))
        (c * (deriv f (c * z) * c)) z :=
    ((hf (c * z)).hasDerivAt.comp z hl).const_mul c
  rw [show c * (deriv f (c * z) * c) =
      c^2 * deriv f (c * z) by ring] at H
  exact H

theorem airy_rotated_differentiable
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (j : ℕ) :
    Differentiable ℂ (rotated f j) :=
  fun z =>
    (airy_rotated_hasDerivAt f hf j z).differentiableAt

/-- Every rotated solution satisfies the same ODE. -/
theorem airy_rotated_ode
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (j : ℕ) (z : ℂ) :
    deriv (deriv (rotated f j)) z =
      z * rotated f j z := by
  let c : ℂ := omega^j
  have hc : c^3 = 1 := calc
    c^3 = (omega^3)^j := by
      simp only [c, ← pow_mul, Nat.mul_comm j 3]
    _ = 1 := by rw [omega_cube_eq_one, one_pow]
  have hd :
      deriv (rotated f j) =
        fun x => c^2 * deriv f (c * x) :=
    funext fun x =>
      (airy_rotated_hasDerivAt f hf j x).deriv
  have hdf : Differentiable ℂ (deriv f) := hf.deriv
  have hl :
      HasDerivAt (fun x : ℂ => c * x) c z :=
    hasDerivAt_const_mul c
  have H :
      HasDerivAt
        (fun x : ℂ => c^2 * deriv f (c * x))
        (c^2 * (deriv (deriv f) (c * z) * c)) z :=
    ((hdf (c * z)).hasDerivAt.comp z hl).const_mul (c^2)
  rw [hd, H.deriv, hode (c * z)]
  change c^2 * ((c * z) * f (c * z) * c) =
    z * (c * f (c * z))
  calc
    _ = c^3 * (z * (c * f (c * z))) := by ring
    _ = _ := by rw [hc, one_mul]

/-- Initial Wronskian with the exact rotation factors. -/
theorem airy_rotated_wronskian_at_zero
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    airyWronskian (rotated f 0) (rotated f 1) 0 =
      (omega^2 - omega) * (f 0 * deriv f 0) := by
  rw [airyWronskian,
    (airy_rotated_hasDerivAt f hf 0 0).deriv,
    (airy_rotated_hasDerivAt f hf 1 0).deriv]
  simp only [rotated, pow_zero, pow_one,
    one_pow, one_mul, mul_zero]
  ring

/-- The sign depends on the chosen upper-half-plane root. -/
theorem omega_sq_sub_eq_neg_I_sqrt_three :
    omega^2 - omega =
      -Complex.I * (Real.sqrt 3 : ℂ) := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I / 3 =
        ((2 * Real.pi / 3 : ℝ) : ℂ) *
          Complex.I := by
    simp only [Complex.ofReal_div,
      Complex.ofReal_mul,
      Complex.ofReal_ofNat] <;> ring

  have hw :
      omega = -(1 / 2 : ℂ) +
        (Real.sqrt 3 : ℂ) / 2 * Complex.I := by
    unfold omega
    rw [harg, Complex.exp_ofReal_mul_I,
      show 2 * Real.pi / 3 =
        Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;>
      simp only [Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]

  calc
    omega^2 - omega = -1 - 2 * omega := by
      linear_combination omega_sum_eq_zero
    _ = _ := by rw [hw]; ring

/-- Exact conversion from the scalar Wronskian
to the existing normalized matrix columns. -/
theorem airy_column_pair_det_wronskian
    (f : ℂ → ℂ) (z : ℂ) :
    (columns (airyColumn f 0 z)
      (airyColumn f 1 z)).det =
      -(2 * (Real.pi : ℂ)) * Complex.I *
        airyWronskian (rotated f 0) (rotated f 1) z := by

  let k : ℂ := Real.sqrt (2 * Real.pi)

  have hk : k^2 = 2 * (Real.pi : ℂ) := by
    change (↑(Real.sqrt (2 * Real.pi)) : ℂ)^2 =
      2 * (Real.pi : ℂ)
    rw [← Complex.ofReal_pow,
      Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity),
      Complex.ofReal_mul, Complex.ofReal_ofNat]

  calc
    _ = -(k^2) * Complex.I *
          airyWronskian (rotated f 0) (rotated f 1) z := by
      rw [Matrix.det_fin_two]
      change
        (k * rotated f 0 z) *
          (k * (-Complex.I * deriv (rotated f 1) z)) -
        (k * rotated f 1 z) *
          (k * (-Complex.I * deriv (rotated f 0) z)) = _
      unfold airyWronskian
      ring
    _ = _ := by rw [hk]

/-- The determinant at any point is fixed by
one product of initial values. -/
theorem airy_column_pair_det_formula
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (z : ℂ) :
    (columns (airyColumn f 0 z)
      (airyColumn f 1 z)).det =
      -(2 * (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)) *
        (f 0 * deriv f 0) := by

  rw [airy_column_pair_det_wronskian,
    airy_wronskian_const
      (rotated f 0) (rotated f 1)
      (airy_rotated_differentiable f hf 0)
      (airy_rotated_differentiable f hf 1)
      (airy_rotated_ode f hf hode 0)
      (airy_rotated_ode f hf hode 1)
      z 0,
    airy_rotated_wronskian_at_zero f hf,
    omega_sq_sub_eq_neg_I_sqrt_three]

  calc
    _ = (2 * (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)) *
          Complex.I^2 * (f 0 * deriv f 0) := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- The precise remaining normalization hypothesis. -/
theorem airy_column_pair_det_one
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (hprod : f 0 * deriv f 0 =
      -1 / (2 * (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)))
    (z : ℂ) :
    (columns (airyColumn f 0 z)
      (airyColumn f 1 z)).det = 1 := by

  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

  rw [airy_column_pair_det_formula f hf hode z, hprod]
  field_simp [hpi, hs] <;> ring

/-- Reuse the already verified determinant transport.
No sector algebra or connection formula is repeated. -/
theorem airy_sector_det_of_initial_product
    (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv (deriv f) z = z * f z)
    (hprod : f 0 * deriv f 0 =
      -1 / (2 * (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)))
    (z : ℂ) (s : Sector) :
    (sectorMatrix
      (airyColumn f 0 z)
      (airyColumn f 1 z)
      (airyColumn f 2 z) s).det = 1 :=
  sectorMatrix_det _ _ _
    (airy_column_connection_of_ode f hf hode z)
    (airy_column_pair_det_one f hf hode hprod z)
    s

end

end Nuttall.DeficitI.Airy

