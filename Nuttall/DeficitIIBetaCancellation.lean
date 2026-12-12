import Nuttall.DeficitIISaddleConjugation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open scoped ComplexConjugate

noncomputable section

def c10Diagonal (gp D : ℂ) : ℂ :=
  Complex.I * gp / D ^ 2

def c10Off
    (z v gz gv Dz Dv : ℂ) : ℂ :=
  Complex.I * Complex.sinh (gv - gz) /
    ((v - z) * Dz * Dv)

/-- The off-diagonal kernel is symmetric:
both the numerator and the gap change sign. -/
theorem c10_off_swap
    (z v gz gv Dz Dv : ℂ) :
    c10Off z v gz gv Dz Dv =
      c10Off v z gv gz Dv Dz := by
  unfold c10Off
  have hgap : (z-v)*Dv*Dz = -((v-z)*Dz*Dv) := by ring
  have hnum : Complex.I * Complex.sinh (gz-gv) =
      -(Complex.I * Complex.sinh (gv-gz)) := by
    rw [show gz - gv = -(gv - gz) by ring, Complex.sinh_neg, mul_neg]
  calc
    _ = (-(Complex.I * Complex.sinh (gv-gz))) / (-((v-z)*Dz*Dv)) :=
      (neg_div_neg_eq _ _).symm
    _ = _ := congrArg₂ (· / ·) hnum.symm hgap.symm

/-- Reflection of the diagonal kernel.
The derivative reflection has a minus sign. -/
theorem c10_diagonal_conj
    (gp gm D E : ℂ)
    (hg : gm = -conj gp)
    (hD : E = conj D) :
    c10Diagonal gm E =
      conj (c10Diagonal gp D) := by
  rw [hg, hD]
  simp [c10Diagonal, map_div₀,
    Complex.conj_I, mul_neg, neg_mul]

/-- The branch ambiguity of g disappears in sinh.
The multiple of 2πi may be any integer. -/
theorem c10_sinh_branch
    (g h : ℂ)
    (n : ℤ)
    (hbranch :
      h = -conj g +
        n • (2 * (Real.pi : ℂ) * Complex.I)) :
    Complex.sinh (h - g) =
      (Real.sinh (-2 * g.re) : ℂ) := by
  have he :
      h - g =
        ((-2 * g.re : ℝ) : ℂ) +
          n • (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hbranch]
    calc
      _ = -(g + conj g) +
          n • (2 * (Real.pi : ℂ) * Complex.I) := by
        ring
      _ = _ := by
        rw [Complex.add_conj]
        push_cast
        ring
  rw [he,
    (Complex.sinh_periodic.zsmul n) _,
    ← Complex.ofReal_sinh]

/-- The separation of conjugate saddles is
a purely imaginary number. -/
theorem c10_conj_gap
    (z : ℂ) :
    conj z - z =
      ((-2 * z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;>
    ring

/-- Derive the actual real value of the mixed kernel,
rather than postulating its reality. -/
theorem c10_off_real_value
    (z v g h D E : ℂ)
    (t : ℝ)
    (ht : t ≠ 0)
    (hgap : v - z = (t : ℂ) * Complex.I)
    (hD : D ≠ 0)
    (hE : E = conj D)
    (n : ℤ)
    (hbranch :
      h = -conj g +
        n • (2 * (Real.pi : ℂ) * Complex.I)) :
    c10Off z v g h D E =
      ((Real.sinh (-2 * g.re) /
        (t * ‖D‖ ^ 2) : ℝ) : ℂ) := by
  rw [hE]
  have hden :
      (v - z) * D * conj D =
        ((t * ‖D‖ ^ 2 : ℝ) : ℂ) *
          Complex.I := by
    rw [hgap]
    calc
      _ = (t : ℂ) * (D * conj D) *
          Complex.I := by ring
      _ = _ := by
        rw [c10_mul_conj_cast,
          Complex.ofReal_mul]

  have hn : ‖D‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hD

  have htD : t * ‖D‖ ^ 2 ≠ 0 :=
    mul_ne_zero ht (pow_ne_zero _ hn)

  have hc :
      ((t * ‖D‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast htD

  unfold c10Off
  rw [c10_sinh_branch g h n hbranch,
    hden, Complex.ofReal_div]
  field_simp [hc, Complex.I_ne_zero] <;> ring

/-- Reality of the actual mixed kernel. -/
theorem c10_off_real
    (z v g h D E : ℂ)
    (t : ℝ)
    (ht : t ≠ 0)
    (hgap : v - z = (t : ℂ) * Complex.I)
    (hD : D ≠ 0)
    (hE : E = conj D)
    (n : ℤ)
    (hbranch :
      h = -conj g +
        n • (2 * (Real.pi : ℂ) * Complex.I)) :
    conj (c10Off z v g h D E) =
      c10Off z v g h D E := by
  rw [c10_off_real_value
    z v g h D E t ht hgap hD hE n hbranch,
    Complex.conj_ofReal]

/-- Nonvanishing of the diagonal model kernel. -/
theorem c10_diagonal_ne_zero
    (gp D : ℂ)
    (hgp : gp ≠ 0)
    (hD : D ≠ 0) :
    c10Diagonal gp D ≠ 0 := by
  unfold c10Diagonal
  exact div_ne_zero
    (mul_ne_zero Complex.I_ne_zero hgp)
    (pow_ne_zero _ hD)

/-- Exact cancellation of D₀ in the definition
of beta. No asymptotic estimate of |D₀| is needed. -/
theorem c10_beta_cancel_D
    (z v g h gp D E : ℂ)
    (hgap : v - z ≠ 0)
    (hgp : gp ≠ 0)
    (hD : D ≠ 0)
    (hE : E = conj D) :
    c10Beta
      (c10Diagonal gp D)
      (c10Off z v g h D E) =
      ‖Complex.sinh (h - g)‖ /
        (‖v - z‖ * ‖gp‖) := by
  have hd : ‖D‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hD
  have hg : ‖gp‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hgp
  have hv : ‖v - z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hgap
  unfold c10Beta c10Diagonal c10Off
  rw [hE]
  simp only [norm_div, norm_mul, norm_pow,
    Complex.norm_I, Complex.norm_conj, one_mul]
  field_simp [hd, hg, hv] <;> ring

end

end Nuttall.DeficitII
