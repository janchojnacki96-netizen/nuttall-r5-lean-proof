import Nuttall.DeficitIISaddleTransitionRoot

namespace Nuttall.DeficitII

open Complex Set Metric

noncomputable section

def c17HessianNumerator
    (H : ℂ → ℂ) (t : ℂ) : ℂ :=
  H t+2*t*deriv H t

/-- Control both real coordinates of the
actual Hessian numerator on the scaled strip. -/
theorem c17_multiplier_signs
    (H : ℂ → ℂ)
    (t : ℂ)
    (e K M C D : ℝ)
    (he : 0 < e)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (ht : ‖t‖ ≤ K^2*e^2)

    (hlocal :
      ‖H t-H 0‖ ≤ M*‖t‖)

    (hder :
      ‖deriv H t‖ ≤ M)

    (hcenter :
      ‖H 0-1‖ ≤ C*e)

    (him :
      |(H 0).im-e| ≤ D*e^2)

    (hsmallRe :
      C*e+3*M*K^2*e^2 ≤ 1)

    (hsmallIm :
      (D+3*M*K^2)*e ≤ 1/2) :

    0 ≤ (c17HessianNumerator H t).re ∧
      e/2 ≤ (c17HessianNumerator H t).im := by

  let J := c17HessianNumerator H t

  have hterm :
      ‖2*t*deriv H t‖ ≤ 2*M*‖t‖ := by

    simp only [norm_mul]

    norm_num

    calc
      _ ≤ 2*‖t‖*M :=
        mul_le_mul_of_nonneg_left
          hder (by positivity)
      _ = _ := by ring

  have hdist :
      ‖J-H 0‖ ≤ 3*M*K^2*e^2 := by

    have heq :
        J-H 0 =
          (H t-H 0)+2*t*deriv H t := by

      unfold J c17HessianNumerator

      ring

    rw [heq]

    calc
      _ ≤ ‖H t-H 0‖ +
          ‖2*t*deriv H t‖ :=
        norm_add_le _ _
      _ ≤ M*‖t‖+2*M*‖t‖ :=
        add_le_add hlocal hterm
      _ = (3*M)*‖t‖ := by ring
      _ ≤ (3*M)*(K^2*e^2) :=
        mul_le_mul_of_nonneg_left
          ht (by positivity)
      _ = _ := by ring

  have hRe :=
    (Complex.abs_re_le_norm
      (J-H 0)).trans hdist

  have hIm :=
    (Complex.abs_im_le_norm
      (J-H 0)).trans hdist

  rw [Complex.sub_re] at hRe
  rw [Complex.sub_im] at hIm

  have hc :=
    (Complex.abs_re_le_norm
      (H 0-1)).trans hcenter

  simp only [Complex.sub_re,
    Complex.one_re] at hc

  have hsmall :=
    mul_le_mul_of_nonneg_right
      hsmallIm he.le

  constructor

  · linarith only [
      (abs_le.mp hc).1,
      (abs_le.mp hRe).1,
      hsmallRe]

  · nlinarith only [
      (abs_le.mp him).1,
      (abs_le.mp hIm).1,
      hsmall]

/-- Fourth-quadrant square root:
the sign of the physical Hessian is preserved
throughout the compact scaled interval. -/
theorem c17_hessian_positive
    (J ζ κ : ℂ)
    (e K : ℝ)
    (he : 0 < e)
    (hK : 0 < K)
    (hx : 0 < ζ.re)
    (hy : ζ.im ≤ 0)
    (hxy : |ζ.im| ≤ ζ.re)
    (hX : ζ.re ≤ K)
    (hJre : 0 ≤ J.re)
    (hJim : e/2 ≤ J.im)
    (hκ :
      κ = J/(2*I*(e : ℂ)*ζ)) :
    1/(8*K) ≤ κ.re := by

  have hζ : ζ ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hx
    exact (lt_irrefl 0) hx

  have heC : (e : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr he.ne'

  have hden :
      2*I*(e : ℂ)*ζ ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (by norm_num) Complex.I_ne_zero)
        heC)
      hζ

  have hEq :=
    (eq_div_iff hden).mp hκ

  have hraw :=
    congrArg (fun w : ℂ =>
      (w*(starRingEnd ℂ) ζ).im) hEq

  have hre :
      κ.re*(2*e*(ζ.re^2+ζ.im^2)) =
        J.im*ζ.re-J.re*ζ.im := by

    simp [Complex.mul_re,
      Complex.mul_im] at hraw

    nlinarith only [hraw]

  have hy2 :
      ζ.im^2 ≤ ζ.re^2 := by

    have H :=
      pow_le_pow_left₀
        (abs_nonneg ζ.im) hxy 2

    simpa only [sq_abs] using H

  have hx2 :
      ζ.re^2 ≤ K*ζ.re := by

    have H :=
      mul_le_mul_of_nonneg_right hX hx.le

    nlinarith only [H]

  have hn :
      ζ.re^2+ζ.im^2 ≤ 2*K*ζ.re := by
    linarith only [hy2,hx2]

  have hnum :
      e*ζ.re/2 ≤
        J.im*ζ.re-J.re*ζ.im := by

    have H :=
      mul_le_mul_of_nonneg_right
        hJim hx.le

    have H' :=
      mul_nonpos_of_nonneg_of_nonpos
        hJre hy

    linarith only [H,H']

  have hratio :
      (1/(8*K))*(2*e*
        (ζ.re^2+ζ.im^2)) ≤
          e*ζ.re/2 := by

    calc
      _ = (e/(4*K))*
          (ζ.re^2+ζ.im^2) := by ring
      _ ≤ (e/(4*K))*(2*K*ζ.re) :=
        mul_le_mul_of_nonneg_left
          hn (by positivity)
      _ = _ := by
        field_simp [hK.ne'] <;> ring

  have hpos :
      0 < 2*e*(ζ.re^2+ζ.im^2) := by

    apply mul_pos (by positivity)

    exact add_pos_of_pos_of_nonneg
      (pow_pos hx 2) (sq_nonneg _)

  apply le_of_mul_le_mul_right _ hpos

  rw [hre]

  exact hratio.trans hnum

end
end Nuttall.DeficitII
