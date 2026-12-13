import Nuttall.DeficitIISaddlePrefactorLiteral
import Nuttall.DeficitIISaddleCurvature
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex

noncomputable section

/-- Uniform bounds for the literal scaled Hessian.

The stationarity equation and the exact physical
Hessian formula are retained. No assumption on
the full prefactor or tuned amplitude. -/
theorem d22_physical_curvature_uniform
    {a b u h R e B K M C D : ℝ}
    {z Q : ℂ}
    (hB : 0 < B)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hK : 0 ≤ K)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hAna : AnalyticAt ℂ tempoJointH
      (c18Params a b u h R e,z^2)) :

    let H := tempoSaddleH a b u h R e
    let x := (c18Params a b u h R e,z)
    let U := C+M*K^2
    let V := D+M*K^2
    let E := 2*V+U^2+4*K^2*M

    ‖z‖ ≤ K*e →
    ‖H 0-1‖ ≤ C*e →
    |(H 0).im-e| ≤ D*e^2 →
    ‖H (z^2)-H 0‖ ≤ M*‖z^2‖ →
    ‖deriv H (z^2)‖ ≤ M →

    z*H (z^2) = ((B*e : ℝ) : ℂ) →

    Q = (H (z^2)+2*z^2*deriv H (z^2)) /
      (2*I*z) →

    U*e ≤ 1 →

    2*U*e+(U^2+4*K^2*M)*e^2 ≤ 1/2 →

    E*e ≤ 1 →

    d17Q B x = (e : ℂ)*Q ∧
    1/(4*B) ≤ ‖d17Q B x‖ ∧
    ‖d17Q B x‖ ≤ 3/(4*B) ∧
    1/(2*B) ≤ Q.re := by

  intro H x U V E hz hnear him hlocal hd
    hstation hQ hUsmall hbudget hEsmall

  have hz0 : z ≠ 0 := by
    intro hz'
    rw [hz',zero_mul] at hstation
    exact (Complex.ofReal_ne_zero.mpr
      (mul_pos hB he).ne') hstation.symm

  have hU : 0 ≤ U := by
    dsimp [U]
    positivity

  have hV : 0 ≤ V := by
    dsimp [V]
    positivity

  -- D14: actual multiplier at the saddle.
  have hlocal' : ‖H (z^2)-H 0‖ ≤ M*‖z‖^2 := by
    simpa only [norm_pow] using hlocal
  have hmul :=
    tempoSaddle_multiplier_at_saddle
      he.le he1 hK hM hz hlocal' hnear him

  have hscaled :=
    tempoSaddle_curvature_scaled
      hz0 hstation hQ

  obtain ⟨herr,herrRe⟩ :=
    tempoSaddle_curvature_errors
      he.le hK hM hU hV hUsmall
      hz hd hmul.1 hmul.2 hscaled

  -- Identify the exact D17 regular factor.
  have hHs : d17Hs x = H (z^2) :=
    tempoJointH_literal a b u h R e (z^2)

  have hHt : d17Ht x = deriv H (z^2) := by

    let p := c18Params a b u h R e

    have hpath :
        HasDerivAt
          (fun t : ℂ => (p,t))
          (0,1) (z^2) :=
      (hasDerivAt_const (z^2) p).prodMk
        (hasDerivAt_id' (z^2))

    have HD :=
      hAna.differentiableAt.hasFDerivAt.comp_hasDerivAt
        (z^2) hpath

    have heq :
        (fun t : ℂ => tempoJointH (p,t)) = H :=
      funext (tempoJointH_literal a b u h R e)

    change HasDerivAt
      (fun t : ℂ => tempoJointH (p,t))
      (d17Ht x) (z^2) at HD

    rw [heq] at HD
    exact HD.deriv.symm

  have hQreg : d17Q B x = (e : ℂ)*Q := by
    unfold d17Q
    rw [hHs,hHt]
    exact (tempoSaddle_hessian_scaled_exact
      hB.ne' hz0 hstation hQ).symm

  let Y : ℂ := 2*I*((B*e : ℝ) : ℂ)*Q

  have hErr : ‖Y-1‖ ≤ 1/2 :=
    herr.trans hbudget

  -- Reverse and ordinary triangle inequalities.
  have hLo : (1/2 : ℝ) ≤ ‖Y‖ := by
    have HH := norm_sub_le Y (Y-1)
    rw [show Y-(Y-1) = 1 by ring,
      norm_one] at HH
    linarith only [HH,hErr]

  have hHi : ‖Y‖ ≤ (3/2 : ℝ) := by
    have HH := norm_add_le (Y-1) (1 : ℂ)
    rw [show Y-1+1 = Y by ring,
      norm_one] at HH
    linarith only [HH,hErr]

  have hYeq :
      Y = 2*I*(B : ℂ)*d17Q B x := by
    rw [hQreg]
    dsimp [Y]
    push_cast
    ring

  have hYnorm :
      ‖Y‖ = 2*B*‖d17Q B x‖ := by
    rw [hYeq]
    norm_num [norm_mul,Complex.norm_I,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hB]

  rw [hYnorm] at hLo hHi

  have h4B : 0 < 4*B := by positivity

  have hLower :
      1/(4*B) ≤ ‖d17Q B x‖ :=
    (div_le_iff₀ h4B).mpr
      (by nlinarith only [hLo])

  have hUpper :
      ‖d17Q B x‖ ≤ 3/(4*B) :=
    (le_div_iff₀ h4B).mpr
      (by nlinarith only [hHi])

  have hRe :=
    tempoSaddle_curvature_positive
      hB he hEsmall herrRe

  exact ⟨hQreg,hLower,hUpper,hRe.1⟩

end
end Nuttall.DeficitII
