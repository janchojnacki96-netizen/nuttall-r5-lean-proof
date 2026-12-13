import Nuttall.DeficitIISaddleTransitionProfile
import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIILimitingSaddleProfile
import Nuttall.DeficitIIRemainderAsymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Filter

noncomputable section

def c19ProfileCoeff
    (B K M C D E X₀ : ℝ) : ℝ :=
  2*M*K^5 + C*K^3 + D*K +
    (2/3)*(3+E)*K^3 +
    B*X₀ + 2*B^2*K

/-- Uniform upper profile from the actual
lifted phase and C17a.

The C18 equality is exact, with the full
logarithmic period retained. No maximum
or asymptotic profile is assumed. -/
theorem c19_literal_profile_upper
    (H Phi φ : ℂ → ℂ)
    (w ζ : ℂ)
    (e B K M C D E X₀ v d x₀ r lam : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hB : 0 < B)
    (hB_eq : B = 2*Real.log 2)
    (hK : 1 ≤ K)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hE : 0 ≤ E)
    (hX₀ : 0 ≤ X₀)
    (hv : 0 ≤ v)
    (hd : 0 ≤ d)
    (hcap : v+d ≤ K^2)

    (hzre : 0 < ζ.re)
    (hzim : ζ.im ≤ 0)
    (hroot :
      ζ^2 = (v : ℂ)-I*((e*d : ℝ) : ℂ))

    (hRe : |(H 0).re-1| ≤ C*e)
    (hIm : |(H 0).im-e| ≤ E*e^2)
    (hsmall : C*e ≤ 1)
    (hdisp : |d-2*B^2| ≤ D*e)
    (hpos : |x₀-(4/3)*B^2| ≤ X₀*e)

    (hwre : w.re = e^3*x₀)

    -- Exact output of C18.
    (hPhase :
      φ w = Phi ((e : ℂ)*ζ) +
        2*(lam : ℂ)*(Real.pi : ℂ)*I)

    -- Common physical disk.
    (hr : 0 < r)
    (hz : (e : ℂ)*ζ ∈ ball (0 : ℂ) r)
    (hzero : Phi 0 = 0)
    (hH : ∀ t ∈ ball (0 : ℂ) (r^2),
      AnalyticAt ℂ H t ∧
        ‖deriv H t‖ ≤ M)
    (hPhi : ∀ ξ ∈ ball (0 : ℂ) r,
      HasDerivAt Phi
        (2*I*ξ^2*H (ξ^2)) ξ) :

    (c13Action e φ w).re ≤

      e^4 *
        (tempoLimitingProfile B v +
          c19ProfileCoeff B K M C D E X₀ *
            Real.sqrt e) := by

  let X := ζ.re
  let Y := ζ.im
  let R := Real.sqrt v
  let Z := (ζ^3).re
  let h₀ := H 0

  have hK0 : 0 < K :=
    zero_lt_one.trans_le hK

  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = v := Real.sq_sqrt hv

  have hrootRe : X^2-Y^2 = v := by
    have H := congrArg Complex.re hroot
    simp [pow_two,Complex.mul_re,
      Complex.mul_im] at H
    simpa [X,Y,pow_two] using H

  have hrootIm : 2*X*Y = -e*d := by
    have H := congrArg Complex.im hroot
    simp [pow_two,Complex.mul_re,
      Complex.mul_im] at H
    dsimp [X,Y]
    nlinarith only [H]

  have hYle : |Y| ≤ X := by
    apply (sq_le_sq₀
      (abs_nonneg Y) hzre.le).mp
    rw [sq_abs]
    linarith only [hrootRe,hv]

  have hn2 : ‖ζ‖^2 ≤ K^2 := by
    rw [← norm_pow,hroot]
    calc
      _ ≤ ‖(v : ℂ)‖ +
          ‖I*((e*d : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
      _ = v+e*d := by
        simp [abs_of_nonneg hv, abs_of_nonneg he.le, abs_of_nonneg hd]
      _ ≤ v+d := by
        linarith only [
          mul_le_of_le_one_left hd he1]
      _ ≤ _ := hcap

  have hn : ‖ζ‖ ≤ K :=
    (sq_le_sq₀
      (norm_nonneg ζ) hK0.le).mp hn2

  have hXK : X ≤ K :=
    (Complex.re_le_norm ζ).trans hn

  have hdK : d ≤ K^2 := by
    linarith only [hcap,hv]

  have hY2 : Y^2 ≤ K^2*e := by

    have H :=
      mul_le_mul_of_nonneg_right
        hYle (abs_nonneg Y)

    rw [abs_of_nonpos hzim] at H

    have H' :=
      mul_le_mul_of_nonneg_right hdK he.le

    nlinarith only [H,H',hrootIm,
      mul_nonneg he.le hd]

  have hRX : R ≤ X := by
    apply (sq_le_sq₀ hR hzre.le).mp
    rw [hR2]
    nlinarith only [hrootRe,sq_nonneg Y]

  have hXdiff : X-R ≤ K*Real.sqrt e := by

    apply (sq_le_sq₀
      (sub_nonneg.mpr hRX)
      (by positivity)).mp

    rw [mul_pow,Real.sq_sqrt he.le]

    have H :
        (X-R)^2 ≤ Y^2 := by
      nlinarith only [
        hrootRe,hR2,
        mul_nonneg hR
          (sub_nonneg.mpr hRX)]

    exact H.trans hY2

  have hZabs : |Z| ≤ K^3 := by
    calc
      _ ≤ ‖ζ^3‖ :=
        Complex.abs_re_le_norm _
      _ = ‖ζ‖^3 := norm_pow _ _
      _ ≤ _ :=
        pow_le_pow_left₀
          (norm_nonneg _) hn 3

  have hZeq : Z = X^3-3*X*Y^2 := by
    dsimp [Z,X,Y]
    rw [show ζ^3 = ζ*ζ*ζ by ring]
    simp [Complex.mul_re,
      Complex.mul_im] <;> ring

  have hZlower :
      R^3-3*K^3*e ≤ Z := by

    have h₁ :=
      pow_le_pow_left₀ hR hRX 3

    have h₂ : X*Y^2 ≤ K*(K^2*e) :=
      mul_le_mul hXK hY2
        (sq_nonneg Y) hK0.le

    rw [hZeq]

    nlinarith only [h₁,h₂]

  -- Exact imaginary cubic coefficient.
  have hCubeIm :
      (ζ^3).im = -(3/2)*e*d*X-Y^3 := by

    have H :=
      congrArg
        (fun s : ℝ => (3/2)*X*s)
        hrootIm

    rw [show ζ^3 = ζ*ζ*ζ by ring]

    simp [X,Y,Complex.mul_re,
      Complex.mul_im] at H ⊢

    nlinarith only [H]

  have hh₀ : 0 ≤ h₀.re := by
    have H := (abs_le.mp hRe).1
    change -(C*e) ≤ h₀.re-1 at H
    linarith only [H,hsmall]

  have hcoef :
      |h₀.im/e-1| ≤ E*e := by

    rw [show h₀.im/e-1 =
      (h₀.im-e)/e by
        field_simp [he.ne'] <;> ring,
      abs_div,abs_of_pos he]

    apply (div_le_iff₀ he).mpr

    calc
      _ ≤ E*e^2 := hIm
      _ = _ := by ring

  -- Real part of the shifted cubic term.
  have hFirst :
      h₀.re*d*X ≤
        2*B^2*R +
          (C*K^3+D*K)*e +
          2*B^2*K*Real.sqrt e := by

    have hdX : d*X ≤ K^3 := by
      calc
        _ ≤ K^2*K :=
          mul_le_mul hdK hXK
            hzre.le (sq_nonneg K)
        _ = _ := by ring

    have hh :
        h₀.re-1 ≤ C*e :=
      (abs_le.mp hRe).2

    have h₁ :=
      mul_le_mul_of_nonneg_right
        hh (mul_nonneg hd hzre.le)

    have h₁' :=
      mul_le_mul_of_nonneg_left
        hdX (mul_nonneg hC he.le)

    have h₂ :=
      mul_le_mul_of_nonneg_right
        (abs_le.mp hdisp).2 hzre.le

    have h₂' :=
      mul_le_mul_of_nonneg_left
        hXK (mul_nonneg hD he.le)

    have h₃ :=
      mul_le_mul_of_nonneg_left
        hXdiff (show 0 ≤ 2*B^2 by positivity)

    nlinarith only [h₁,h₁',h₂,h₂',h₃]

  have hThird :
      R^3-(3+E)*K^3*e ≤
        (h₀.im/e)*Z := by

    have H :=
      mul_le_mul hcoef hZabs
        (abs_nonneg Z)
        (mul_nonneg hE he.le)

    rw [← abs_mul] at H

    have H' := (abs_le.mp H).1

    nlinarith only [H',hZlower]

  -- This term is helpful, including v = 0.
  have hNeg :
      (2/3)*h₀.re*Y^3/e ≤ 0 := by

    have hY3 : Y^3 ≤ 0 := by
      have H :=
        mul_nonpos_of_nonpos_of_nonneg
          hzim (sq_nonneg Y)
      nlinarith only [H]

    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hY3) he.le

  have hShift :=
    mul_le_mul_of_nonneg_left
      (abs_le.mp hpos).1 hB.le

  let L : ℝ :=
    h₀.re*d*X +
      (2/3)*h₀.re*Y^3/e -
      (2/3)*(h₀.im/e)*Z

  let C₀ :=
    C*K^3+D*K+
      (2/3)*(3+E)*K^3+B*X₀

  have hLeading :
      L-B*x₀ ≤
        tempoLimitingProfile B v +
          C₀*e+
          2*B^2*K*Real.sqrt e := by

    unfold L C₀ tempoLimitingProfile

    change
      _ ≤ 2*B^2*R-(2/3)*R^3-
        (4/3)*B^3 + _ + _

    nlinarith only [
      hFirst,hThird,hNeg,hShift]

  -- Use the already audited C17a radial error.
  have hRad :=
    c17_radial_error H Phi r M
      ((e : ℂ)*ζ)
      hr hM hz hzero hH hPhi

  let P :=
    (2/3 : ℂ)*I*((e : ℂ)*ζ)^3*h₀

  have hPnorm :
      ‖(e : ℂ)*ζ‖ ≤ e*K := by
    rw [norm_mul,Complex.norm_of_nonneg he.le]
    exact mul_le_mul_of_nonneg_left hn he.le

  have hErr :
      (Phi ((e : ℂ)*ζ)).re-P.re ≤
        2*M*K^5*e^5 := by

    have H :=
      (Complex.re_le_norm
        (Phi ((e : ℂ)*ζ)-P)).trans hRad

    rw [Complex.sub_re] at H

    calc
      _ ≤ 2*M*‖(e : ℂ)*ζ‖^5 := H
      _ ≤ 2*M*(e*K)^5 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (norm_nonneg _) hPnorm 5)
          (by positivity)
      _ = _ := by ring

  have hPre : P.re = e^4*L := by

    have H :
        P.re =
          -(2/3)*e^3*
            ((ζ^3).im*h₀.re+
              Z*h₀.im) := by

      unfold P Z

      rw [mul_pow]
      have hrp : ((e : ℂ)^3).re = e^3 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hip : ((e : ℂ)^3).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
      norm_num [Complex.mul_re,Complex.mul_im,hrp,hip,Complex.div_re] <;> ring

    rw [H,hCubeIm]

    unfold L

    field_simp [he.ne'] <;> ring

  have hAction :
      (c13Action e φ w).re =
        (Phi ((e : ℂ)*ζ)).re -
          B*e^4*x₀ := by

    unfold c13Action

    rw [hPhase,← hB_eq]

    simp [Complex.mul_re,
      Complex.mul_im,hwre] <;> ring

  have heSqrt : e ≤ Real.sqrt e := by
    apply (sq_le_sq₀
      he.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt he.le]
    nlinarith only [
      mul_nonneg he.le
        (sub_nonneg.mpr he1)]

  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    positivity

  rw [hPre] at hErr
  rw [hAction]

  calc
    _ ≤ e^4*(L-B*x₀) +
        2*M*K^5*e^5 := by
      linarith only [hErr]

    _ ≤ e^4*
        (tempoLimitingProfile B v +
          C₀*e +
          2*B^2*K*Real.sqrt e) +
          2*M*K^5*e^5 :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          hLeading (by positivity))
        le_rfl

    _ = e^4*
        (tempoLimitingProfile B v +
          (C₀+2*M*K^5)*e +
          2*B^2*K*Real.sqrt e) := by
      ring

    _ ≤ e^4*
        (tempoLimitingProfile B v +
          (C₀+2*M*K^5)*Real.sqrt e +
          2*B^2*K*Real.sqrt e) := by
      gcongr

    _ = _ := by
      unfold c19ProfileCoeff C₀
      ring

end
end Nuttall.DeficitII
