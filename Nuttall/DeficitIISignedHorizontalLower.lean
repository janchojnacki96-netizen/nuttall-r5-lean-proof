import Nuttall.DeficitIISignedCentralPhase
import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIRightStripGlobalGraphRegular
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

set_option autoImplicit false

open private radicand_cart_re radicand_cart_im
  from Nuttall.DeficitIRightStripBoundary

/-- Signed extension of Part I's horizontal
    multiplier bounds.

    The physical coordinate x is positive;
    the endpoint coordinate a may be negative. -/
theorem a31_signed_horizontal_multiplier
    {a b u h R e x y : ℝ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ e)
    (hx : a < x)
    (hx₀ : 0 < x)
    (hy : y ∈ Icc (-b) b) :

    let w := cartPoint x y
    let T := closedStripRoot a b w
    let M := phaseM u h R e w

    x-a ≤ T.re ∧
    T.re*M.re ≤ (T*M).re := by

  intro w T M

  have hTpos : 0 < T.re :=
    c23_closed_root_positive
      (w:=w)
      (by simpa only [w,cartPoint_re] using hx)
      (by simpa only [w,cartPoint_im] using hy)

  have hsq := closedStripRoot_sq a b w

  have htre := congrArg Complex.re hsq
  have htim := congrArg Complex.im hsq

  change (T^2).re =
    (radicand a b (cartPoint x y)).re at htre

  change (T^2).im =
    (radicand a b (cartPoint x y)).im at htim

  rw [radicand_cart_re,pow_two,
    Complex.mul_re] at htre

  rw [radicand_cart_im,pow_two,
    Complex.mul_im] at htim

  -- Real part of the actual strip root.

  have hTre : x-a ≤ T.re := by

    by_contra! H

    have J :=
      mul_pos (sub_pos.mpr H)
        (show 0 < x-a+T.re by
          linarith only [hx,hTpos])

    have hY :=
      mul_nonneg (sub_nonneg.mpr hy.2)
        (show 0 ≤ b+y by
          linarith only [hy.1])

    nlinarith only [
      J,htre,hY,sq_nonneg T.im]

  -- Opposite signs of the imaginary factors.

  have hSign :=
    (phaseM_signs hu hh hR he
      (w:=w)
      (by simpa only [w,cartPoint_re]
        using hx₀)).2

  change w.im*M.im ≤ 0 at hSign

  have hTI :
      T.re*T.im = (x-a)*y := by
    nlinarith only [htim]

  have hProd :
      T.re*(T.im*M.im) =
        (x-a)*(w.im*M.im) := by
    calc
      _ = (T.re*T.im)*M.im := by ring
      _ = _ := by
        rw [hTI]
        simp only [w,cartPoint_im]
        ring

  have hTm : T.im*M.im ≤ 0 := by

    by_contra! H

    have J := mul_pos hTpos H

    rw [hProd] at J

    exact
      (not_lt_of_ge
        (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr hx.le) hSign)) J

  refine ⟨hTre,?_⟩

  rw [Complex.mul_re]

  calc
    T.re * M.re = T.re * M.re - 0 := (sub_zero _).symm
    _ ≤ T.re * M.re - T.im * M.im := sub_le_sub_left hTm _

/-- Literal positive horizontal derivative
    on a whole fixed physical rectangle.

    No zero selector or Lipschitz bound
    occurs among the assumptions. -/
theorem a31_horizontal_phase_lower
    {e lam ℓ X x y : ℝ}

    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (hℓ : 0 < ℓ)
    (ha : |S.a| ≤ ℓ/2)

    (hx : x ∈ Icc ℓ X)
    (hy : y ∈ Icc (-S.b) S.b) :

    let w := cartPoint x y

    let D :=
      phaseDerivative S.a S.b S.u S.h S.R e w

    HasDerivAt
      (fun z : ℝ =>
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e z y)
      D.re x ∧

    ℓ^2/(3*(X^2+9)) ≤ D.re := by

  intro w D

  let T := closedStripRoot S.a S.b w
  let M := phaseM S.u S.h S.R e w

  have hu : 0 < S.u := by
    linarith [S.u_lower]

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hx₀ : 0 < x :=
    hℓ.trans_le hx.1

  have hX₀ : 0 < X :=
    hx₀.trans_le hx.2

  have hxa : S.a < x := by
    linarith only [
      (abs_le.mp ha).2,hℓ,hx.1]

  have hRS : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hLam := a18_lambda_eq S he

  -- C24: the literal signed phase derivative.

  have hF :=
    c24_closed_phase_hasDerivAt
      (w:=w)
      hu S.h_pos hR
      S.a_eq S.b_eq hRS hLam
      (by simpa only [w,cartPoint_re] using hxa)
      (by simpa only [w,cartPoint_im] using hy)
      (Or.inl
        (by simpa only [w,cartPoint_re]
          using hx₀))

  have hHorizontal :
      HasDerivAt
        (fun z : ℝ =>
          boundaryRePhase
            S.a S.b S.u S.h S.R lam e z y)
        D.re x := by

    have H :=
      hF.comp x (horizontal_hasDerivAt y x)

    simpa only [
      boundaryRePhase,phaseDerivative,
      D,w,Function.comp_def,
      mul_one,Complex.reCLM_apply] using
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H

  obtain ⟨hT,hTM⟩ :=
    a31_signed_horizontal_multiplier
      hu S.h_pos.le hR he hxa hx₀ hy

  have hTlo : ℓ/2 ≤ T.re := by
    change x-S.a ≤ T.re at hT
    linarith only [
      hT,hx.1,(abs_le.mp ha).2]

  -- Uniform denominator bound.

  have hb₃ : S.b ≤ 3 :=
    (a18_b_le_R S).trans S.R_box.2

  have hy₃ : |y| ≤ 3 :=
    (abs_le.mpr hy).trans hb₃

  have hn : Complex.normSq w ≤ X^2+9 := by

    have Hx :=
      (sq_le_sq₀ hx₀.le hX₀.le).mpr hx.2

    have Hy :=
      (sq_le_sq₀
        (abs_nonneg y)
        (by norm_num : (0:ℝ) ≤ 3)).mpr hy₃

    rw [sq_abs] at Hy

    simp only [
      w,Complex.normSq_apply,
      cartPoint_re,cartPoint_im]

    nlinarith only [Hx,Hy]

  have hwne : w ≠ 0 := by
    intro E
    have H := congrArg Complex.re E
    simp only [w,cartPoint_re,
      Complex.zero_re] at H
    exact hx₀.ne' H

  have hn₀ : 0 < Complex.normSq w :=
    Complex.normSq_pos.mpr hwne

  have hRatio :
      ℓ/(X^2+9) ≤
        x/Complex.normSq w :=
    div_le_div₀ hx₀.le hx.1 hn₀ hn

  have hCoef : (2/3:ℝ) ≤ 2/S.R :=
    (le_div_iff₀ hR).mpr
      (by linarith [S.R_box.2])

  -- Existing Part I rational lower bound.

  have hMlo :
      (2/3)*(ℓ/(X^2+9)) ≤ M.re := by

    calc
      _ ≤ (2/S.R)*(x/Complex.normSq w) :=
        mul_le_mul hCoef hRatio
          (by positivity) (by positivity)

      _ ≤ _ := by
        simpa only [M,w,cartPoint_re] using
          phaseM_re_rational_lower
            hu S.h_pos.le hR he
            (w:=w)
            (by simpa only [w,cartPoint_re]
              using hx₀)

  refine ⟨hHorizontal,?_⟩

  change ℓ^2/(3*(X^2+9)) ≤ (T*M).re

  calc
    _ = (ℓ/2)*((2/3)*(ℓ/(X^2+9))) := by
      field_simp [
        show X^2+9 ≠ 0 by positivity] <;> ring

    _ ≤ T.re*M.re :=
      mul_le_mul hTlo hMlo
        (by positivity)
        ((half_pos hℓ).le.trans hTlo)

    _ ≤ _ := hTM

end
end Nuttall.DeficitII
