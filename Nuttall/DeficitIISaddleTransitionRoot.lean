import Nuttall.DeficitIISaddleTransitionProfile

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

theorem c17_root_caps
    (e v d K : ℝ) (ζ : ℂ)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hv : 0 ≤ v)
    (hd : 0 ≤ d)
    (hK : 0 < K)
    (hcap : v+d ≤ K^2)
    (hx : 0 < ζ.re)
    (hy : ζ.im ≤ 0)
    (hroot :
      ζ^2 = (v : ℂ)-I*((e*d : ℝ) : ℂ)) :

    ‖ζ‖ ≤ K ∧
    0 ≤ ζ.re-Real.sqrt v ∧
    ζ.re-Real.sqrt v ≤ K*Real.sqrt e ∧
    |ζ.im| ≤ K*Real.sqrt e ∧
    |(ζ^3).re-(Real.sqrt v)^3| ≤
      6*K^3*Real.sqrt e := by

  let X := ζ.re
  let Y := ζ.im
  let R := Real.sqrt v
  let E := Real.sqrt e

  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _

  have hR2 : R^2 = v :=
    Real.sq_sqrt hv

  have hE2 : E^2 = e :=
    Real.sq_sqrt he.le

  have hre : X^2-Y^2 = v := by
    have H := congrArg Complex.re hroot
    simp [pow_two, Complex.mul_re,
      Complex.mul_im] at H
    dsimp [X, Y]
    nlinarith only [H]

  have him : 2*X*Y = -e*d := by
    have H := congrArg Complex.im hroot
    simp [pow_two, Complex.mul_re,
      Complex.mul_im] at H
    dsimp [X, Y]
    nlinarith only [H]

  have hYle : |Y| ≤ X := by
    apply (sq_le_sq₀
      (abs_nonneg Y) hx.le).mp

    rw [sq_abs]

    linarith only [hre, hv]

  have hn2 : ‖ζ‖^2 ≤ K^2 := by

    rw [← norm_pow, hroot]

    calc
      _ ≤ ‖(v : ℂ)‖ +
          ‖I*((e*d : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
      _ = v+e*d := by
        simp [norm_mul,
          Complex.norm_of_nonneg hv,
          Complex.norm_of_nonneg
            (mul_nonneg he.le hd)]
      _ ≤ v+d := by
        have H := mul_le_of_le_one_left hd he1
        linarith only [H]
      _ ≤ _ := hcap

  have hn : ‖ζ‖ ≤ K :=
    (sq_le_sq₀ (norm_nonneg ζ) hK.le).mp hn2

  have hXK : X ≤ K :=
    (Complex.re_le_norm ζ).trans hn

  have hdK : d ≤ K^2 := by
    linarith only [hcap, hv]

  have hY2 : Y^2 ≤ K^2*e := by

    have H :=
      mul_le_mul_of_nonneg_right
        hYle (abs_nonneg Y)

    rw [abs_of_nonpos hy] at H

    have H' :=
      mul_le_mul_of_nonneg_right hdK he.le

    nlinarith only [H, H', him, he.le, hd,
      mul_nonneg he.le hd]

  have hYE : |Y| ≤ K*E := by

    apply (sq_le_sq₀ (abs_nonneg Y)
      (mul_nonneg hK.le hE)).mp

    rw [sq_abs, mul_pow, hE2]

    exact hY2

  have hRX : R ≤ X := by

    apply (sq_le_sq₀ hR hx.le).mp

    rw [hR2]

    nlinarith only [hre, sq_nonneg Y]

  have hdiff : X-R ≤ |Y| := by

    apply (sq_le_sq₀
      (sub_nonneg.mpr hRX)
      (abs_nonneg Y)).mp

    rw [sq_abs]

    nlinarith only [
      hre, hR2,
      mul_nonneg hR (sub_nonneg.mpr hRX)]

  have hXdiff : X-R ≤ K*E :=
    hdiff.trans hYE

  have hRK : R ≤ K :=
    hRX.trans hXK

  have heE : e ≤ E := by

    apply (sq_le_sq₀ he.le hE).mp

    rw [hE2]

    nlinarith only [
      mul_nonneg he.le (sub_nonneg.mpr he1)]

  have hpoly :
      X^2+X*R+R^2 ≤ 3*K^2 := by

    have h1 :=
      pow_le_pow_left₀ hx.le hXK 2

    have h2 :=
      mul_le_mul hXK hRK hR hK.le

    have h3 :=
      pow_le_pow_left₀ hR hRK 2

    nlinarith only [h1,h2,h3]

  have hcube :
      0 ≤ X^3-R^3 ∧
      X^3-R^3 ≤ 3*K^3*E := by

    constructor

    · exact sub_nonneg.mpr
        (pow_le_pow_left₀ hR hRX 3)

    · calc
        _ = (X-R)*(X^2+X*R+R^2) := by ring
        _ ≤ (K*E)*(3*K^2) :=
          mul_le_mul hXdiff hpoly
            (by positivity) (by positivity)
        _ = _ := by ring

  have hmix : 3*X*Y^2 ≤ 3*K^3*E := by
    calc
      _ ≤ 3*K*(K^2*e) := by gcongr
      _ = (3*K^3)*e := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          heE (by positivity)

  have hcubere :
      (ζ^3).re = X^3-3*X*Y^2 := by

    rw [show ζ^3 = ζ*ζ*ζ by ring]

    simp [X, Y, Complex.mul_re,
      Complex.mul_im] <;> ring

  refine ⟨hn, sub_nonneg.mpr hRX,
    hXdiff, hYE, ?_⟩

  rw [hcubere]

  apply abs_le.mpr

  constructor <;>
    nlinarith only [
      hcube.1, hcube.2, hmix,
      mul_nonneg hx.le (sq_nonneg Y),
      show 0 ≤ K^3*E by positivity]

end
end Nuttall.DeficitII
