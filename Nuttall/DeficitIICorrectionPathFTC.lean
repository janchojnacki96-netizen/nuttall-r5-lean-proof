import Nuttall.DeficitIICorrectionMomentAnalytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- Complex FTC from the two real absolutely
    continuous coordinate functions.

    The derivative need only exist a.e.,
    so corners of a graph are allowed. -/
theorem complex_interval_FTC_ae
    {f g : ℝ → ℂ} {l r : ℝ}
    (hre : AbsolutelyContinuousOnInterval
      (fun y => (f y).re) l r)
    (him : AbsolutelyContinuousOnInterval
      (fun y => (f y).im) l r)
    (hder : ∀ᵐ y ∂volume,
      y ∈ uIcc l r → HasDerivAt f (g y) y)
    (hI : IntervalIntegrable g volume l r) :
    (∫ y in l..r, g y) = f r-f l := by

  have hR :
      (∫ y in l..r, (g y).re) =
        (f r).re-(f l).re := by

    calc
      _ = ∫ y in l..r,
          deriv (fun x => (f x).re) y := by

        apply intervalIntegral.integral_congr_ae

        filter_upwards [hder] with y hy hmem

        have H :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt
            y (hy (uIoc_subset_uIcc hmem))

        have hf : (⇑Complex.reCLM ∘ f) = (fun x : ℝ => (f x).re) := by
          funext x
          exact Complex.reCLM_apply (f x)
        have gEq := H.deriv.symm
        rw [hf] at gEq
        simpa only [Complex.reCLM_apply] using gEq

      _ = _ := hre.integral_deriv_eq_sub

  have hI' :
      (∫ y in l..r, (g y).im) =
        (f r).im-(f l).im := by

    calc
      _ = ∫ y in l..r,
          deriv (fun x => (f x).im) y := by

        apply intervalIntegral.integral_congr_ae

        filter_upwards [hder] with y hy hmem

        have H :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt
            y (hy (uIoc_subset_uIcc hmem))

        have hf : (⇑Complex.imCLM ∘ f) = (fun x : ℝ => (f x).im) := by
          funext x
          exact Complex.imCLM_apply (f x)
        have gEq := H.deriv.symm
        rw [hf] at gEq
        simpa only [Complex.imCLM_apply] using gEq

      _ = _ := him.integral_deriv_eq_sub

  apply Complex.ext

  · calc
      _ = ∫ y in l..r, (g y).re := by

        simpa only [Complex.reCLM_apply]
          using
            (Complex.reCLM.intervalIntegral_comp_comm
              hI).symm

      _ = _ := by
        rw [hR, Complex.sub_re]

  · calc
      _ = ∫ y in l..r, (g y).im := by

        simpa only [Complex.imCLM_apply]
          using
            (Complex.imCLM.intervalIntegral_comp_comm
              hI).symm

      _ = _ := by
        rw [hI', Complex.sub_im]

/-- Transfer a genuine primitive to an a.e.
    differentiable parametrized contour. -/
theorem correction_path_primitive_FTC
    {P G : ℂ → ℂ}
    {γ v : ℝ → ℂ}
    {U : Set ℂ} {l r : ℝ}
    (hP : ∀ z ∈ U, HasDerivAt P (G z) z)
    (hγ : MapsTo γ (uIcc l r) U)
    (hder : ∀ᵐ y ∂volume,
      y ∈ uIcc l r → HasDerivAt γ (v y) y)
    (hre : AbsolutelyContinuousOnInterval
      (fun y => (P (γ y)).re) l r)
    (him : AbsolutelyContinuousOnInterval
      (fun y => (P (γ y)).im) l r)
    (hI : IntervalIntegrable
      (fun y => G (γ y)*v y) volume l r) :
    (∫ y in l..r, G (γ y)*v y) =
      P (γ r)-P (γ l) := by

  apply complex_interval_FTC_ae
    (f := fun y => P (γ y))
    hre him ?_ hI

  filter_upwards [hder] with y hy hmem

  exact (hP _ (hγ hmem)).comp
    (h := γ) y (hy hmem)

end
end Nuttall.DeficitII
