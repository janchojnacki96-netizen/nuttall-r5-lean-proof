import Nuttall.DeficitIIShiftedExteriorDecay
import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIIFirstModeRawTails
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

def c37FarSet (b : ℝ) : Set ℝ :=
  {y | b+1 ≤ |y|}

def c37FarConstant (D : ℝ) : ℝ :=
  1728*‖c12Normalizer‖*(D+2)^2

/-- Literal pointwise majorant on both
far wings. Uses C36 and C29 directly. -/
theorem c37_far_density_cap
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar c D V : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hbudget : 384*|S.a| ≤ e)

    (hD : 0 ≤ D)
    (hV1 : 1 ≤ V)
    (hV : 38400*D ≤ V)
    (hsmall : 38400*D*e^2 ≤ 1)
    (hVsmall : V*e^2 ≤ 1)

    (hxstar : c*e^3 ≤ xstar)
    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    (hlarge : 32 ≤ 4*(q:ℝ)*c*e^4)
    (hqe : 7680 ≤ (q:ℝ)*e)

    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hL : χ (-S.b) = S.a)
    (hRχ : χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y) :

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    ∀ y ∈ c37FarSet S.b,

      ‖ν y‖ ≤

        c37FarConstant D *
        Real.exp (-(q:ℝ)*e/1920) *
        (1+y^2)⁻¹ := by

  intro ν y hy

  change S.b+1 ≤ |y| at hy

  obtain ⟨ha,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  let t := |y|-S.b

  have ht1 : 1 ≤ t := by
    unfold t
    linarith only [hy]

  have ht : 0 < t := by linarith

  have hy1 : 1 ≤ |y| := by
    linarith only [hy,S.b_pos]

  have hyb : S.b < |y| := by
    linarith only [hy]

  have hxs : 0 ≤ xstar :=
    (show 0 ≤ c*e^3 by positivity).trans
      hxstar

  have hΔ : S.a ≤ xstar := by
    linarith only [hgap,pow_nonneg he.le 6]

  -- Actual vertical part of correctionPoint.
  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hL]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hRχ]

  have hpt :=
    correctionPoint_eq_vertical_outside
      S.b_pos.le hlo hhi hyb

  have hτ :=
    c14_exterior_deriv_zero
      S.b_pos.le hlo hhi hyb

  let w := cartPoint xstar y

  let φ :=
    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e χ

  -- Both signs, on the same literal contour.
  have hbt : S.b+t = |y| := by
    unfold t
    ring

  have hSign :
      ∃ σ : ℝ,
        (σ = 1 ∨ σ = -1) ∧
        σ*(S.b+t) = y := by

    by_cases H : 0 ≤ y

    · exact ⟨1,Or.inl rfl,
        by simp [hbt,abs_of_nonneg H]⟩

    · exact ⟨-1,Or.inr rfl,
        by simp [hbt,
          abs_of_nonpos (le_of_not_ge H)]⟩

  obtain ⟨σ,hσ,hσy⟩ := hSign

  have hRay :
      exteriorPhaseRayPoint
        xstar S.b σ t = w := by

    apply Complex.ext <;>
      simp [exteriorPhaseRayPoint,w,
        Complex.mul_re,Complex.mul_im,hσy]

  -- C36 on the actual shifted vertical.
  have hDecay :
      (c13Action e φ w).re ≤ -(e/960)*t := by

    have H :=
      (c36_physical_shifted_decay
        S χ xstar D V
        he he1 hbudget
        hD hV1 hV hsmall
        hxs hΔ hmove
        hχc hL hRχ hχ
        hσ (hVsmall.trans ht1)).2

    have hp : t ≤ t^(3/2:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le
          ht1 (by norm_num : (1:ℝ) ≤ 3/2)

    rw [min_eq_right hp,hRay] at H
    exact H

  -- Uniform polynomial prefactor.
  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  have hxsHi : xstar ≤ D+1 := by
    have H :=
      mul_le_of_le_one_right hD he3
    linarith only [hmove,H,(abs_le.mp ha).2]

  let H := (D+2)*|y|

  have hH1 : 1 ≤ H := by
    unfold H
    have E :=
      mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ D+2 by linarith)
        (abs_nonneg y)
    linarith only [E,hy1]

  have hW : ‖w‖ ≤ H := by

    have E :=
      c23_cart_distance 0 xstar y 0

    simp only [
      show cartPoint 0 0 = 0 by simp [cartPoint],
      sub_zero,abs_of_nonneg hxs] at E

    change ‖cartPoint xstar y‖ ≤ H

    refine E.trans ?_

    unfold H

    nlinarith only [
      hxsHi,hy1,
      mul_nonneg
        (show 0 ≤ D+1 by linarith)
        (sub_nonneg.mpr hy1)]

  have hAmp :=
    c29_amplitude_cap
      hq he hc hxstar
      (show xstar ≤ w.re by simp [w])
      hW hlarge

  have hPow :
      H^(7/4:ℝ) ≤ H^2 := by

    rw [← Real.rpow_two]

    exact Real.rpow_le_rpow_of_exponent_le
      hH1 (by norm_num)

  let K := 36*‖c12Normalizer‖*(D+2)^2

  have hK : 0 ≤ K := by
    unfold K
    positivity

  have hAmpK :
      ‖c12Normalizer‖ *
        ‖c13Amplitude q e w 0‖ ≤ K*|y|^2 := by

    calc
      _ ≤ ‖c12Normalizer‖*
          (36*H^(7/4:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hAmp (norm_nonneg _)

      _ ≤ ‖c12Normalizer‖*(36*H^2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            hPow (by norm_num))
          (norm_nonneg _)

      _ = _ := by unfold K H; ring

  -- Exact literal density norm; tangent = I.
  have hNorm :
      ‖ν y‖ =
        (‖c12Normalizer‖*
          ‖c13Amplitude q e w 0‖) *
          Real.exp
            ((q:ℝ)*(c13Action e φ w).re) := by

    unfold ν

    rw [c29_density_norm,hpt,hτ]

    simp only [
      Complex.ofReal_zero,zero_add,
      Complex.norm_I,one_mul]

    rfl

  have hYt : |y| ≤ 4*t := by
    linarith only [hb3,ht1,hbt]

  have hLambda : 4 ≤ (q:ℝ)*e/1920 := by
    linarith only [hqe]

  have hExp :
      Real.exp
        ((q:ℝ)*(c13Action e φ w).re) ≤

      Real.exp (-(q:ℝ)*e/1920) *
        Real.exp (-|y|) := by

    rw [← Real.exp_add]

    apply Real.exp_le_exp.mpr

    have E₁ :=
      mul_le_mul_of_nonneg_left
        hDecay
        (show 0 ≤ (q:ℝ) by positivity)

    have E₂ :=
      mul_le_mul_of_nonneg_left
        ht1
        (show 0 ≤ (q:ℝ)*e/1920
          by linarith)

    have E₃ :=
      mul_le_mul_of_nonneg_right hLambda ht.le

    linarith only [E₁,E₂,E₃,hYt]

  -- Existing polynomial suppression.
  have hPoly :
      |y|^2*Real.exp (-|y|) ≤
        24/|y|^2 := by

    have E :=
      polynomial_exp_invSq
        (k := 1) (y := |y|)
        (by norm_num)
        (by linarith only [hy1])
        2

    norm_num [Nat.factorial] at E
    simpa only [sq_abs] using E

  have hySq : 1 ≤ y^2 := by
    have E :=
      pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 1)
        hy1 2
    simpa only [one_pow,sq_abs] using E

  have hInv :
      24/|y|^2 ≤ 48/(1+y^2) := by

    rw [sq_abs]

    apply
      (div_le_div_iff₀
        (show 0 < y^2 by linarith)
        (show 0 < 1+y^2 by positivity)).mpr

    linarith only [hySq]

  have hKe : 0 ≤
      K*Real.exp (-(q:ℝ)*e/1920) :=
    mul_nonneg hK (Real.exp_pos _).le

  calc
    ‖ν y‖ ≤
        (K*|y|^2) *
          (Real.exp (-(q:ℝ)*e/1920) *
            Real.exp (-|y|)) := by

      rw [hNorm]

      exact mul_le_mul hAmpK hExp
        (Real.exp_pos _).le
        (mul_nonneg hK (sq_nonneg _))

    _ =
        (K*Real.exp (-(q:ℝ)*e/1920)) *
          (|y|^2*Real.exp (-|y|)) := by ring

    _ ≤
        (K*Real.exp (-(q:ℝ)*e/1920)) *
          (24/|y|^2) :=
      mul_le_mul_of_nonneg_left hPoly hKe

    _ ≤
        (K*Real.exp (-(q:ℝ)*e/1920)) *
          (48/(1+y^2)) :=
      mul_le_mul_of_nonneg_left hInv hKe

    _ = _ := by
      unfold K c37FarConstant
      rw [div_eq_mul_inv]
      ring

/-- Integrate the actual far-wing majorant.

Only local measurability on c37FarSet is used.
The conclusion includes genuine integrability,
not merely a bound on a possibly undefined
Bochner integral. -/
theorem c37_far_mass_integrate
    (ν : ℝ → ℂ)
    (b C E : ℝ)
    (hC : 0 ≤ C)

    (hMeas :
      AEStronglyMeasurable ν
        (volume.restrict (c37FarSet b)))

    (hCap :
      ∀ y ∈ c37FarSet b,

        ‖ν y‖ ≤
          C*Real.exp (-E)*(1+y^2)⁻¹) :

    IntegrableOn ν (c37FarSet b) volume ∧

    c8AbsMass volume ν (c37FarSet b) ≤
      Real.pi*C*Real.exp (-E) := by

  let U := c37FarSet b

  let g (y : ℝ) :=
    C*Real.exp (-E)*(1+y^2)⁻¹

  have hU : MeasurableSet U := by
    unfold U c37FarSet
    exact
      (isClosed_le
        continuous_const continuous_abs).measurableSet

  have hg : Integrable g volume :=
    integrable_inv_one_add_sq.const_mul
      (C*Real.exp (-E))

  have hg₀ (y : ℝ) : 0 ≤ g y := by
    unfold g
    positivity

  have hAE :
      ∀ᵐ y ∂volume.restrict U,
        ‖ν y‖ ≤ g y :=
    (ae_restrict_iff' hU).2
      (Eventually.of_forall hCap)

  have hIg :
      Integrable g (volume.restrict U) :=
    hg.integrableOn

  have hI :
      Integrable ν (volume.restrict U) :=
    hIg.mono' hMeas hAE

  refine ⟨hI,?_⟩

  unfold c8AbsMass

  calc
    _ ≤ ∫ y in U, g y :=
      integral_mono_ae hI.norm hIg hAE

    _ ≤ ∫ y : ℝ, g y :=
      setIntegral_le_integral hg
        (Eventually.of_forall hg₀)

    _ = Real.pi*C*Real.exp (-E) := by
      unfold g
      rw [integral_const_mul,
        integral_univ_inv_one_add_sq]
      ring

end
end Nuttall.DeficitII
