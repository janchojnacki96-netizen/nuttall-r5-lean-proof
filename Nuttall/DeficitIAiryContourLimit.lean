import Nuttall.DeficitIAiryContourFTC
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitI.Airy.Contour

open Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

/-- Infinite contour deformation from explicit
absolute-integrability hypotheses.

The vanishing of the connectors is supplied by
the previously verified Connector module. -/
theorem airy_contour_limit_of_integrable
    (k : ℕ) (hk : k ≤ 1)
    (a : ℝ) (ha : 0 < a)

    (hV : Integrable
      (fun t : ℝ =>
        Connector.kernel k (Connector.point a t)))

    (hPlus : IntegrableOn
      (fun r : ℝ =>
        Connector.kernel k ((r : ℂ) * rayDir 1))
      (Ioi 0))

    (hMinus : IntegrableOn
      (fun r : ℝ =>
        Connector.kernel k ((r : ℂ) * rayDir (-1)))
      (Ioi 0)) :

    Complex.I *
      (∫ t : ℝ,
        Connector.kernel k (Connector.point a t)) =

      rayDir 1 *
        (∫ r : ℝ in Ioi 0,
          Connector.kernel k ((r : ℂ) * rayDir 1)) -

      rayDir (-1) *
        (∫ r : ℝ in Ioi 0,
          Connector.kernel k ((r : ℂ) * rayDir (-1))) := by

  have hH : Tendsto height atTop atTop := by
    unfold height
    exact Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num)) tendsto_id

  have h2 : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id

  -- Convergence of the vertical piece.
  have hVert :
      Tendsto (vertical k a) atTop
        (𝓝 (Complex.I *
          (∫ t : ℝ,
            Connector.kernel k
              (Connector.point a t)))) := by

    unfold vertical

    exact
      (intervalIntegral_tendsto_integral
        hV
        (tendsto_neg_atTop_atBot.comp hH)
        hH).const_mul Complex.I

  -- Convergence of either radial piece.
  have hRay (sgn : ℝ)
      (hi : IntegrableOn
        (fun r : ℝ =>
          Connector.kernel k ((r : ℂ) * rayDir sgn))
        (Ioi 0)) :
      Tendsto (rayPiece k sgn) atTop
        (𝓝 (rayDir sgn *
          (∫ r : ℝ in Ioi 0,
            Connector.kernel k
              ((r : ℂ) * rayDir sgn)))) := by

    unfold rayPiece

    exact
      (intervalIntegral_tendsto_integral_Ioi
        0 hi h2).const_mul (rayDir sgn)

  -- Reuse the two previously verified limits.
  have hEplus :
      Tendsto
        (fun R : ℝ =>
          Connector.edge k a R (height R))
        atTop (𝓝 0) := by

    simpa only [height, one_mul] using
      Connector.ray_connector_tendsto_zero
        k hk a ha 1 (by norm_num)

  have hEminus :
      Tendsto
        (fun R : ℝ =>
          Connector.edge k a R (-(height R)))
        atTop (𝓝 0) := by

    simpa only [height, neg_one_mul, neg_mul, one_mul] using
      Connector.ray_connector_tendsto_zero
        k hk a ha (-1) (by norm_num)

  -- Take limits on the right-hand side.
  have hRight :
      Tendsto
        (fun R : ℝ =>
          rayPiece k 1 R - rayPiece k (-1) R +
            Connector.edge k a R (-(height R)) -
            Connector.edge k a R (height R))
        atTop
        (𝓝 (
          rayDir 1 *
            (∫ r : ℝ in Ioi 0,
              Connector.kernel k
                ((r : ℂ) * rayDir 1)) -
          rayDir (-1) *
            (∫ r : ℝ in Ioi 0,
              Connector.kernel k
                ((r : ℂ) * rayDir (-1))))) := by

    simpa only [add_zero, sub_zero] using
      (((hRay 1 hPlus).sub
        (hRay (-1) hMinus)).add hEminus).sub hEplus

  -- Both limits concern exactly the same function.
  have heq :
      vertical k a =
        fun R : ℝ =>
          rayPiece k 1 R - rayPiece k (-1) R +
            Connector.edge k a R (-(height R)) -
            Connector.edge k a R (height R) :=
    funext (airy_finite_contour_identity k a)

  rw [← heq] at hRight

  exact tendsto_nhds_unique hVert hRight

end

end Nuttall.DeficitI.Airy.Contour

#print axioms Nuttall.DeficitI.Airy.Contour.airy_contour_limit_of_integrable
