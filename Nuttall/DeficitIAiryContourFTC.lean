import Nuttall.DeficitIAiryConnector
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Contour

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- Complex FTC on an arbitrary affine segment.
The interval integral carries the orientation. -/
theorem airy_affine_integral_eq_primitive_sub
    (F P : ℂ → ℂ)
    (hF : Continuous F)
    (hP : ∀ z : ℂ, HasDerivAt P (F z) z)
    (p d : ℂ)
    (s t : ℝ) :
    d * (∫ x : ℝ in s..t,
      F (p + (x : ℂ) * d)) =
      P (p + (t : ℂ) * d) -
        P (p + (s : ℂ) * d) := by

  have hcAff :
      Continuous (fun x : ℝ =>
        p + (x : ℂ) * d) := by
    fun_prop

  have hc :
      Continuous (fun x : ℝ =>
        d * F (p + (x : ℂ) * d)) :=
    continuous_const.mul (hF.comp hcAff)

  have hd (x : ℝ) :
      HasDerivAt
        (fun y : ℝ => P (p + (y : ℂ) * d))
        (d * F (p + (x : ℂ) * d)) x := by

    -- First differentiate the affine map over ℂ.
    have hl :
        HasDerivAt
          (fun z : ℂ => p + z * d)
          d (x : ℂ) := by
      simpa only [id_eq, one_mul] using (((hasDerivAt_id (x : ℂ)).mul_const d).const_add p)

    -- Complex chain rule.
    have H :
        HasDerivAt
          (fun z : ℂ => P (p + z * d))
          (F (p + (x : ℂ) * d) * d)
          (x : ℂ) :=
      (hP (p + (x : ℂ) * d)).comp (x : ℂ) hl

    -- Restrict the parameter to ℝ.
    have HR := H.comp_ofReal

    rw [mul_comm (F (p + (x : ℂ) * d)) d] at HR

    exact HR

  rw [← intervalIntegral.integral_const_mul]

  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x)
    (hc.intervalIntegrable s t)

/-- The Airy contour kernel is entire.
No restriction on k is needed for finite contours. -/
theorem airy_contour_kernel_differentiable
    (k : ℕ) :
    Differentiable ℂ (Connector.kernel k) := by
  unfold Connector.kernel
  fun_prop

/-- Both ray directions in the manuscript. -/
def rayDir (sgn : ℝ) : ℂ :=
  (1 + ((sgn * Real.sqrt 3 : ℝ) : ℂ) *
    Complex.I) / 2

def height (R : ℝ) : ℝ :=
  Real.sqrt 3 * R

/-- Truncated vertical contour, oriented upwards. -/
def vertical (k : ℕ) (a R : ℝ) : ℂ :=
  Complex.I *
    (∫ t : ℝ in -(height R)..height R,
      Connector.kernel k (Connector.point a t))

/-- Both ray pieces are defined outward from zero.
The lower piece will subsequently be subtracted. -/
def rayPiece (k : ℕ) (sgn R : ℝ) : ℂ :=
  rayDir sgn *
    (∫ r : ℝ in 0..(2 * R),
      Connector.kernel k ((r : ℂ) * rayDir sgn))

/-- Exact agreement between ray and connector endpoints. -/
theorem rayDir_endpoint
    (sgn R : ℝ) :
    ((2 * R : ℝ) : ℂ) * rayDir sgn =
      Connector.point R (sgn * height R) := by

  simp only [rayDir, height, Connector.point,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

  ring

private theorem vertical_eq_primitive
    (k : ℕ) (a R : ℝ)
    (P : ℂ → ℂ)
    (hc : Continuous (Connector.kernel k))
    (hP : ∀ z : ℂ,
      HasDerivAt P (Connector.kernel k z) z) :
    vertical k a R =
      P (Connector.point a (height R)) -
        P (Connector.point a (-(height R))) := by

  simpa only [vertical, Connector.point] using
    (airy_affine_integral_eq_primitive_sub
      (Connector.kernel k) P hc hP
      (a : ℂ) Complex.I
      (-(height R)) (height R))

private theorem edge_eq_primitive
    (k : ℕ) (a R h : ℝ)
    (P : ℂ → ℂ)
    (hc : Continuous (Connector.kernel k))
    (hP : ∀ z : ℂ,
      HasDerivAt P (Connector.kernel k z) z) :
    Connector.edge k a R h =
      P (Connector.point R h) -
        P (Connector.point a h) := by

  simpa only [Connector.edge, Connector.point,
    mul_one, one_mul, add_comm] using
    (airy_affine_integral_eq_primitive_sub
      (Connector.kernel k) P hc hP
      ((h : ℂ) * Complex.I) 1 a R)

private theorem rayPiece_eq_primitive
    (k : ℕ) (sgn R : ℝ)
    (P : ℂ → ℂ)
    (hc : Continuous (Connector.kernel k))
    (hP : ∀ z : ℂ,
      HasDerivAt P (Connector.kernel k z) z) :
    rayPiece k sgn R =
      P (Connector.point R (sgn * height R)) -
        P 0 := by

  simpa only [rayPiece, zero_add,
    Complex.ofReal_zero, zero_mul,
    rayDir_endpoint] using
    (airy_affine_integral_eq_primitive_sub
      (Connector.kernel k) P hc hP
      0 (rayDir sgn) 0 (2 * R))

/-- The five-segment identity.

All signs are fixed by the orientations:
vertical upwards, both radial pieces outwards,
both connectors from a to R.

No limiting or integrability assumptions occur. -/
theorem airy_finite_contour_identity
    (k : ℕ) (a R : ℝ) :
    vertical k a R =
      rayPiece k 1 R - rayPiece k (-1) R +
        Connector.edge k a R (-(height R)) -
        Connector.edge k a R (height R) := by

  have hd := airy_contour_kernel_differentiable k

  have hc : Continuous (Connector.kernel k) :=
    hd.continuous

  -- Obtain one global primitive for the entire kernel.
  obtain ⟨P, hP₀⟩ := hd.isExactOn_univ

  have hP (z : ℂ) :
      HasDerivAt P (Connector.kernel k z) z :=
    hP₀ z (Set.mem_univ z)

  -- Replace every segment by its endpoint difference.
  rw [vertical_eq_primitive k a R P hc hP,
    rayPiece_eq_primitive k 1 R P hc hP,
    rayPiece_eq_primitive k (-1) R P hc hP,
    edge_eq_primitive k a R (-(height R)) P hc hP,
    edge_eq_primitive k a R (height R) P hc hP]

  -- Pure telescoping, with no analytic estimates.
  simp only [one_mul, neg_one_mul] <;> ring

end

end Nuttall.DeficitI.Airy.Contour

#print axioms Nuttall.DeficitI.Airy.Contour.airy_affine_integral_eq_primitive_sub
#print axioms Nuttall.DeficitI.Airy.Contour.airy_contour_kernel_differentiable
#print axioms Nuttall.DeficitI.Airy.Contour.rayDir_endpoint
#print axioms Nuttall.DeficitI.Airy.Contour.airy_finite_contour_identity
