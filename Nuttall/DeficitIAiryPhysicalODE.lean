import Nuttall.DeficitIAiryPhysical
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitI.Airy

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

def physicalSecondKernel (z : ℂ) (t : ℝ) : ℂ :=
  (Majorant.line 1 t)^2 * Majorant.kernel z 1 t

def AiVerticalSecond (z : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ, physicalSecondKernel z t)

private theorem ode_first_continuous (z : ℂ) :
    Continuous (physicalFirstKernel z) := by
  unfold physicalFirstKernel
    Majorant.kernel Majorant.phase Majorant.line
  fun_prop

private theorem ode_second_continuous (z : ℂ) :
    Continuous (physicalSecondKernel z) := by
  unfold physicalSecondKernel
    Majorant.kernel Majorant.phase Majorant.line
  fun_prop

/-- The existing disk majorant also controls
the second parameter derivative. -/
theorem physical_second_kernel_bound
    (z : ℂ) (L t : ℝ) (hz : ‖z‖ ≤ L) :
    ‖physicalSecondKernel z t‖ ≤
      physicalDiskMajorant L t := by

  have hn :
      ‖Majorant.line 1 t‖^2 =
        (1 : ℝ)^2 + t^2 := by
    simpa only [Majorant.line, Connector.point] using
      Connector.point_norm_sq 1 t

  have hw : ‖Majorant.line 1 t‖^2 ≤ 2 + t^2 := by
    rw [hn]
    linarith

  unfold physicalSecondKernel physicalDiskMajorant
  rw [norm_mul, norm_pow]

  exact mul_le_mul hw
    (Majorant.kernel_bound
      z 1 1 L 1 t
      (by norm_num) le_rfl le_rfl hz)
    (norm_nonneg _)
    (by positivity)

/-- Pointwise second derivative in the complex
Airy parameter. The two minus signs cancel. -/
private theorem physical_first_hasDerivAt_z
    (z : ℂ) (t : ℝ) :
    HasDerivAt
      (fun x : ℂ => physicalFirstKernel x t)
      (physicalSecondKernel z t) z := by

  let w : ℂ := Majorant.line 1 t
  let c : ℂ := ((1 / 3 : ℝ) : ℂ) * w^3

  have hl :
      HasDerivAt (fun x : ℂ => x * w) w z :=
    hasDerivAt_mul_const w

  have hp :
      HasDerivAt (fun x : ℂ => c - x*w) (-w) z :=
    hl.const_sub c

  have H := hp.cexp.const_mul (-w)

  have hv :
      -w * (Complex.exp (c - z*w) * (-w)) =
        w^2 * Complex.exp (c - z*w) := by
    ring

  rw [hv] at H

  exact H

/-- Second differentiation and integrability of
the second kernel from one application of DCT. -/
private theorem physical_second_derivative_aux (z : ℂ) :
    Integrable (physicalSecondKernel z) ∧
      HasDerivAt AiVerticalFirst
        (AiVerticalSecond z) z := by

  have hInt : Integrable (physicalFirstKernel z) :=
    (physical_disk_majorant_integrable ‖z‖).mono'
      (ode_first_continuous z).aestronglyMeasurable
      (Eventually.of_forall fun t =>
        physical_first_kernel_bound z ‖z‖ t le_rfl)

  have hball (x : ℂ)
      (hx : x ∈ Metric.ball z 1) :
      ‖x‖ ≤ ‖z‖ + 1 := by

    have hx' : ‖x-z‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx

    calc
      ‖x‖ = ‖x-z+z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by linarith

  have H :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := physicalFirstKernel)
      (F' := physicalSecondKernel)
      (μ := (volume : Measure ℝ))
      (s := Metric.ball z 1)
      (x₀ := z)
      (bound := physicalDiskMajorant (‖z‖ + 1))

      (Metric.ball_mem_nhds z
        (by norm_num : (0 : ℝ) < 1))

      (Eventually.of_forall fun x =>
        (ode_first_continuous x).aestronglyMeasurable)

      hInt

      (ode_second_continuous z).aestronglyMeasurable

      (Eventually.of_forall fun t x hx =>
        physical_second_kernel_bound
          x (‖z‖ + 1) t (hball x hx))

      (physical_disk_majorant_integrable (‖z‖ + 1))

      (Eventually.of_forall fun t x _ =>
        physical_first_hasDerivAt_z x t)

  refine ⟨H.1, ?_⟩

  unfold AiVerticalFirst AiVerticalSecond
  exact H.2.const_mul _

theorem physical_second_kernel_integrable (z : ℂ) :
    Integrable (physicalSecondKernel z) :=
  (physical_second_derivative_aux z).1

theorem airy_vertical_first_hasDerivAt (z : ℂ) :
    HasDerivAt AiVerticalFirst
      (AiVerticalSecond z) z :=
  (physical_second_derivative_aux z).2

theorem AiVertical_second_deriv (z : ℂ) :
    deriv (deriv AiVertical) z =
      AiVerticalSecond z := by

  have hf : deriv AiVertical = AiVerticalFirst :=
    funext AiVertical_deriv

  rw [hf]
  exact (airy_vertical_first_hasDerivAt z).deriv

/-- Derivative along the real integration parameter,
rather than the complex Airy parameter. -/
def physicalTangentKernel (z : ℂ) (t : ℝ) : ℂ :=
  Complex.I *
    (physicalSecondKernel z t -
      z * Majorant.kernel z 1 t)

theorem physical_kernel_hasDerivAt_t
    (z : ℂ) (t : ℝ) :
    HasDerivAt (Majorant.kernel z 1)
      (physicalTangentKernel z t) t := by

  -- Differentiate first over ℂ, then restrict to ℝ.
  let w : ℂ → ℂ :=
    fun x => ((1 : ℝ) : ℂ) + x * Complex.I

  let c : ℂ := ((1 / 3 : ℝ) : ℂ)

  have hw : HasDerivAt w Complex.I (t : ℂ) := by
    simpa only [w, id_eq, one_mul] using
      (((hasDerivAt_id (t : ℂ)).mul_const
        Complex.I).const_add ((1 : ℝ) : ℂ))

  have h3 :
      HasDerivAt (fun x : ℂ => (w x)^3)
        ((3 : ℂ) * (w (t : ℂ))^2 * Complex.I)
        (t : ℂ) := by
    change HasDerivAt (w ^ 3) _ _
    simpa using hw.pow 3

  have hc : c * 3 = 1 := by
    dsimp [c]
    norm_num

  have hp :
      HasDerivAt
        (fun x : ℂ => c * (w x)^3 - z*w x)
        (c * ((3 : ℂ) * (w (t : ℂ))^2 *
          Complex.I) - z*Complex.I)
        (t : ℂ) :=
    (h3.const_mul c).sub (hw.const_mul z)

  have hv :
      c * ((3 : ℂ) * (w (t : ℂ))^2 *
        Complex.I) - z*Complex.I =
      Complex.I * ((w (t : ℂ))^2-z) := by
    calc
      _ = (c * 3) * (w (t : ℂ))^2 *
            Complex.I - z*Complex.I := by ring
      _ = _ := by rw [hc]; ring

  rw [hv] at hp

  have H :
      HasDerivAt (Majorant.kernel z 1)
        (Majorant.kernel z 1 t *
          (Complex.I * ((Majorant.line 1 t)^2-z)))
        t :=
    hp.cexp.comp_ofReal

  have heq :
      Majorant.kernel z 1 t *
        (Complex.I * ((Majorant.line 1 t)^2-z)) =
      physicalTangentKernel z t := by
    unfold physicalTangentKernel physicalSecondKernel
    ring

  rw [heq] at H
  exact H

theorem physical_tangent_integrable (z : ℂ) :
    Integrable (physicalTangentKernel z) := by

  unfold physicalTangentKernel

  exact
    ((physical_second_kernel_integrable z).sub
      ((airy_vertical_integrable z).const_mul z)).const_mul Complex.I

/-- Exact vanishing at both ends of the vertical line. -/
theorem physical_kernel_boundary_limits (z : ℂ) :
    Tendsto (Majorant.kernel z 1) atBot (𝓝 0) ∧
      Tendsto (Majorant.kernel z 1) atTop (𝓝 0) := by

  have h0 := airy_vertical_integrable z
  have hD := physical_tangent_integrable z

  constructor

  · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
      (a := 0)
      (fun t _ => physical_kernel_hasDerivAt_t z t)
      hD.integrableOn h0.integrableOn

  · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (a := 0)
      (fun t _ => physical_kernel_hasDerivAt_t z t)
      hD.integrableOn h0.integrableOn

/-- Whole-line FTC, with both boundary values
established and the orientation unchanged. -/
theorem physical_second_moment_eq (z : ℂ) :
    (∫ t : ℝ, physicalSecondKernel z t) =
      z * (∫ t : ℝ, Majorant.kernel z 1 t) := by

  have h0 := airy_vertical_integrable z
  have h2 := physical_second_kernel_integrable z

  have hz0 :
      Integrable (fun t : ℝ =>
        z * Majorant.kernel z 1 t) :=
    h0.const_mul z

  obtain ⟨hb, ht⟩ :=
    physical_kernel_boundary_limits z

  have H :
      (∫ t : ℝ, physicalTangentKernel z t) = 0 := by
    simpa only [sub_self] using
      integral_of_hasDerivAt_of_tendsto
        (physical_kernel_hasDerivAt_t z)
        (physical_tangent_integrable z)
        hb ht

  change
    (∫ t : ℝ,
      Complex.I *
        (physicalSecondKernel z t -
          z * Majorant.kernel z 1 t)) = 0 at H

  rw [integral_const_mul,
    integral_sub h2 hz0,
    integral_const_mul] at H

  exact sub_eq_zero.mp
    ((mul_eq_zero.mp H).resolve_left Complex.I_ne_zero)

/-- The physical Airy function solves the Airy ODE.
No initial-value or contour assumption is required. -/
theorem AiVertical_ode (z : ℂ) :
    deriv (deriv AiVertical) z =
      z * AiVertical z := by

  rw [AiVertical_second_deriv z]

  unfold AiVerticalSecond AiVertical

  rw [physical_second_moment_eq z]

  ring

end

end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.airy_vertical_first_hasDerivAt
#print axioms Nuttall.DeficitI.Airy.AiVertical_second_deriv
#print axioms Nuttall.DeficitI.Airy.physical_kernel_boundary_limits
#print axioms Nuttall.DeficitI.Airy.physical_second_moment_eq
#print axioms Nuttall.DeficitI.Airy.AiVertical_ode
