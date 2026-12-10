import Nuttall.DeficitIAiryMajorant
import Nuttall.DeficitIAiryConnector
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

/-- Physical Airy function on the fixed line Re w = 1. -/
def AiVertical (z : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ, Majorant.kernel z 1 t)

/-- The candidate derivative integrand,
including the exact minus sign. -/
def physicalFirstKernel (z : ℂ) (t : ℝ) : ℂ :=
  -Majorant.line 1 t * Majorant.kernel z 1 t

def AiVerticalFirst (z : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ, physicalFirstKernel z t)

private theorem physical_kernel_continuous (z : ℂ) :
    Continuous (Majorant.kernel z 1) := by
  unfold Majorant.kernel Majorant.phase Majorant.line
  fun_prop

private theorem physical_first_continuous (z : ℂ) :
    Continuous (physicalFirstKernel z) := by
  unfold physicalFirstKernel
  unfold Majorant.kernel Majorant.phase Majorant.line
  fun_prop

theorem airy_vertical_integrable (z : ℂ) :
    Integrable (Majorant.kernel z 1) := by

  refine
    (Majorant.gaussian_integrable
      1 1 ‖z‖ (by norm_num)).mono'
      (physical_kernel_continuous z).aestronglyMeasurable
      ?_

  exact Eventually.of_forall fun t =>
    Majorant.kernel_bound
      z 1 1 ‖z‖ 1 t
      (by norm_num) le_rfl le_rfl le_rfl

/-- Common majorant on a bounded complex disk. -/
def physicalDiskMajorant (L t : ℝ) : ℝ :=
  (2 + t^2) * Majorant.gaussian 1 1 L t

theorem physical_disk_majorant_integrable (L : ℝ) :
    Integrable (physicalDiskMajorant L) := by

  have hb : (0 : ℝ) < 1 / 2 := by norm_num

  have h0 := integrable_exp_neg_mul_sq hb

  have h2 :
      Integrable (fun t : ℝ =>
        t^2 * Real.exp (-(1 / 2 : ℝ) * t^2)) := by
    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq
        hb (s := (2 : ℝ)) (by norm_num))

  have heq :
      physicalDiskMajorant L =
        fun t : ℝ =>
          Real.exp (Majorant.C 1 1 L) *
            (2 * Real.exp (-(1 / 2 : ℝ) * t^2) +
              t^2 * Real.exp (-(1 / 2 : ℝ) * t^2)) := by
    funext t
    unfold physicalDiskMajorant Majorant.gaussian
    ring

  rw [heq]

  exact
    ((h0.const_mul (2 : ℝ)).add h2).const_mul _

theorem physical_first_kernel_bound
    (z : ℂ) (L t : ℝ)
    (hz : ‖z‖ ≤ L) :
    ‖physicalFirstKernel z t‖ ≤
      physicalDiskMajorant L t := by

  have hn :
      ‖Majorant.line 1 t‖^2 = (1 : ℝ)^2 + t^2 := by
    simpa only [Majorant.line, Connector.point] using
      Connector.point_norm_sq 1 t

  have hw :
      ‖Majorant.line 1 t‖ ≤ 2 + t^2 := by
    nlinarith only [
      hn,
      sq_nonneg (‖Majorant.line 1 t‖ - 1 / 2)]

  unfold physicalFirstKernel physicalDiskMajorant

  rw [norm_mul, norm_neg]

  exact mul_le_mul hw
    (Majorant.kernel_bound
      z 1 1 L 1 t
      (by norm_num) le_rfl le_rfl hz)
    (norm_nonneg _)
    (by positivity)

/-- Pointwise complex derivative of the integrand. -/
private theorem physical_kernel_hasDerivAt
    (z : ℂ) (t : ℝ) :
    HasDerivAt
      (fun x : ℂ => Majorant.kernel x 1 t)
      (physicalFirstKernel z t) z := by

  let w : ℂ := Majorant.line 1 t

  have hl :
      HasDerivAt (fun x : ℂ => x * w) w z :=
    hasDerivAt_mul_const w

  have hc :
      HasDerivAt
        (fun _ : ℂ => ((1 / 3 : ℝ) : ℂ) * w^3)
        0 z :=
    hasDerivAt_const z _

  have hp :
      HasDerivAt
        (fun x : ℂ =>
          ((1 / 3 : ℝ) : ℂ) * w^3 - x*w)
        (-w) z := by
    exact hl.const_sub _

  change HasDerivAt
    (fun x : ℂ =>
      Complex.exp
        (((1 / 3 : ℝ) : ℂ) * w^3 - x*w))
    (-w * Complex.exp
      (((1 / 3 : ℝ) : ℂ) * w^3 - z*w)) z

  simpa only [mul_comm] using hp.cexp

/-- Differentiation under the physical vertical integral.
No additional analytical assumptions. -/
theorem airy_vertical_hasDerivAt (z : ℂ) :
    HasDerivAt AiVertical (AiVerticalFirst z) z := by

  have hball (x : ℂ)
      (hx : x ∈ Metric.ball z 1) :
      ‖x‖ ≤ ‖z‖ + 1 := by

    have hx' : ‖x - z‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx

    calc
      ‖x‖ = ‖x - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by linarith

  have H :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le

      (F := fun x : ℂ => Majorant.kernel x 1)
      (F' := physicalFirstKernel)
      (μ := (volume : Measure ℝ))
      (s := Metric.ball z 1)
      (x₀ := z)
      (bound := physicalDiskMajorant (‖z‖ + 1))

      (Metric.ball_mem_nhds z
        (by norm_num : (0 : ℝ) < 1))

      (Eventually.of_forall fun x =>
        (physical_kernel_continuous x).aestronglyMeasurable)

      (airy_vertical_integrable z)

      (physical_first_continuous z).aestronglyMeasurable

      (Eventually.of_forall fun t x hx =>
        physical_first_kernel_bound
          x (‖z‖ + 1) t (hball x hx))

      (physical_disk_majorant_integrable (‖z‖ + 1))

      (Eventually.of_forall fun t x _ =>
        physical_kernel_hasDerivAt x t)

  unfold AiVertical AiVerticalFirst

  exact H.2.const_mul _

theorem AiVertical_deriv (z : ℂ) :
    deriv AiVertical z = AiVerticalFirst z :=
  (airy_vertical_hasDerivAt z).deriv

/-- The physical Airy function is entire. -/
theorem AiVertical_entire :
    Differentiable ℂ AiVertical :=
  fun z => (airy_vertical_hasDerivAt z).differentiableAt

end

end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.airy_vertical_integrable
#print axioms Nuttall.DeficitI.Airy.physical_disk_majorant_integrable
#print axioms Nuttall.DeficitI.Airy.airy_vertical_hasDerivAt
#print axioms Nuttall.DeficitI.Airy.AiVertical_entire
