import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Nuttall.DeficitICauchyLensCircleMeet
import Nuttall.DeficitILensEndpointJoins

/-!
The C and D model rays agree, and the first radius-ρ hit of the
actual image under the same D occurs strictly before the transition.
No phase, global contour, or additional inverse chart is introduced.
-/
namespace Nuttall.DeficitI.LensEndpointActualExit

open Complex Metric Set
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

set_option autoImplicit false

/-- Literal equality of the D ray coordinate and C's model ray. -/
theorem airyDirection_mul_eq_lensRay (upper : Bool) (t : ℝ) :
    cauchyAiryLensDirection upper * (t:ℂ)=lensRay upper t := by
  rw [cauchyAiryLensDirection_arg,lensRay,lensRayDir,lensRay_angle]
  simp [circleMap,mul_comm]

/-- Given the actual small inverse, the first endpoint-circle exit
lies on the model ray inside the inverse disk and strictly before the
transition starts. Uniqueness and both side inequalities are inherited
from the same physical D-ray, not from a different local chart. -/
theorem physical_lens_ray_first_exit
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (upper : Bool) (hdhi : 0<dhi) (hC : 2*dhi≤C₁)
    (hρ : 0<ρ) (hCut : C₁*ρ≤S) :
    ∃ rExit : ℝ, 0<rExit ∧ rExit<C₁*ρ ∧
      lensRay upper rExit∈closedBall (0:ℂ) S ∧
      D.Z (lensRay upper rExit)∈ball A r ∧
      ‖D.Z (lensRay upper rExit)-A‖=ρ ∧
      (∀ t∈Icc 0 S, t<rExit → ‖D.Z (lensRay upper t)-A‖<ρ) ∧
      (∀ t∈Icc 0 S, rExit<t → ρ<‖D.Z (lensRay upper t)-A‖) ∧
      (∀ t∈Icc 0 S, ‖D.Z (lensRay upper t)-A‖=ρ → t=rExit) := by
  let a := D.Z₁ 0
  let u := cauchyAiryLensDirection upper
  have hCpos : 0<C₁ := by linarith only [hdhi,hC]
  have hS : 0≤S := (mul_pos hCpos hρ).le.trans hCut
  have ha : 0<‖a‖ := (inv_pos.mpr hdhi).trans_le D.centerSpeedLower
  have ha₀ : a≠0 := norm_pos_iff.mp ha
  have hu : ‖u‖=1 := cauchyAiryLensDirection_unit upper
  have hCd : 2≤dhi⁻¹*C₁ := by
    have hh := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hdhi.le)
    have he : dhi⁻¹*(2*dhi)=2 := by field_simp [hdhi.ne'] <;> ring
    simpa only [he] using hh
  have hCa : 2≤‖a‖*C₁ :=
    hCd.trans (mul_le_mul_of_nonneg_right D.centerSpeedLower hCpos.le)
  have hBound : 1<(7/8:ℝ)*‖a*u‖*C₁ := by
    rw [norm_mul,hu,mul_one]
    nlinarith only [hCa]
  have Dair := cauchyLensRayData_of_chart hS ha₀ hu D.zero
    (fun w hw => (D.first w hw).1) D.relativeFirst
  obtain ⟨rExit,hp,hCut',_,_,hEq,hBefore,hAfter,hUnique⟩ :=
    Dair.first_exit hρ hCut hBound
  have hDir (t : ℝ) : u*(t:ℂ)=lensRay upper t :=
    airyDirection_mul_eq_lensRay upper t
  have hmodel : lensRay upper rExit∈closedBall (0:ℂ) S := by
    rw [←hDir,mem_closedBall,dist_zero_right,norm_mul,hu,one_mul,
      Complex.norm_of_nonneg hp.le]
    exact hCut'.le.trans hCut
  refine ⟨rExit,hp,hCut',hmodel,(D.right _ hmodel).1,?_,?_,?_,?_⟩
  · simpa only [hDir] using hEq
  · intro t ht ht'
    simpa only [hDir] using hBefore t ht ht'
  · intro t ht ht'
    simpa only [hDir] using hAfter t ht ht'
  · intro t ht he
    apply hUnique t ht
    simpa only [hDir] using he

end

#print axioms Nuttall.DeficitI.LensEndpointActualExit.airyDirection_mul_eq_lensRay
#print axioms Nuttall.DeficitI.LensEndpointActualExit.physical_lens_ray_first_exit

end Nuttall.DeficitI.LensEndpointActualExit
