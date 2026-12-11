import Nuttall.DeficitIActualCutCircleFiniteAngles

/-! Turn the verified common physical cut-contact radius into the
literal upper cut-finiteness premise consumed by actual Airy D7.
No conformal chart, Mellin tube, or contour is chosen here. -/
namespace Nuttall.DeficitI

open Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.TruncatedDeformation

set_option autoImplicit false

/-- One radius works for the given actual χ at all actual
parameters: the removed physical cut contact is its singleton,
not an assumed exceptional set. -/
theorem exists_actual_d7_upper_cut_finite (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ (p : PhaseParameterVector) (Xr : ℝ) (χ : ℝ→ℝ),
      p∈saddleParamDomain C E → RightAnchor C E Xr →
      χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr →
      ∀ ρ : ℝ, 0<ρ → ρ≤η →
        (curvedCut (p 1) χ ∩ {w : ℂ | ‖w-cartPoint (p 0) (p 1)‖=ρ}).Finite := by
  obtain ⟨η,hη,hContact⟩ := exists_actual_cut_circle_singleton C E hE
  refine ⟨η,hη,?_⟩
  intro p Xr χ hp hX hχ ρ hρ hr
  obtain ⟨w,hw⟩ := hContact p Xr hp hX true ρ hρ hr
  have hCenter : cauchyD8CircleCenter (p 0) (p 1)=cartPoint (p 0) (p 1) := by
    apply Complex.ext <;> simp [cauchyD8CircleCenter]
  have hEq : curvedCut (p 1) χ ∩ {w : ℂ | ‖w-cartPoint (p 0) (p 1)‖=ρ}={w} := by
    rw [hχ,←hCenter]
    exact hw
  rw [hEq]
  exact Set.finite_singleton w

#print axioms Nuttall.DeficitI.exists_actual_d7_upper_cut_finite

end Nuttall.DeficitI
