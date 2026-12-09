import Nuttall.MomentXiUpperZeroEnumeration
import Nuttall.MomentSectorZeroPair

namespace Nuttall

open Complex

/-- The inverse-square variable attached to an actual upper zeta zero tag. -/
noncomputable def riemannUpperTagVariable (p : RiemannUpperZeroTag) : ℂ :=
  sectorZeroVariable (p.val.1.re-1/2) p.val.1.im

theorem norm_riemannUpperTagVariable (p : RiemannUpperZeroTag) :
    ‖riemannUpperTagVariable p‖ = (riemannUpperTagRadius p ^ 2)⁻¹ := by
  rw [riemannUpperTagVariable,sectorZeroVariable,norm_neg,norm_inv,norm_pow,
    Complex.norm_eq_sqrt_sq_add_sq]
  rfl

#print axioms norm_riemannUpperTagVariable

end Nuttall
