import Nuttall.DeficitIAiryPhysicalODE
import Nuttall.DeficitIAiryPhysicalNormalization

namespace Nuttall.DeficitI.Airy

noncomputable section

def physicalAiryMatrix (z : ℂ) (s : Sector) : Mat :=
  sectorMatrix
    (airyColumn AiVertical 0 z)
    (airyColumn AiVertical 1 z)
    (airyColumn AiVertical 2 z) s

/-- Physical jump relations without hconn. -/
theorem physicalAiryMatrix_jump
    (z : ℂ) (r : Ray) :
    physicalAiryMatrix z r.plusSide =
      physicalAiryMatrix z r.minusSide * r.jump :=
  airy_jump_of_ode
    AiVertical AiVertical_entire AiVertical_ode z r

/-- Physical determinant without hdet. -/
theorem physicalAiryMatrix_det
    (z : ℂ) (s : Sector) :
    (physicalAiryMatrix z s).det = 1 :=
  airy_sector_det_of_initial_product
    AiVertical
    AiVertical_entire
    AiVertical_ode
    AiVertical_initial_product
    z s

end

end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_jump
#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_det
