import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIISaddleLiteralPhaseMatch

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

/-- The derivative used by the local vertical Taylor estimate is the
already proved exterior derivative of the same calibrated literal phase. -/
theorem d87_literal_vertical_phase_rate
    {a b u h R lam e : ℝ} {χ : ℝ → ℝ}
    (hu : 0 < u) (hh : 0 < h) (hb : 0 < b) (hR : 0 < R)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hsolve : 2/R = 1+e*(Real.log u+1-(9/4-2*Real.log 2)))
    (hχc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a) (hRχ : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (w : ℂ) (hw : b < w.im) :
    HasDerivAt (c18LiteralPhi a b u h R lam e χ)
      (curvedRoot a b χ w * phaseM u h R e w) w := by
  have hw' : w ∈ c22Wing b 1 := by simpa [c22Wing] using hw
  exact c22_literal_wing_rate hu hh hb hR ha hb₂ hs hl hsolve
    (Or.inl rfl) hχc hL hRχ hχ w hw'

end Nuttall.DeficitII
