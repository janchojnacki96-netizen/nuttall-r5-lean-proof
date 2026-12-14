import Nuttall.DeficitIINearRingHessian
import Nuttall.DeficitIISaddleWindowRootPositive
import Nuttall.DeficitIISaddleTransitionDensity

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

/-- Literal C13 action in the regular complex vertical coordinate.
The coefficient subtracted from the base phase is the actual second-mode
coefficient, while the sheet is identified by the physical lift receipt. -/
theorem d76_literal_vertical_action_hasDerivAt
    {e lam r : ℝ} (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ) (α z t : ℂ)
    (disk : C18Disk S.a S.b S.u S.h S.R lam e r α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (ht : t ∈ ball (z^2) (‖z‖^2/2))
    (hsmall : t ∈ ball (0:ℂ) r)
    (hx : S.a < (cartPoint S.a S.b + I*t).re)
    (hy : S.b < (cartPoint S.a S.b + I*t).im)
    (hRate : ∀ w : ℂ, S.b < w.im →
      HasDerivAt (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (curvedRoot S.a S.b χ w * phaseM S.u S.h S.R e w) w) :
    HasDerivAt
      (fun v : ℂ => c13Action e (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (cartPoint S.a S.b + I*v))
      (I * tempoSaddleWindowRate (tempoSaddleH S.a S.b S.u S.h S.R e)
        z ((2*Real.log 2*e : ℝ) : ℂ) t) t := by
  let W := fun v : ℂ => cartPoint S.a S.b + I*v
  let v := tempoSaddleWindowRoot z t
  let H := tempoSaddleH S.a S.b S.u S.h S.R e
  have hz : z ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hzre
    exact (lt_irrefl _) hzre
  have hv : 0 < v.re := d75_window_root_positive hzre hsector ht
  have hvs : v^2 = t := (tempoSaddleWindowRoot_data hz ht).2
  have hLocal : c18LocalT S.a S.b (W t) = t := by
    unfold c18LocalT W
    rw [show cartPoint S.a S.b + I*t - cartPoint S.a S.b = I*t by ring,
      ← mul_assoc, show -I*I = 1 by rw [neg_mul, ← pow_two, I_sq, neg_neg],
      one_mul]
  have hSec : |(c18Factor S.b (c18LocalT S.a S.b (W t))).im| <
      (c18Factor S.b (c18LocalT S.a S.b (W t))).re := by
    rw [hLocal]
    exact disk.factor_sector _ hsmall
  obtain ⟨hlSq, hlRe, _, _, _, hRoot⟩ :=
    c18_actual_lift_receipt S.a S.b χ (W t) S.b_pos hx hy.le hSec
  have hLift : c18ActualLift S.a S.b χ (W t) = v :=
    c12_positive_square_unique _ _ hlRe hv (hlSq.trans (hLocal.trans hvs.symm))
  rw [hLift] at hRoot
  have hFactor : curvedRoot S.a S.b χ (W t) *
      phaseM S.u S.h S.R e (W t) = v * H t := by
    rw [← hRoot]
    unfold c18T H tempoSaddleH W c18Factor cartPoint
    rw [hvs]
    ring
  have hW : HasDerivAt W I t := by
    simpa [W] using (((hasDerivAt_id' t).const_mul I).const_add (cartPoint S.a S.b))
  have hd := ((hRate (W t) hy).comp t hW).sub
    (hW.const_mul (((2*Real.log 2*e : ℝ) : ℂ)))
  unfold c13Action tempoSaddleWindowRate
  rw [hFactor] at hd
  exact hd.congr_deriv (by change v * H t * I - _ = I * (v * H t - _); ring)

end
end Nuttall.DeficitII
