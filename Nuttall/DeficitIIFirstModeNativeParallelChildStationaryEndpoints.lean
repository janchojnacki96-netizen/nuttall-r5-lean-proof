import Nuttall.DeficitIIFirstModeNativeParallelNonstationary
import Nuttall.DeficitIIFirstModeNativeChildStationaryEndpoints

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section

set_option maxHeartbeats 1500000 in
/-- Stationary heights on a literal stopped parallel child are already
covered by the two endpoint marks. The direction is that of its
actual certified chart, without a change of physical arclength. -/
theorem firstMode_native_parallel_child_stationary_endpoint
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop σ : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (tip bank : Bool) (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ σ)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    {A : CauchyAnalyticSource} {a κ m s : ℝ} :
    let j := endpointLensUpper tip bank
    let d := q.C₁*ρ
    let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength u (2*d) stop
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      u (2*d) (d/2) q.S
    let v := cauchyCurveArclengthTangent u (2*d) (d/2) q.S
    CauchyNativeParentArcCell A P v L a κ m →
    (∀ t ∈ Ioo 0 L, HasDerivAt P (v t) t) →
    s ∈ A.support → (A.tangent s).im = 0 →
    (A.point s).im ∈ ({(A.point 0).im,(A.point m).im} : Set ℝ) := by
  intro j d u L P v W hDerivative hs hZero
  have hsC : s ∈ Icc 0 m := W.support ▸ hs
  rcases hsC.1.eq_or_lt with h0 | h0
  · subst s
    simp
  rcases hsC.2.eq_or_lt with hm | hm
  · subst s
    simp
  obtain ⟨hParam,hTan⟩ := firstMode_native_child_interior_coord W ⟨h0,hm⟩
  have hD : HasDerivAt (fun t => (P t).im) (v (a+s)).im (a+s) := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (a+s) (hDerivative _ hParam)
  have hBound := firstMode_parallel_actualStop_signed_height_derivative
    D tip bank C hρ hdlo hdhi hSmall hLower hUpper hParam hD
  have hV : 0 < d8LensTurnSpeedCap dlo := by unfold d8LensTurnSpeedCap; positivity
  have hPos := (div_pos q.my_pos hV).trans_le hBound
  rw [hTan] at hZero
  rw [hZero,mul_zero] at hPos
  exact (lt_irrefl _ hPos).elim

end
end Nuttall.DeficitII
