import Nuttall.DeficitICauchyLensParallelTangent
import Nuttall.DeficitICauchyWholeArcNormalBound

/-! The whole unit-speed D parallel arc in the same physical chart. -/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

theorem PhysicalEndpointInverseCertificate.lensParallel_wholeArcData
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hE : 2*(C₁*ρ) ≤ E) (hES : E < S) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w (2*d) E
    CauchyWholeArcTangentData
      (cauchyCurveArclengthParam ψ w (2*d) (d/2) S)
      (cauchyCurveArclengthTangent w (2*d) (d/2) S)
      (d8LensParallelTangentLip dlo dhi K) L := by
  intro d ψ w L
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have T := P.arclengthParam.toFiniteArcData
  have hS : 0 < S := (by positivity : 0 < 2*(C₁*ρ)).trans (hE.trans_lt hES)
  have hB : 0 ≤ K/((8/9 : ℝ)*dlo)^3 :=
    (norm_nonneg _).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  have hΛ : 0 ≤ d8LensParallelTangentLip dlo dhi K := by
    unfold d8LensParallelTangentLip
    positivity
  exact ⟨hΛ, T.length_nonneg, T.tangent, T.tangent_continuous, T.tangent_unit,
    D.lensParallel_tangent_pair side hρ hc hC hsmall hdlo hdhi hE hES⟩

/-- The true parallel diagonal is uniformly bounded without summing
over radius-dependent cells. The explicit V is the old verified
physical speed cap, and E<S is the original chart-room condition. -/
theorem PhysicalEndpointInverseCertificate.lensParallel_wholeNormalOp_norm_le
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hE : 2*(C₁*ρ) ≤ E) (hES : E < S)
    {σ : ℂ} (hσ : ‖σ‖ = 1) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (h : ℝ) :
    ‖d8WholeArcNormalOp (D.lensParallel_wholeArcData side hρ hc hC hsmall hdlo hdhi hE hES)
        σ τ h‖ ≤
      1 + 3*(2*d8LensParallelTangentLip dlo dhi K)*(d8LensTurnSpeedCap dlo*S)/(2*Real.pi) := by
  let Q := D.lensParallel_wholeArcData side hρ hc hC hsmall hdlo hdhi hE hES
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hL : cauchyCurveArclength (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side)
      (2*(C₁*ρ)) E ≤ d8LensTurnSpeedCap dlo*S := P.length_bounds.2.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hES, mul_pos hC hρ])
      (by unfold d8LensTurnSpeedCap; positivity))
  have hn := d8WholeArcNormalOp_norm_le Q hσ hτ h
  have hΛ := Q.lip_nonneg
  refine hn.trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)

end
end Nuttall.DeficitI
