import Nuttall.DeficitIPhysicalY2ClosedZeroTip
import Nuttall.DeficitIPhysicalHomogeneousY

namespace Nuttall.DeficitI
open Complex Metric Set MeasureTheory TruncatedDeformation
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds HomogeneousRow
noncomputable section

/-- Both components of the literal physical Y row remain bounded on a
common punctured off-source ball at either actual endpoint. Crucially
the second component uses the joined true K-and-vertical original
source, not a truncated numerator or an analytic model row. -/
theorem physicalHomogeneousY_closedZero_tip_common_cap
    {C E X d : ℝ} (hE : 0≤E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E)
    {n : ℕ} (coef : Fin n→ℂ) (q : ℕ) (τ : ℝ) (hd : 0<d)
    (hClear : 1<d*(p 0)) (tip : Bool) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    let o := cartPoint a (if tip then b else -b)
    let Y := physicalHomogeneousY coef a b χ q τ d
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ r>0, ∃ B₁ B₂ : ℝ, 0≤B₁ ∧ 0≤B₂ ∧
      ∀ w∈ball o r, w∉range (physicalMomentPoint a b χ) →
        ‖Y w 0‖≤B₁ ∧ ‖Y w 1‖≤B₂ := by
  intro a b χ o Y hInt
  obtain ⟨r,hr,A,hA⟩ := physicalY2_closedZero_bounded_at_tip hE hX hp
    (kernelPolynomial coef) q τ hd hClear tip hInt
  obtain ⟨B,hB,hY₁⟩ := physicalHomogeneousY_first_bound_closedBall coef a b χ q τ d o r
  refine ⟨r,hr,B,max 0 A,hB,le_max_left _ _,?_⟩
  intro w hw hwOff
  refine ⟨hY₁ w (ball_subset_closedBall hw),?_⟩
  have hY₂ := hA w hw hwOff
  change ‖physicalHomogeneousY coef a b χ q τ d w 1‖ ≤ max 0 A
  rw [physicalHomogeneousY_second]
  exact hY₂.trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalHomogeneousY_closedZero_tip_common_cap
