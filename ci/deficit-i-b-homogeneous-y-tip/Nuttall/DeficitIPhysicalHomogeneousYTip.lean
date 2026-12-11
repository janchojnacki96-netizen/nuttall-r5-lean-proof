import Nuttall.DeficitIPhysicalHomogeneousY
import Nuttall.DeficitIPhysicalY2TipMomentTube

/-! Both literal coordinates are bounded on one fixed-q near-tip disk.
The same kernel polynomial and physical moment density are used in each. -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.HomogeneousRow
noncomputable section

theorem physicalHomogeneousY_both_bounded_at_tip
    {C E X d δ Kmax ρ M : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    {n q : ℕ} (hn : 0 < n) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hd : 0 < d) (hM : 0 < M)
    (H : PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (actualPhysicalCut p X))
    (ε : Bool) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    let A := cartPoint a (if ε then b else -b)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)
    let Y := physicalHomogeneousY c₀ a b χ q τ d
    (∀ j < n, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y) = 0) →
      ∃ r > 0, ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧
        ∀ w ∈ ball A r, w ∉ range γ → ‖Y w 0‖ ≤ B₁ ∧ ‖Y w 1‖ ≤ B₂ := by
  intro a b χ A γ g Y hMom
  obtain ⟨r,hr,B₂,h₂⟩ := physicalY2_closedZero_tip_of_global_moments
    (q := q) hE hX hp hn c₀ τ hd hM H ε hMom
  obtain ⟨B₁,hB₁,h₁⟩ := physicalHomogeneousY_first_bound_closedBall c₀ a b χ q τ d A r
  refine ⟨r,hr,B₁,max 0 B₂,hB₁,le_max_left _ _,?_⟩
  intro w hw hOff
  refine ⟨h₁ w (ball_subset_closedBall hw),?_⟩
  change ‖physicalHomogeneousY c₀ a b χ q τ d w 1‖ ≤ _
  rw [physicalHomogeneousY_second]
  exact (h₂ w hw hOff).trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalHomogeneousY_both_bounded_at_tip
