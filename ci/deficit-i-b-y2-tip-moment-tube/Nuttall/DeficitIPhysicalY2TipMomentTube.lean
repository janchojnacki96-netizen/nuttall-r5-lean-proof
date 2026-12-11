import Nuttall.DeficitIPhysicalY2ClosedZeroTip
import Nuttall.DeficitIPhysicalCutClearance

/-! The exact B clearance record and the zeroth moment for the same
physical contour supply the last scalar inputs of the fixed-q Y₂ tip
bound. No moment on an isolated vertical ray is assumed. -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.HomogeneousRow
noncomputable section

theorem physicalY2_tip_clearance_of_tube128
    {a δ Kmax d ρ M : ℝ} {K : Set ℂ} (hd : 0 < d) (hM : 0 < M)
    (H : PhysicalCutTubeClearance a δ Kmax d ρ M 128 K) : 1 < d*a := by
  have hρ : 0 < ρ := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hM.le hn)) H.tube_radius_pos
  have hLoss : 0 ≤ (M+1)*ρ := by positivity
  have hl : d*(a-(M+1)*ρ) ≤ d*a :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hLoss) hd.le
  exact (by norm_num : (1:ℝ) < 128).trans (H.tube_disk_margin.trans_le hl)

theorem physicalY2_closedZero_tip_of_global_moments
    {C E X d δ Kmax ρ M : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    {n q : ℕ} (hn : 0 < n) (c₀ : Fin n → ℂ) (τ : ℝ)
    (hd : 0 < d) (hM : 0 < M)
    (H : PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (actualPhysicalCut p X))
    (ε : Bool) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    let o := cartPoint a (if ε then b else -b)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c₀)
      (scaledMellinWeight q τ d)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    (∀ j < n, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y) = 0) →
    ∃ R > 0, ∃ A : ℝ, ∀ w ∈ ball o R, w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro a b χ o γ g k hMom
  have hClear := physicalY2_tip_clearance_of_tube128 hd hM H
  have hg : Integrable g := physicalMomentDensity_integrable_of_zero_moment hn hMom
  exact physicalY2_closedZero_bounded_at_tip hE hX hp (kernelPolynomial c₀) q τ hd hClear ε hg

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_tip_clearance_of_tube128
#print axioms Nuttall.DeficitI.physicalY2_closedZero_tip_of_global_moments
