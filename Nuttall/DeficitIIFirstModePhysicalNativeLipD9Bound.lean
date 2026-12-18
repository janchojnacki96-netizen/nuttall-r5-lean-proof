import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitID9QuantitativeGate

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensHorizontalOverlap PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- The actual lens phase bound gives the corresponding D9 branch
on the same common native jump. Only the finite lip fibres contribute. -/
theorem firstMode_physical_native_lip_d9_bound
    (G : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L η B K δ Kmax r aL m : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r) (firstModeLogDomain d) W)
    (hL : 0 ≤ L) (he : 0 < ε) (hm : 0 < m) (hr : r ≤ 1)
    (circle : Bool → ℝ) (i : D8StoppedArcIndex G.E G.N G.R)
    (aV Ap Am BV : ℝ) :
    let A := d10StoppedSource G.E G.N G.R i
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    let φ := fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let BL := firstModeLensJumpConstant η B K L m (2*Kmax+1)
    (∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i),
      let w := A.point s
      w ∈ physicalCutTube (curvedCut b χ) r ∧ w ∉ curvedCut b χ ∧
      m*ε^8 ≤ ‖w-cartPoint a b‖ ∧ m*ε^8 ≤ ‖w-cartPoint a (-b)‖ ∧
      aL*(ε^8)^(3/2:ℝ) ≤ (φ w).re) →
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i),
      d9FourJumpBounds (q:ℝ) (ε^8) aL aV Ap Am BL BV ‖Δ i s‖ := by
  intro A Δ φ BL hGeom
  filter_upwards [hGeom,ae_restrict_mem (c59_lip_support_receipt G i).1] with s hG hs
  obtain ⟨hw,hcut,hU,hD,hφ⟩ := hG
  have heq : Δ i s = firstModeLensDelta (q:ℝ) a b d χ (A.point s) (φ (A.point s)) := by
    rcases i with ⟨parent,child⟩
    rcases parent with ⟨tip,piece⟩|⟨bank,lip⟩
    · rcases piece with cell|op
      · exact (show s ∈ (∅ : Set ℝ) from hs).elim
      · cases op with
        | none => exact (show s ∈ (∅ : Set ℝ) from hs).elim
        | some collar => rfl
    · rfl
  refine Or.inr (Or.inr (Or.inl ?_))
  rw [heq]
  exact firstModeLensDelta_norm_le_signed HK HS hL (Nat.cast_nonneg q) (pow_pos he 8) hm hr
    hw hcut hU hD hφ

end
end Nuttall.DeficitII
