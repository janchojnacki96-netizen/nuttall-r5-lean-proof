import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeAiryCircleTrace
import Nuttall.DeficitID9QuantitativeGate

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation Airy Airy.Saddle
open CurvedRoot OuterReflection SzegoRegularizedTrace SzegoLocalTubeBound PhysicalCutClearance LowerEndpointGraph LensCommonCollar
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4700000 in
/-- Preserve the actual orientation and radius when applying the paired
Airy matching bound to a native circle child. -/
theorem firstMode_physical_native_circle_d9_bound
    (G : D10ActualStoppedContour)
    (q : ℕ) (a b u h R lam d ε η B K L : ℝ) (χ : ℝ → ℝ)
    (circle : Bool → ℝ) (i : D8StoppedArcIndex G.E G.N G.R)
    (tip : Bool) (cell : Fin 24) (hi : i.1 = Sum.inl (tip,Sum.inl cell))
    (budget : D7CircleBudget (q:ℝ) (ε^8) (firstModeAiryDecay G.Q) ε
      G.Q.V⁻¹ (firstModeCircleModelCap η B K L) (Real.exp (K/2)) (Real.exp K))
    (aL aV BL BV : ℝ) :
    let A := d10StoppedSource G.E G.N G.R i
    let Δ := firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle
    let C₀ := firstModeCircleJumpConstant G.Q η B K L
    (∀ᵐ s ∂(volume : Measure ℝ).restrict A.support,
      let w := if tip then A.point s else conj (A.point s)
      ∃ T : D7CircleTrace (q:ℝ) (ε^8) (firstModeAiryDecay G.Q) ε G.Q.V⁻¹
        (firstModeCircleModelCap η B K L) (Real.exp (K/2)) (Real.exp K),
        d7CircleMatching T false = firstModeStoppedCircleMatching G q a b u h R lam d ε χ true w ∧
        d7CircleMatching T true = firstModeStoppedCircleMatching G q a b u h R lam d ε χ false (conj w)) →
    ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support,
      d9FourJumpBounds (q:ℝ) (ε^8) aL aV C₀ C₀ BL BV ‖Δ i s‖ := by
  intro A Δ C₀ hTrace
  filter_upwards [hTrace] with s hT
  let w := if tip then A.point s else conj (A.point s)
  obtain ⟨T,hU,hD⟩ := hT
  have hB := firstMode_stopped_circle_bounds G q a b u h R lam d ε η B K L
    χ w budget T hU hD (decide (circle tip=1))
  have heq : Δ i s = firstModeStoppedCircleJump G q a b u h R lam d ε χ tip
      (decide (circle tip=1)) (A.point s) - 1 := by
    simp only [Δ,firstModePhysicalNativeJumpFamily,hi,A]
  rw [heq]
  cases tip
  · exact Or.inr (Or.inl (by simpa [w] using hB.2))
  · exact Or.inl (by simpa only [w,if_true] using hB.1)

end
end Nuttall.DeficitII
