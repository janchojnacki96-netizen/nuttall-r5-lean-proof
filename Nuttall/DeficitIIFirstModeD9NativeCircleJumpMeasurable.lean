import Nuttall.DeficitIIFirstModeUpperRightCircleBanks
import Nuttall.DeficitIIFirstModeD9NativeBankMeasurable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterReflection Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section

/-- Measurability of the literal circle jump under physical point
avoidance and the ordinary model germs. The exterior model continuity
and unit are proved here; the inverse follows the actual orientation. -/
theorem firstMode_native_circle_jump_aestronglyMeasurable
    (G : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L η B K : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (tip reverse : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (good : Set ℂ) (hGood : MeasurableSet good)
    (hCut : ∀ w∈good, w ∉ curvedCut b χ) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (G.F true) φ
    let P := if tip then PU else lowerParametrixReflection PU
    (∀ w∈good, ContinuousAt P w ∧ IsUnit (P w)) →
    (∀ᵐ s ∂volume.restrict A.support, A.point s∈good) →
    AEStronglyMeasurable
      (fun s => firstModeStoppedCircleJump G q a b u h R lam d ε χ tip reverse (A.point s) - 1)
      (volume.restrict A.support) := by
  classical
  intro i A φ PU P hP hAvoid
  let J := firstModeStoppedCircleMatching G q a b u h R lam d ε χ tip
  let Δ := fun z => firstModeStoppedCircleJump G q a b u h R lam d ε χ tip reverse z-1
  have hMatch : J = fun z => P z * firstModeOuterModelInv a b d χ z := by
    funext z
    cases tip <;> rfl
  have hΔ : ContinuousOn Δ good := by
    intro w hw
    have hN : ContinuousAt (firstModeOuterModelInv a b d χ) w := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      exact (firstModeOuterModelInv_analyticAt_signed HS (hCut w hw) i j).continuousAt
    have hJ : ContinuousAt J w := by
      rw [hMatch]
      exact (hP w hw).1.mul hN
    have hU : IsUnit (J w) := by
      rw [hMatch]
      exact (hP w hw).2.mul (by
        rw [← firstModeOuterUnit_inverse a b d χ w]
        exact ((firstModeOuterUnit a b d χ w)⁻¹).isUnit)
    have hDet : (J w).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
    cases reverse
    · exact (hJ.sub continuousAt_const).continuousWithinAt
    · have hJi : ContinuousAt (fun z => (J z)⁻¹) w :=
        (physical_matrix_inverse_continuousAt hDet).tendsto.comp hJ.tendsto
      exact (hJi.sub continuousAt_const).continuousWithinAt
  have hm : Measurable (good.piecewise Δ (fun _ => 0)) :=
    hΔ.measurable_piecewise continuousOn_const hGood
  letI : TopologicalSpace.PseudoMetrizableSpace Mat := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology Mat := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have hNative := (hm.comp A.point_measurable).aestronglyMeasurable
    (μ:=volume.restrict A.support)
  apply hNative.congr
  filter_upwards [hAvoid] with s hs
  simp [Set.piecewise,hs,Δ]

end
end Nuttall.DeficitII
