import Nuttall.DeficitIIFirstModePhysicalNativeJumpFamily
import Nuttall.DeficitIIFirstModeD9NativeRayJumpMeasurable
import Nuttall.DeficitIIFirstModeLensForcing

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot CurvedQuarterRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open OuterModel OuterPhysicalPrefactor JumpAlgebra SzegoRegularizedTrace SzegoInfinity
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4500000 in
/-- Measurability of the literal common jump on a native lip. Its
almost-everywhere geometric inputs are clearance from the old cut,
nonreal height, and membership in the physical Szegő tube. -/
theorem firstMode_physical_native_lip_jump_measurable_of_tube
    (G : D10ActualStoppedContour)
    {q : ℕ} {a b u h R lam d ε Xr L η B K r : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r) (firstModeLogDomain d) W)
    (hu : 0 < u) (hd : 0 < d)
    (circle : Bool → ℝ) (i : D8StoppedArcIndex G.E G.N G.R) :
    let A := d10StoppedSource G.E G.N G.R i
    let V := (volume : Measure ℝ).restrict (c59LipSupport G i)
    (∀ᵐ s ∂V, A.point s ∈ physicalCutTube (curvedCut b χ) r ∧
      A.point s ∉ curvedCut b χ ∧ (A.point s).im ≠ 0) →
    AEStronglyMeasurable (firstModePhysicalNativeJumpFamily G q a b u h R lam d ε χ circle i) V := by
  classical
  intro A V hAvoid
  let K₀ := curvedCut b χ
  let U := physicalCutTube K₀ r
  let good := U ∩ (K₀ᶜ ∩ {z : ℂ | z.im = 0}ᶜ)
  let F := fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let δ := fun w => firstModeLensDelta (q:ℝ) a b d χ w (F w)
  let Ni := firstModeOuterModelInv a b d χ
  let N := firstModeOuterValueB16 a b d χ
  let f := firstModePrefactor d
  let g := fun w => (f w)⁻¹ * Complex.exp (-(q:ℂ)*F w)
  have heq : δ = fun w => N w * lensNilpotent (g w) * Ni w := by
    funext w
    rfl
  have hGood : MeasurableSet good :=
    (isOpen_physicalCutTube K₀ r).measurableSet.inter
      ((curvedCut_closed HS.graph.graph_cont).measurableSet.compl.inter
        (isClosed_eq Complex.continuous_im continuous_const).measurableSet.compl)
  have hCont : ContinuousOn δ good := by
    intro w hw
    have hCut : w ∉ curvedCut b χ := hw.2.1
    have hIm : w.im ≠ 0 := hw.2.2
    have hDom : w ∈ firstModeLogDomain d := HS.tube_subset hw.1
    have hNi : ContinuousAt Ni w := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      exact (firstModeOuterModelInv_analyticAt_signed HS hCut i j).continuousAt
    have hUnit : IsUnit (Ni w) := by
      change IsUnit (firstModeOuterModelInv a b d χ w)
      rw [← firstModeOuterUnit_inverse a b d χ w]
      exact ((firstModeOuterUnit a b d χ w)⁻¹).isUnit
    have hDet := ((Matrix.isUnit_iff_isUnit_det _).1 hUnit).ne_zero
    have hN : ContinuousAt N w := by
      have hh : N = fun z => (Ni z)⁻¹ := by
        funext z
        change (↑(firstModeOuterUnit a b d χ z) : Mat2) = (firstModeOuterModelInv a b d χ z)⁻¹
        rw [← firstModeOuterUnit_inverse, ← Matrix.coe_units_inv]
        simp
      rw [hh]
      exact (physical_matrix_inverse_continuousAt hDet).tendsto.comp hNi.tendsto
    have hPhi : AnalyticAt ℂ F w :=
      (actual_curvedG_and_phase_analytic_nonreal_off_cut
        (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        HS.graph.height_pos hu HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
        (fun y hy => (HS.graph.graph_value y hy).1) hCut hIm).2
    have hf : ContinuousAt f w := (firstModePrefactor_analyticAt_B18 hd hDom.1).continuousAt
    have hf₀ : f w ≠ 0 := by
      change firstModePrefactor d w ≠ 0
      rw [← exp_firstModeLog hDom]
      exact Complex.exp_ne_zero _
    have hg : ContinuousAt g w :=
      (hf.inv₀ hf₀).mul (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul hPhi.continuousAt))
    have hMatrix : ContinuousAt (fun z => lensNilpotent (g z)) w := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      fin_cases i <;> fin_cases j <;> simp [lensNilpotent,hg,continuousAt_const]
    rw [heq]
    exact ((hN.mul hMatrix).mul hNi).continuousWithinAt
  have hm : Measurable (good.piecewise δ (fun _ => 0)) :=
    hCont.measurable_piecewise continuousOn_const hGood
  letI : TopologicalSpace.PseudoMetrizableSpace Mat2 := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology Mat2 := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  have hNative := (hm.comp A.point_measurable).aestronglyMeasurable (μ:=V)
  apply hNative.congr
  have hSupp : ∀ᵐ s ∂V, s ∈ c59LipSupport G i :=
    ae_restrict_mem (c59_lip_support_receipt G i).1
  filter_upwards [hAvoid,hSupp] with s hG hs
  have hh : A.point s ∈ good := hG
  change good.piecewise δ (fun _ => 0) (A.point s) = _
  simp only [Set.piecewise,if_pos hh]
  rcases i with ⟨parent,child⟩
  rcases parent with ⟨tip,piece⟩|⟨bank,lip⟩
  · rcases piece with cell|op
    · exact (show s ∈ (∅ : Set ℝ) from hs).elim
    · cases op with
      | none => exact (show s ∈ (∅ : Set ℝ) from hs).elim
      | some collar => rfl
  · rfl

end
end Nuttall.DeficitII
