import Nuttall.DeficitICauchyActualNativeOuterLipJump
import Nuttall.DeficitIActualOffCutGaugeLipContinuity
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace
import Nuttall.DeficitICauchyAnalyticRow
import Mathlib.Tactic.Abel

/-! Continuity of the literal outer-lip jump on the physical tube
off K. The integer Mellin degree relation gives the actual
branch-free shear, including at y=0. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory Filter CurvedRoot CurvedQuarterRoot
open OuterLog OuterModel OuterPhysicalPrefactor JumpAlgebra Airy
open LowerEndpointGraph PhysicalCutClearance SzegoLocalTubeBound
open SzegoPhysicalTube SzegoInfinity SzegoRegularizedTrace
open scoped Matrix

set_option autoImplicit false

set_option maxHeartbeats 900000 in
theorem d8ActualMellinLipDelta_continuousAt_in_tube
    {q p : ℕ} {a b u h R lam d ε ρ δ Kmax M Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} {w₀ : ℂ}
    (hu : 0<u) (hh : 0<h) (hd : 0<d) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hOff : w₀∉curvedCut b χ) (hTube : w₀∈physicalCutTube (curvedCut b χ) (M*ρ)) :
    ContinuousAt (d8ActualMellinLipDelta q a b u h R lam d ε χ) w₀ := by
  have hRe : 128 ≤ d*w₀.re := by
    have hc := (HT.tube_disk_pointwise w₀ hTube w₀ (Metric.mem_closedBall_self hρ)).1
    exact le_of_lt (by
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hc)
  let φ := fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let β := fun w => (Complex.exp (weightLog d w))⁻¹*Complex.exp (-((q:ℂ)*φ w))
  let N := fun w => actualD7OuterUnit a b d χ (deriv χ) w
  let X := fun w => (N w : Mat2)
  let XI := fun w => (↑(N w)⁻¹ : Mat2)
  have hB : ContinuousAt β w₀ :=
    (actual_off_cut_gauge_and_lip_coefficient_continuousAt
      (q:=q) (p:=p) (R:=R) (ε:=ε) 0 hu hh HS.graph.height_pos hd ha hb₂ hDegree
      HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩
      (fun y hy => (HS.graph.graph_value y hy).1) hOff hRe).2.2
  have hXI : ContinuousAt XI w₀ := by
    have he : XI=physicalMellinOuterModelInv a b d χ :=
      funext (fun w => (actualD7OuterUnit_value a b d χ (deriv χ) w).2)
    rw [he]
    exact (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT HS hOff).1
  have hX : ContinuousAt X w₀ := by
    have hUnit : IsUnit (XI w₀) := ⟨(N w₀)⁻¹,rfl⟩
    have hDet : (XI w₀).det≠0 := ((Matrix.isUnit_iff_isUnit_det (XI w₀)).1 hUnit).ne_zero
    have hInv : (fun w => (XI w)⁻¹)=X := by
      funext w
      exact Matrix.inv_eq_left_inv (N w).val_inv
    rw [←hInv]
    exact (physical_matrix_inverse_continuousAt hDet).tendsto.comp hXI.tendsto
  have hLower : ContinuousAt (fun w => lower (β w)) w₀ := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    fin_cases i <;> fin_cases j <;> simp [lower,hB,continuousAt_const]
  have he : d8ActualMellinLipDelta q a b u h R lam d ε χ =
      fun w => X w*lower (β w)*XI w-1 := by
    funext w
    have hJ : X w*lower (β w)*XI w=1+d8ActualMellinLipDelta q a b u h R lam d ε χ w := by
      have H := actual_outer_lip_jump_eq_one_add_physicalDelta a b d (q:ℝ) χ (deriv χ) w (φ w)
      simpa only [X,XI,N,β,φ,d8ActualMellinLipDelta,Complex.ofReal_natCast] using H
    rw [hJ]
    abel
  rw [he]
  exact ((hX.mul hLower).mul hXI).sub continuousAt_const

/-- One native source receives the fixed literal Δ on its true support;
only its physical off-cut tube admission is needed for measurability. -/
theorem d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube
    {q p : ℕ} {a b u h R lam d ε ρ δ Kmax M Xr L η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hd : 0<d) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (A : CauchyAnalyticSource)
    (hAdm : ∀ᵐ s ∂volume.restrict A.support,
      A.point s ∈ physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ) :
    AEStronglyMeasurable (fun s => d8ActualMellinLipDelta q a b u h R lam d ε χ (A.point s))
      (volume.restrict A.support) := by
  classical
  let D := physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ
  let Δ := d8ActualMellinLipDelta q a b u h R lam d ε χ
  have hD : MeasurableSet D := HT.tube_open.measurableSet.diff
    (curvedCut_closed HS.graph.graph_cont).measurableSet
  have hC : ContinuousOn Δ D := by
    intro w hw
    exact (d8ActualMellinLipDelta_continuousAt_in_tube hu hh hd hρ ha hb₂ hDegree
      HT HS hw.2 hw.1).continuousWithinAt
  have hP : Measurable (D.piecewise Δ (fun _ => (0:D8JumpMatrix))) :=
    hC.measurable_piecewise continuousOn_const hD
  letI : TopologicalSpace.PseudoMetrizableSpace D8JumpMatrix := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology D8JumpMatrix := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  apply AEMeasurable.aestronglyMeasurable
  refine (hP.comp A.point_measurable).aemeasurable.congr ?_
  filter_upwards [hAdm] with s hs
  have hs' : A.point s∈D := hs
  change D.piecewise Δ (fun _ => (0:D8JumpMatrix)) (A.point s)=Δ (A.point s)
  simp [Set.piecewise,hs']

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualMellinLipDelta_continuousAt_in_tube
#print axioms Nuttall.DeficitI.d8ActualMellinLipDelta_aestronglyMeasurable_of_native_tube
