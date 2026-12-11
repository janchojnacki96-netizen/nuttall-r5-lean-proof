import Nuttall.DeficitICauchyActualFullStoppedIndexOffdiagDispatch
import Nuttall.DeficitICauchyActualRefinedMatrixAssembly

/-! Directed native matrix with no input pair-operator table, on the
same literal sources and one orientation used by physical approach.
The count is the full actual dependent arclength-cell count. -/

noncomputable section

open Complex Set Metric Filter MeasureTheory
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

namespace Nuttall.DeficitI

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 1400 in
theorem d8ActualStoppedContour_assemble_nativeMatrix
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {FU FU₁ FU₂ FL FL₁ FL₂ : ℂ → ℂ} {ρ dlo dhi a b : ℝ}
    (U : PhysicalEndpointInverseCertificate (E true).chart.tip FU q.R q.S dlo dhi q.K)
    (L : PhysicalEndpointInverseCertificate (E false).chart.tip FL q.R q.S dlo dhi q.K)
    (DU : Chart q (E true).chart.tip (fun z => FU (z-(E true).chart.tip)) FU₁ FU₂ U.Z U.Z₁ 1)
    (DL : Chart q (E false).chart.tip (fun z => FL (z-(E false).chart.tip)) FL₁ FL₂ L.Z L.Z₁ (-1))
    (hA : (E true).chart.tip = d8CircleCenter a b true)
    (hB : (E false).chart.tip = d8CircleCenter a b false)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hLinU : (E true).chart.linear = U.Z₁ 0) (hLinL : (E false).chart.linear = L.Z₁ 0)
    (hCU : (E true).C = max 1 ((9/8 : ℝ)*‖U.Z₁ 0‖*q.C₁))
    (hCL : (E false).C = max 1 ((9/8 : ℝ)*‖L.Z₁ 0‖*q.C₁))
    (hZU : (E true).chart.Z = U.Z) (hZL : (E false).chart.Z = L.Z)
    (hρU : (E true).ρ = ρ) (hρL : (E false).ρ = ρ)
    (hCollarU : ∀ j, ((E true).collar j).stop = q.C₁*ρ)
    (hCollarL : ∀ j, ((E false).collar j).stop = q.C₁*ρ)
    (hDepth : q.V*q.S ≤ b) (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax q))
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    {l r u v : ℝ}
    (hOrder : r ≤ u) (hWidthL : r-l = 3*d8AxisFixedWidth q) (hWidthU : v-u = 3*d8AxisFixedWidth q)
    (hBand : Icc l v ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))
    (gL gC gU : Bool → ℝ → ℝ) (Vm : Option Bool → ℝ)
    (hVm : 0 < d8MiddleSpeedMax Vm)
    (hLat : ∀ k y, y ∈ Icc (d8MiddleLower l r u k) (d8MiddleUpper r u v k) →
      (2*min (q.c₁/q.M) 1)*ρ ≤ ‖graphPoint (d8MiddleGraphFn (gL true) (gC true) (gU true) k) y-
        graphPoint (d8MiddleGraphFn (gL false) (gC false) (gU false) k) y‖)
    (stopL stopU : Bool → ℝ)
    (hStopL : ∀ bank, stopL bank ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hStopU : ∀ bank, stopU bank ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (hSeamL : ∀ bank, L.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper false bank) (stopL bank)) =
      graphPoint (gL bank) l)
    (hSeamU : ∀ bank, U.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper true bank) (stopU bank)) =
      graphPoint (gU bank) v)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j))
    (hLabels : ∀ bank, D8StoppedLipLabelCarriers (M bank) L.Z U.Z ρ q.c₁ q.C₁
      (stopL bank) (stopU bank) (endpointLensUpper false bank) (endpointLensUpper true bank)
      (gL bank) (gC bank) (gU bank) l r u v)
    (hRadL : ∀ bank par, (R bank (.inl (false,par))).StoppedRadialLiteral L
      (endpointLensUpper false bank) par ρ q.c₁ q.C₁ (stopL bank))
    (hRadU : ∀ bank par, (R bank (.inl (true,par))).StoppedRadialLiteral U
      (endpointLensUpper true bank) par ρ q.c₁ q.C₁ (stopU bank))
    (hMiddle : ∀ bank k, CauchyPhysicalGraphHeightBudget (R bank (.inr k)).parentPoint
      (d8MiddleGraphFn (gL bank) (gC bank) (gU bank) k)
      (R bank (.inr k)).parentLength (d8MiddleLower l r u k) (d8MiddleUpper r u v k) (Vm k))
    (hLength : ∀ bank k, (R bank (.inr k)).length ≤ ρ)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    {C : ℝ} (hCard : (Fintype.card (D8StoppedArcIndex E M R) : ℝ) ≤ C/ρ) :
    let B := d8ActualEntryCap q dlo dhi Vm
    let I := D8StoppedArcIndex E M R
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let ε := fun i : I => d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) i.1
    ∃ T : ℝ → ℝ → CauchyPaddedBlocks I,
      (∀ h τ i, T h τ i i = d8StoppedArcDiagonal E M R (ε i) τ h i) ∧
      (∀ h τ i j, i ≠ j → T h τ i j = T 0 0 i j) ∧
      (∀ i j, i ≠ j → CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (ε j:ℂ) (T 0 0 i j)) ∧
      (∀ h τ, τ = 1 ∨ τ = -1 → ‖cauchyContourAssemble (T h τ)‖ ≤ C^2*B*(ρ^2)⁻¹) ∧
      ((cauchyContourAssemble (T 0 1) - cauchyContourAssemble (T 0 (-1))) =
        cauchyContourDiag (d8StoppedArcProjection E M R)) ∧
      (∀ (τ : ℝ) (f : CauchyFiniteArcContourL2 I), Tendsto
        (fun h => cauchyContourAssemble (T h τ) f) (𝓝[>] (0:ℝ))
        (𝓝 (cauchyContourAssemble (T 0 τ) f))) := by
  intro B I A ε
  let kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection :=
    fun _ => d8StoppedLipParent_direction
  let e := d8StoppedContourOrientation circle kind
  have he (p : D8StoppedContourIndex D8StoppedLipParent) : ‖(e p : ℂ)‖ = 1 := by
    change ‖(d8StoppedContourOrientation circle kind p : ℂ)‖ = 1
    rcases d8StoppedContourOrientation_sign circle kind hCircle p with hp|hp
    · rw [hp]
      norm_num
    · rw [hp]
      norm_num
  let Cf := max 1 ((9/8 : ℝ)*q.V*q.C₁)
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hCapE (f : Bool) : (E f).C ≤ Cf := by
    cases f
    · rw [hCL]
      exact max_le (le_max_left _ _)
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (DL.inverse_speed (mem_ball_self hS)) (by norm_num)) q.C₁_nonneg).trans
            (le_max_right _ _))
    · rw [hCU]
      exact max_le (le_max_left _ _)
        ((mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (DU.inverse_speed (mem_ball_self hS)) (by norm_num)) q.C₁_nonneg).trans
            (le_max_right _ _))
  have hFour : 4 ≤ B := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets])
  have hB' : 104*Cf ≤ B := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,Cf])
  have hFrame (f : Bool) : (E f).cap ≤ B :=
    (mul_le_mul_of_nonneg_left (hCapE f) (by norm_num : (0:ℝ) ≤ 104)).trans hB'
  have hOff : ∀ i j : I, i ≠ j → ∃ V : CauchyArcOp, ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (A i).support (A j).support (A i).point (A j).point
        (A j).tangent (e j.1 : ℂ) V :=
    d8ActualStoppedContour_offdiagAssignment E U L DU DL hA hB hoU hoL
      hLinU hLinL hCU hCL hZU hZL hρU hρL hCollarU hCollarL hDepth hρ hdlo hdhi
      hSmall hCbig hOrder hWidthL hWidthU hBand gL gC gU Vm hVm hLat stopL stopU
      hStopL hStopU hSeamL hSeamU M R hLabels hRadL hRadU hMiddle hLength (fun p => e p) he
  exact d8StoppedArcAssemble_physical E M R circle kind hCircle (B := B) (C := C)
    hρ.1 hFour hFrame hCard hOff

end Nuttall.DeficitI
