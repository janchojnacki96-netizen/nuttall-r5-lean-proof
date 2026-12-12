import Nuttall.DeficitICauchyActualOppositeTipRadialIndexedDispatch
import Nuttall.DeficitICauchyActualTurnMiddleNativeBlocks
import Nuttall.DeficitICauchyActualParallelMiddleAfterStopNativeBlocks
import Nuttall.DeficitICauchyActualParallelNearestSpliceNativeBlocks
import Nuttall.DeficitICauchyActualParallelOppositeNearestSpliceNativeBlocks

/-! A true added radial child of one tip against every middle
child. Match or separate the exact stopped physical regions
before taking operator bounds; no turn monotonicity assumption. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section
namespace Nuttall.DeficitI

theorem d8MiddleBand_subset_cover {l r u v : ℝ} (hl : l ≤ r) (h : r ≤ u) (hu : u ≤ v)
    (k : Option Bool) :
    Icc (d8MiddleLower l r u k) (d8MiddleUpper r u v k) ⊆ Icc l v := by
  intro y hy
  rcases k with _|(_|_)
  · exact ⟨hl.trans hy.1,hy.2.trans hu⟩
  · exact ⟨hy.1,hy.2.trans (h.trans hu)⟩
  · exact ⟨(hl.trans h).trans hy.1,hy.2⟩

theorem d8MiddleBand_inwardPastStop {l r u v ρ y : ℝ} (hl : ρ ≤ r-l) (hu : ρ ≤ v-u)
    (hOrder : r ≤ u) (tip : Bool) (k : Option Bool) (hk : k ≠ some tip)
    (hy : y ∈ Icc (d8MiddleLower l r u k) (d8MiddleUpper r u v k)) :
    (-sideSign tip)*(if tip then v else l)+ρ ≤ (-sideSign tip)*y := by
  cases tip
  · have hY : r ≤ y := by
      rcases k with _|(_|_)
      · exact hy.1
      · exact (hk rfl).elim
      · exact hOrder.trans hy.1
    simp only [sideSign,Bool.false_eq_true,ite_false,neg_neg,one_mul]
    linarith only [hl,hY]
  · have hY : y ≤ u := by
      rcases k with _|(_|_)
      · exact hy.2
      · exact hy.2.trans hOrder
      · exact (hk rfl).elim
    simp only [sideSign,ite_true,neg_one_mul]
    linarith only [hu,hY]

set_option maxHeartbeats 2200000 in
theorem d8ActualRadialMiddle_nativeBlocks
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K) (tip : Bool)
    (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    {b δ l r u v : ℝ} (hTip : O.im = b ∨ O.im = -b)
    (hl : l ≤ r) (hu : u ≤ v) (hOrder : r ≤ u)
    (hWidthL : ρ ≤ r-l) (hWidthU : ρ ≤ v-u)
    (hBand : Icc l v ⊆ Icc (-b+δ) (b-δ)) (hEarly : q.V*(2*(q.C₁*ρ))+ρ ≤ δ)
    (stop : Bool → ℝ) (hStop : ∀ bank, stop bank ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (gL gC gU : Bool → ℝ → ℝ)
    (hSeam : ∀ bank, D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) (stop bank)) =
      graphPoint (d8MiddleGraphFn (gL bank) (gC bank) (gU bank) (some tip)) (if tip then v else l))
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j))
    (HR : ∀ bank par, (R bank (.inl (tip,par))).StoppedRadialLiteral D (endpointLensUpper tip bank) par
      ρ q.c₁ q.C₁ (stop bank))
    (HG : ∀ bank j, CauchyPhysicalGraphHeightBudget (R bank (.inr j)).parentPoint
      (d8MiddleGraphFn (gL bank) (gC bank) (gU bank) j)
      (R bank (.inr j)).parentLength (d8MiddleLower l r u j) (d8MiddleUpper r u v j) (Vm j))
    (hLength : ∀ bank j, (R bank (.inr j)).length ≤ ρ)
    (bank par other : Bool) (region : Option Bool)
    (i : Fin (R bank (.inl (tip,par))).cells.count) (j : Fin (R other (.inr region)).cells.count)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let K := d8ActualEntryCap q dlo dhi Vm
    let S := (R bank (.inl (tip,par))).cells.source i
    let Q := (R other (.inr region)).cells.source j
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K ∧ ‖U‖ ≤ K ∧
      CauchyEndpointBlockRep S.support Q.support S.point Q.point Q.tangent σ T ∧
      CauchyEndpointBlockRep Q.support S.support Q.point S.point S.tangent τ U := by
  intro K S Q
  let k := max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹
  let B := d8MiddleSpeedMax Vm
  let Vr := d8LensTurnSpeedCap dlo
  let cR := (2*q.c₁)/((10/9 : ℝ)*dhi)
  let Gj := d8MiddleGraphFn (gL other) (gC other) (gU other) region
  let Lj := d8MiddleLower l r u region
  let Uj := d8MiddleUpper r u v region
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hVr : 0 < Vr := by unfold Vr d8LensTurnSpeedCap; positivity
  have hCR : 0 < cR := div_pos (mul_pos (by norm_num) q.c₁_pos) (mul_pos (by norm_num) hdhi)
  have hK : 1 ≤ k := le_max_left _ _
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hStopUp := (hStop bank).2.trans_lt hSup
  have hStopOther : stop other ∈ Icc (2*(q.C₁*ρ)) q.S :=
    ⟨(hStop other).1,(hStop other).2.trans hSup.le⟩
  have hBv : Vm region ≤ B := by
    rcases region with _|(_|_)
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hGV : 0 < Vm region := (HG other region).speed_pos
  have hFrameCap : k/(2*Real.pi) ≤ K := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,k])
  have hSameCap : 1/(2*min (q.my/Vr) (Vm region)⁻¹) ≤ K := by
    have hPos : 0 < min (q.my/Vr) B⁻¹ :=
      lt_min (div_pos q.my_pos hVr) (inv_pos.mpr hVm)
    have hInv : B⁻¹ ≤ (Vm region)⁻¹ := by
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le hGV hBv
    have hComp : min (q.my/Vr) B⁻¹ ≤ min (q.my/Vr) (Vm region)⁻¹ :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans hInv)
    refine (one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ) < 2) hPos)
      (mul_le_mul_of_nonneg_left hComp (by norm_num))).trans ?_
    exact d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,Vr,B])
  have hOtherCap : k/(2*Real.pi*(cR/(1+Vr/q.my+Vm region))) ≤ K := by
    have hP : 0 < 1+Vr/q.my+Vm region := by positivity [q.my_pos]
    have hD : 1+Vr/q.my+Vm region ≤ 1+Vr/q.my+B := by linarith only [hBv]
    have hc₀ : 0 < cR/(1+Vr/q.my+B) := div_pos hCR (hP.trans_le hD)
    have hComp := div_le_div_of_nonneg_left hCR.le hP hD
    refine (div_le_div_of_nonneg_left (zero_le_one.trans hK)
      (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) hc₀)
      (mul_le_mul_of_nonneg_left hComp (by positivity))).trans ?_
    exact d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,k,cR,Vr,B])
  have hI := (HR bank par).nativeCell i
  have hJ := (R other (.inr region)).chart j
  have hi := (HR bank par).length_le_nativeScale i hρ.1 hC hdlo hdhi
  have hj := hLength other region
  have hQ : Q.closedSource ⊆ graphPoint Gj '' Icc Lj Uj := by
    intro z hz
    rw [hJ.closedSource_eq_chartImage] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have ht' := hJ.parentParameter_mem t (hJ.support.symm ▸ ht)
    exact ⟨_,(HG other region).band _ ht',((HG other region).onGraph _ ht').symm⟩
  have hS := (HR bank par).source_subset_ownLiteralInterval i hρ.1 hC hdlo hdhi hSmall (hStop bank)
  cases par
  · have hT : S.closedSource ⊆ D.Z '' (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tip bank) ''
        Icc (q.C₁*ρ) (2*(q.C₁*ρ))) := by
      rw [← Set.image_comp]
      exact hS
    obtain ⟨T,U,hT',hU,hTR,hUR⟩ := d8ActualTurn_middleNativeCells_blocks C
      (endpointLensUpper tip bank) Gj hρ hTip (fun y hy => hBand (d8MiddleBand_subset_cover hl hOrder hu region hy))
      hEarly hI hJ hT hQ hσ hτ hK hi hj
    exact ⟨T,U,hT'.trans hFrameCap,hU.trans hFrameCap,hTR,hUR⟩
  · have hP : S.closedSource ⊆ (D.Z ∘ lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank)) ''
        Icc (2*(q.C₁*ρ)) (stop bank) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := hS hz
      refine ⟨t,ht,?_⟩
      exact (congrArg D.Z
        (lensTransition_right_value_D ρ q.c₁ q.C₁ t (endpointLensUpper tip bank)
          hρ.1 q.c₁_pos hC hSmall ht.1).1).symm
    by_cases hNear : region = some tip
    · subst region
      have hGreal : (if tip then graphPoint Gj Uj else graphPoint Gj Lj) =
          graphPoint Gj (if tip then v else l) := by cases tip <;> rfl
      by_cases hBank : other = bank
      · subst other
        have hJoin : (if tip then graphPoint Gj Uj else graphPoint Gj Lj) =
            D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) (stop bank)) :=
          hGreal.trans (hSeam bank).symm
        obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualParallel_nearestSplice_nativeCells_blocks
          D tip bank C hρ.1 hdlo hdhi hSmall (hStop bank).1 hStopUp hJ (HG bank (some tip))
          hσ hτ hJoin hI
        exact ⟨T,U,hT.trans hSameCap,hU.trans hSameCap,hTR,hUR⟩
      · have hOpp : other = !bank := by cases other <;> cases bank <;> simp_all
        have hY : (D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) (stop bank))).im =
            (if tip then Uj else Lj) := by
          have he : (if tip then Uj else Lj) = (if tip then v else l) := by cases tip <;> rfl
          rw [hSeam bank,he]
          simp [graphPoint,Complex.mul_im]
        have hGJoin : graphPoint Gj (if tip then Uj else Lj) =
            D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip (!bank)) (stop other)) := by
          have he : (if tip then Uj else Lj) = (if tip then v else l) := by cases tip <;> rfl
          rw [he,← hOpp]
          exact (hSeam other).symm
        obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualParallel_oppositeNearestSplice_nativeCells_blocks
          D tip bank C hρ.1 hdlo hdhi hSmall (hStop bank).1 hStopUp hStopOther hJ (HG other (some tip))
          hK hi hj hσ hτ hY hGJoin hI
        exact ⟨T,U,hT.trans hOtherCap,hU.trans hOtherCap,hTR,hUR⟩
    · have hY : ∀ y ∈ Icc Lj Uj, (-sideSign tip)*(if tip then v else l)+ρ ≤ (-sideSign tip)*y :=
        fun y hy => d8MiddleBand_inwardPastStop hWidthL hWidthU hOrder tip region hNear hy
      have hYSeam : (D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip bank) (stop bank))).im =
          (if tip then v else l) := by rw [hSeam bank]; simp [graphPoint,Complex.mul_im]
      obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualParallel_middleAfterStop_nativeCells_blocks
        C hρ hSmall bank (hStop bank) hYSeam hY hI hJ hP hQ hσ hτ hK hi hj
      exact ⟨T,U,hT.trans hFrameCap,hU.trans hFrameCap,hTR,hUR⟩

end Nuttall.DeficitI
