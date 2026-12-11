import Nuttall.DeficitICauchyActualEntryUniformCap
import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitICauchyActualOppositeFrameRadialBlocks
import Nuttall.DeficitICauchyActualOwnFrameOuterRadialBlocks
import Nuttall.DeficitICauchyActualOwnCollarRadialBlocks
import Nuttall.DeficitICauchyActualOwnCollarOppositeRadialBlocks

/-! Actual frame↔added radial dispatch. Opposite physical tips,
own circle/ray, matching collar, and opposite collar use their
different proved quantitative kernels, on the same native cell. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section
namespace Nuttall.DeficitI

set_option maxHeartbeats 2400000 in
theorem d8ActualFrameRadial_nativeBlocks
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ b : ℝ} (tip : Bool)
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip F q.R q.S dlo dhi q.K)
    (C : Chart q (E tip).chart.tip Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (hIm : ∀ f, (E f).chart.tip.im = sideSign f*b)
    (ho : ∀ f, (E f).o = if f then I else -I)
    (hρE : ∀ f, (E f).ρ = ρ)
    (hCapE : ∀ f, (E f).C ≤ max 1 ((9/8 : ℝ)*q.V*q.C₁))
    (hReach : ∀ f, (E f).radialReach ≤ b) (hDepth : q.V*q.S ≤ b)
    (hGap : ρ ≤ q.V*(q.S-q.upper))
    (hLin : (E tip).chart.linear = D.Z₁ 0) (hZ : (E tip).chart.Z = D.Z)
    (hCollar : ∀ j, ((E tip).collar j).stop = q.C₁*(E tip).ρ)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*q.c₁ ≤ q.C₁) (hCbig : 2*dhi ≤ q.C₁)
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (bank par : Bool) {stop : ℝ} (hStop : stop ∈ Icc (2*(q.C₁*ρ)) q.upper)
    (H : W.StoppedRadialLiteral D (endpointLensUpper tip bank) par ρ q.c₁ q.C₁ stop)
    (i : Fin W.cells.count) (frame : Bool) (p : CauchyLensEndpointPiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let K := d8ActualEntryCap q dlo dhi Vm
    let S := (E frame).analyticSource p
    let Q := W.cells.source i
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K ∧ ‖U‖ ≤ K ∧
      CauchyEndpointBlockRep S.support Q.support S.point Q.point Q.tangent σ T ∧
      CauchyEndpointBlockRep Q.support S.support Q.point S.point S.tangent τ U := by
  intro K S Q
  let k := max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹
  let CE := max 1 ((9/8 : ℝ)*q.V*q.C₁)
  let j := endpointLensUpper tip bank
  let U₀ := (10/9 : ℝ)*dhi
  let V := d8LensTurnSpeedCap dlo
  let η := min 1 (q.c₁/U₀)
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hK : 1 ≤ k := le_max_left _ _
  have hk : 0 ≤ k := zero_le_one.trans hK
  have hη : 0 < η := lt_min zero_lt_one (div_pos q.c₁_pos (mul_pos (by norm_num) hdhi))
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hStopUp := hStop.2.trans_lt hSup
  have hI := H.nativeCell i
  have hi := H.length_le_nativeScale i hρ hC hdlo hdhi
  have hModelU := H.source_subset_literalModel i hρ hC hdlo hdhi hSmall hStop
  have hModelS : Q.closedSource ⊆
      (D.Z ∘ lensTransition ρ q.c₁ q.C₁ j) '' Icc (q.C₁*ρ) q.S :=
    hModelU.trans (Set.image_mono (Icc_subset_Icc_right hSup.le))
  have hOppCap (f : Bool) : k*(E f).C ≤ K :=
    (mul_le_mul_of_nonneg_left (hCapE f) hk).trans
      (d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,k,CE]))
  have hOwnCap (f : Bool) : 2*k*(E f).C ≤ K :=
    (mul_le_mul_of_nonneg_left (hCapE f) (mul_nonneg (by norm_num) hk)).trans
      (d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,k,CE]))
  have hOtherCap (f : Bool) : η⁻¹*k*(E f).C ≤ K :=
    (mul_le_mul_of_nonneg_left (hCapE f) (mul_nonneg (inv_pos.mpr hη).le hk)).trans
      (d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,k,CE,U₀,η]))
  have hTurnCap : U₀*V/2 ≤ K :=
    d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,U₀,V])
  have hParCap : U₀*V/(2*Real.pi) ≤ K :=
    d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm (by simp [d8ActualEntryBudgets,U₀,V])
  by_cases hSame : frame = tip
  · subst frame
    have hρtip := hρE tip
    have hi' : W.length ≤ k*(E tip).ρ := by simpa only [hρtip] using hi
    have hSelf : Q.closedSource ⊆
        (D.Z ∘ lensTransition (E tip).ρ q.c₁ q.C₁ j) '' Icc (q.C₁*(E tip).ρ) q.S := by
      simpa only [hρtip] using hModelS
    have hLiteral : W.StoppedRadialLiteral D j par (E tip).ρ q.c₁ q.C₁ stop := by
      simpa only [hρtip] using H
    have hI' := hLiteral.nativeCell i
    have hi'Bounds := hI'.boundedParameterInterval
    have hLo : 2*(q.C₁*(E tip).ρ) ≤ stop := by simpa only [hρtip] using hStop.1
    rcases p with p|p
    · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnFrame_outerRadialCell_blocks
        (E tip) (q := q) D hLin hdhi hCbig hSmall j hI' hSelf hK hi' (some p) hσ hτ
      exact ⟨T,U,hT.trans (hOwnCap tip),hU.trans (hOwnCap tip),hTR,hUR⟩
    · cases p with
      | none =>
        obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnFrame_outerRadialCell_blocks
          (E tip) (q := q) D hLin hdhi hCbig hSmall j hI' hSelf hK hi' none hσ hτ
        exact ⟨T,U,hT.trans (hOwnCap tip),hU.trans (hOwnCap tip),hTR,hUR⟩
      | some f =>
        by_cases hf : f = j
        · subst f
          cases par
          · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnCollar_nativeTurnCell_blocks
              (E tip) j (q := q) D hZ (hCollar j) hdlo hdhi hSmall (hLo.trans_lt hStopUp)
              hi'Bounds.1 hσ hτ hI' hi'Bounds.2
            exact ⟨T,U,hT.trans hTurnCap,hU.trans hTurnCap,hTR,hUR⟩
          · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnCollar_nativeParallelCell_blocks
              (E tip) j (q := q) D hZ (hCollar j) hdlo hdhi hSmall hLo hStopUp
              hi'Bounds.1 hσ hτ hI' hi'Bounds.2
            exact ⟨T,U,hT.trans hParCap,hU.trans hParCap,hTR,hUR⟩
        · have hf' : Bool.not f = j := by
            cases f <;> cases tip <;> cases bank <;> simp_all [j,endpointLensUpper,Bool.xor]
          have hB : Q.closedSource ⊆
              (D.Z ∘ lensTransition (E tip).ρ q.c₁ q.C₁ (!f)) '' Icc (q.C₁*(E tip).ρ) q.S := by
            rw [hf']
            exact hSelf
          obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnCollar_oppositeRadialCell_blocks
            (E tip) f (q := q) D hZ (hCollar f) hdhi hSmall hI' hB hK hi' hσ hτ
          exact ⟨T,U,hT.trans (hOtherCap tip),hU.trans (hOtherCap tip),hTR,hUR⟩
  · have hE : (E frame).chart.tip.im = (-sideSign tip)*b := by
      rw [hIm]
      cases tip <;> cases frame <;> simp_all [sideSign]
    have hO : 0 ≤ (-sideSign tip)*(E frame).o.im := by
      rw [ho]
      cases tip <;> cases frame <;> simp_all [sideSign]
    obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOppositeFrame_radialCell_blocks (E frame)
      tip bank C (hIm tip) hE hO (hReach frame) hDepth hρ (hρE frame) hGap
      hI hModelU hK hi p hσ hτ
    exact ⟨T,U,hT.trans (hOppCap frame),hU.trans (hOppCap frame),hTR,hUR⟩

end Nuttall.DeficitI
