import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitICauchyActualOwnTurnParallelNativeBlocks
import Nuttall.DeficitICauchyActualSeparatedRadialNativeBlocks
import Nuttall.DeficitICauchyActualRadialSameParentNativeBlocks
import Nuttall.DeficitICauchyActualEntryUniformCap

/-! Actual added radial-index offdiagonals on the same tip.
The native sources are the same W in all three cases: same
parent, matching turn/parallel seam, or complementary model bank. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section
namespace Nuttall.DeficitI

abbrev D8TipRadialIndex {A : Bool → Bool → CauchyAnalyticSource}
    (R : ∀ bank par, CauchyPhysicalNativeArcRefinement (A bank par)) :=
  Σ p : Bool × Bool, Fin (R p.1 p.2).cells.count

def d8TipRadialSource {A : Bool → Bool → CauchyAnalyticSource}
    (R : ∀ bank par, CauchyPhysicalNativeArcRefinement (A bank par))
    (i : D8TipRadialIndex R) : CauchyAnalyticSource :=
  (R i.1.1 i.1.2).cells.source i.2

set_option maxHeartbeats 1600000 in
theorem d8ActualSameTipRadial_allBlocks
    {q : Scales} {O : ℂ} {F : ℂ → ℂ} {dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K) (tip : Bool)
    (Vm : Option Bool → ℝ) (hVm : 0 < d8MiddleSpeedMax Vm)
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (stop : Bool → ℝ) (hStop : ∀ bank, stop bank ∈ Icc (2*(q.C₁*ρ)) q.upper)
    {A : Bool → Bool → CauchyAnalyticSource}
    (R : ∀ bank par, CauchyPhysicalNativeArcRefinement (A bank par))
    (H : ∀ bank par, (R bank par).StoppedRadialLiteral D (endpointLensUpper tip bank) par
      ρ q.c₁ q.C₁ (stop bank))
    (i j : D8TipRadialIndex R) (hij : i ≠ j)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let B := d8ActualEntryCap q dlo dhi Vm
    let S := d8TipRadialSource R
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧
      CauchyEndpointBlockRep (S i).support (S j).support (S i).point (S j).point (S j).tangent σ T ∧
      CauchyEndpointBlockRep (S j).support (S i).support (S j).point (S i).point (S i).tangent τ U := by
  intro B S
  let U₀ := (10/9 : ℝ)*dhi
  let V := d8LensTurnSpeedCap dlo
  let K := max 1 (d8LensNativeCellInverseScale dlo dhi q.C₁)⁻¹
  let c := (2*q.c₁)/U₀
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hU₀ : 0 < U₀ := mul_pos (by norm_num) hdhi
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hc : 0 < c := div_pos (mul_pos (by norm_num) q.c₁_pos) hU₀
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have hSup : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hStopUp (bank : Bool) : stop bank < q.S := (hStop bank).2.trans_lt hSup
  have hTurnParallelCap : U₀*V/2 ≤ B := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,U₀,V])
  have hSelfCap : 1/(2*(U₀*V)⁻¹) ≤ B := by
    have hh : 1/(2*(U₀*V)⁻¹) = U₀*V/2 := by
      field_simp [hU₀.ne',hV.ne'] <;> ring
    exact hh.le.trans hTurnParallelCap
  have hOppCap : K/(2*Real.pi*c) ≤ B := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,K,U₀,c])
  have hOppBank (b₁ b₂ : Bool) (h : b₁ ≠ b₂) :
      endpointLensUpper tip b₁ ≠ endpointLensUpper tip b₂ := by
    cases tip <;> cases b₁ <;> cases b₂ <;>
      simp_all [endpointLensUpper,Bool.xor]
  obtain ⟨⟨b₁,p₁⟩,i⟩ := i
  obtain ⟨⟨b₂,p₂⟩,j⟩ := j
  by_cases hb : b₁ = b₂
  · subst b₂
    by_cases hp : p₁ = p₂
    · subst p₂
      have hCell : i ≠ j := by intro h; exact hij (by cases h; rfl)
      obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualRadial_sameParent_nativeCells_blocks (R b₁ p₁)
        D (endpointLensUpper tip b₁) p₁ hρ hdlo hdhi hSmall (hStop b₁).1
        (hStopUp b₁) (H b₁ p₁) hCell hσ hτ
      exact ⟨T,U,hT.trans hSelfCap,hU.trans hSelfCap,hTR,hUR⟩
    · cases p₁ <;> cases p₂
      · exact (hp rfl).elim
      · have hI := (H b₁ false).nativeCell i
        have hJ := (H b₁ true).nativeCell j
        have hi := hI.boundedParameterInterval
        have hj := hJ.boundedParameterInterval
        obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOwnTurnParallel_nativeCells_blocks
          D (endpointLensUpper tip b₁) hρ hdlo hdhi hSmall (hStop b₁).1 (hStopUp b₁)
          hi.1 hj.1 hσ hτ hI hJ hi.2 hj.2
        exact ⟨T,U,hT.trans hTurnParallelCap,hU.trans hTurnParallelCap,hTR,hUR⟩
      · have hI := (H b₁ true).nativeCell i
        have hJ := (H b₁ false).nativeCell j
        have hi := hI.boundedParameterInterval
        have hj := hJ.boundedParameterInterval
        obtain ⟨U,T,hU,hT,hUR,hTR⟩ := d8ActualOwnTurnParallel_nativeCells_blocks
          D (endpointLensUpper tip b₁) hρ hdlo hdhi hSmall (hStop b₁).1 (hStopUp b₁)
          hj.1 hi.1 hτ hσ hJ hI hj.2 hi.2
        exact ⟨T,U,hT.trans hTurnParallelCap,hU.trans hTurnParallelCap,hTR,hUR⟩
      · exact (hp rfl).elim
  · have hI := (H b₁ p₁).nativeCell i
    have hJ := (H b₂ p₂).nativeCell j
    have hi := (H b₁ p₁).length_le_nativeScale i hρ hC hdlo hdhi
    have hj := (H b₂ p₂).length_le_nativeScale j hρ hC hdlo hdhi
    have hM (bank par : Bool) (l : Fin (R bank par).cells.count) :
        ((R bank par).cells.source l).closedSource ⊆
          (D.Z ∘ lensTransition ρ q.c₁ q.C₁ (endpointLensUpper tip bank)) '' Icc (q.C₁*ρ) q.S :=
      ((H bank par).source_subset_literalModel l hρ hC hdlo hdhi hSmall (hStop bank)).trans
        (Set.image_mono (Icc_subset_Icc_right hSup.le))
    have h := hOppBank b₁ b₂ hb
    cases h₁ : endpointLensUpper tip b₁ <;> cases h₂ : endpointLensUpper tip b₂
    · exact (h (h₁.trans h₂.symm)).elim
    · obtain ⟨U,T,hU,hT,hUR,hTR⟩ := d8ActualOppositeRadialBanks_nativeCells_blocks
        D hρ hdhi hSmall hJ hI (by simpa only [h₂] using hM b₂ p₂ j)
        (by simpa only [h₁] using hM b₁ p₁ i) hτ hσ hK hj hi
      exact ⟨T,U,hT.trans hOppCap,hU.trans hOppCap,hTR,hUR⟩
    · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOppositeRadialBanks_nativeCells_blocks
        D hρ hdhi hSmall hI hJ (by simpa only [h₁] using hM b₁ p₁ i)
        (by simpa only [h₂] using hM b₂ p₂ j) hσ hτ hK hi hj
      exact ⟨T,U,hT.trans hOppCap,hU.trans hOppCap,hTR,hUR⟩
    · exact (h (h₁.trans h₂.symm)).elim

end Nuttall.DeficitI
