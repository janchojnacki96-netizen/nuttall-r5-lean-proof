import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyNativeCellTouchingBlock

/-! True ordered middle pieces on their exact native arclength.
On the same bank this handles lower splice/central/upper splice,
including a shared height and actual contact. The original source
tangent and orientation are never reversed by the proof. -/

open Complex Set MeasureTheory

noncomputable section

namespace Nuttall.DeficitI.CauchyNativeParentArcCell

set_option maxHeartbeats 800000 in
theorem orderedPhysicalGraphs_blocks
    {A B : CauchyAnalyticSource} {γ v μ w : ℝ → ℂ} {g h : ℝ → ℝ}
    {L M a b κ κ' ℓ m lo hi lo' hi' V U : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ ℓ)
    (K : CauchyNativeParentArcCell B μ w M b κ' m)
    (HJ : CauchyPhysicalGraphHeightBudget γ g L lo hi V)
    (HK : CauchyPhysicalGraphHeightBudget μ h M lo' hi' U)
    (hOrder : hi ≤ lo')
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let c := min V⁻¹ U⁻¹
    ∃ T S : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖S‖ ≤ 1/(2*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ S := by
  intro c
  have hc : 0 < c := lt_min (inv_pos.mpr HJ.speed_pos) (inv_pos.mpr HK.speed_pos)
  have hJ := J.boundedParameterInterval
  have hK := K.boundedParameterInterval
  apply J.touchingBlocks_actual K true false hσ hτ hc
  intro s hs t ht
  let s' := ℓ-s
  have hs' : s' ∈ Icc 0 ℓ := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hsA : s' ∈ A.support := J.support.symm ▸ hs'
  have htB : t ∈ B.support := K.support.symm ▸ ht
  have hPa := J.parentParameter_mem s' hsA
  have hPb := K.parentParameter_mem t htB
  have hSa : s ≤ L-(a+s') := by dsimp only [s']; linarith only [hJ.2]
  have hTb : t ≤ b+t := by linarith only [hK.1]
  have hJrate : V⁻¹*s ≤ hi-(γ (a+s')).im := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ HJ.speed_pos).2
    simpa only [mul_comm] using hSa.trans (HJ.fromRight _ hPa)
  have hKrate : U⁻¹*t ≤ (μ (b+t)).im-lo' := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ HK.speed_pos).2
    simpa only [mul_comm] using hTb.trans (HK.fromLeft _ hPb)
  change c*(s+t) ≤ ‖A.point s'-B.point t‖
  rw [J.point hsA,K.point htB,norm_sub_rev]
  calc
    _ = c*s+c*t := by ring
    _ ≤ V⁻¹*s+U⁻¹*t :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1)
    _ ≤ (hi-(γ (a+s')).im)+((μ (b+t)).im-lo') := add_le_add hJrate hKrate
    _ ≤ (μ (b+t)-γ (a+s')).im := by rw [Complex.sub_im]; linarith only [hOrder]
    _ ≤ _ := Complex.im_le_norm _

end Nuttall.DeficitI.CauchyNativeParentArcCell
