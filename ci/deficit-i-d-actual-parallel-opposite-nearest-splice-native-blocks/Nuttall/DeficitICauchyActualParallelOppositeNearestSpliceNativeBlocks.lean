import Nuttall.DeficitICauchyLensParallelJoinedOpposite
import Nuttall.DeficitICauchyActualOppositeMiddleSameHeightNativeBlocks

/-! The exact nearest splice of the other bank starts (on the lower
tip) or ends (on the upper tip) at the shared actual stopping height.
The two actual stop points lie on different model horizontal lines.
Their inherited lateral reserve is not replaced by a nonzero height
gap at the seam. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 1000000 in
theorem d8ActualParallel_oppositeNearestSplice_nativeCells_blocks
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop other : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K) (tip bank : Bool)
    (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    (hOther : other ∈ Icc (2*(q.C₁*ρ)) q.S)
    {A B : CauchyAnalyticSource} {G w : ℝ → ℂ} {g : ℝ → ℝ}
    {M a b κ κ' ℓ m lo hi VG K : ℝ}
    (J : CauchyNativeParentArcCell B G w M b κ' m)
    (HG : CauchyPhysicalGraphHeightBudget G g M lo hi VG)
    (hK : 1 ≤ K) (hℓ : ℓ ≤ K*ρ) (hm : m ≤ ρ)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tip bank
    let d := q.C₁*ρ
    let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength u (2*d) stop
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      u (2*d) (d/2) q.S
    let v := cauchyCurveArclengthTangent u (2*d) (d/2) q.S
    let Z₀ := D.Z (lensHorizontal (q.c₁*ρ) j stop)
    let y₀ := if tip then hi else lo
    let c := ((2*q.c₁)/((10/9 : ℝ)*dhi))/(1+d8LensTurnSpeedCap dlo/q.my+VG)
    Z₀.im = y₀ →
    graphPoint g y₀ = D.Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip (!bank)) other) →
    CauchyNativeParentArcCell A P v L a κ ℓ →
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K/(2*Real.pi*c) ∧ ‖U‖ ≤ K/(2*Real.pi*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  intro j d u L P v Z₀ y₀ c hSeam hOtherSeam W
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have HP := D.regular_lensParallel j hρ q.c₁_pos hC hSmall hdlo hdhi hLower hUpper
  have hV : 0 < d8LensTurnSpeedCap dlo := by unfold d8LensTurnSpeedCap; positivity
  have hc : 0 < c := by
    dsimp only [c]
    positivity [q.c₁_pos,q.my_pos,HG.speed_pos]
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hm' : m ≤ K*ρ := hm.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hρ.le)
  apply W.separatedBlocks_scale J hσ hτ hρ hK₀ hc hℓ hm'
  intro z hz o ho
  rw [W.closedSource_eq_chartImage] at hz
  rw [J.closedSource_eq_chartImage] at ho
  obtain ⟨s,hs,rfl⟩ := hz
  obtain ⟨t,ht,rfl⟩ := ho
  have hPs := W.parentParameter_mem s (W.support.symm ▸ hs)
  have hGt := J.parentParameter_mem t (J.support.symm ▸ ht)
  let r := cauchyCurveArclengthInv u (2*d) (d/2) q.S (a+s)
  have hr : r ∈ Icc (2*(q.C₁*ρ)) stop := HP.inverse_mem hPs
  let y := (G (b+t)).im
  have hy : y ∈ Icc lo hi := HG.band _ hGt
  have hG : G (b+t) = graphPoint g y := HG.onGraph _ hGt
  have hy₀ : y₀ ∈ Icc lo hi := by
    have hle := hy.1.trans hy.2
    cases tip
    · exact ⟨le_rfl,hle⟩
    · exact ⟨hle,le_rfl⟩
  have hYS : 0 ≤ (-sideSign tip)*(y-Z₀.im) := by
    rw [hSeam]
    cases tip
    · simpa [sideSign,y₀] using sub_nonneg.mpr hy.1
    · simpa [sideSign,y₀,neg_sub] using sub_nonneg.mpr hy.2
  have hLip : |g y-g Z₀.im| ≤ VG*|y-Z₀.im| := by
    rw [hSeam]
    have H := Complex.abs_re_le_norm (graphPoint g y-graphPoint g y₀)
    have hRe : (graphPoint g y-graphPoint g y₀).re = g y-g y₀ := by
      simp [graphPoint,Complex.mul_re]
    rw [hRe] at H
    exact H.trans (HG.originalChord y hy y₀ hy₀)
  have hBank : endpointLensUpper tip (!bank) = !j := by cases tip <;> cases bank <;> rfl
  have hJoin : graphPoint g Z₀.im = D.Z (lensHorizontal (q.c₁*ρ) (!j) other) := by
    rw [hSeam,hOtherSeam,hBank]
  change c*ρ ≤ ‖P (a+s)-G (b+t)‖
  rw [hG,norm_sub_rev]
  have he : c*ρ = ((2*(q.c₁*ρ))/((10/9 : ℝ)*dhi))/(1+d8LensTurnSpeedCap dlo/q.my+VG) := by
    dsimp only [c]
    ring
  rw [he]
  exact PhysicalEndpointInverseCertificate.parallel_physicalGraphOpposite_distance g D q tip bank C
    rfl hρ hC hSmall hdlo hdhi hr hUpper hOther HG.speed_pos.le hJoin hYS hLip

end Nuttall.DeficitI
