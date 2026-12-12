import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyNativeCellTouchingBlock
import Nuttall.DeficitICauchyActualNativeRefinementConstructors

/-! The real nearest parallel/splice interface. A lower splice starts
at the stop, an upper splice ends there, because its native coordinate
still increases with physical height. Coordinate flips below are only
in the Schur distance from the seam. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualParallel_nearestSplice_nativeCells_blocks
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K) (tip bank : Bool)
    (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S)
    {A B : CauchyAnalyticSource} {G w : ℝ → ℂ} {g : ℝ → ℝ}
    {M a b κ κ' ℓ m lo hi VG : ℝ}
    (J : CauchyNativeParentArcCell B G w M b κ' m)
    (HG : CauchyPhysicalGraphHeightBudget G g M lo hi VG)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let j := endpointLensUpper tip bank
    let d := q.C₁*ρ
    let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength u (2*d) stop
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      u (2*d) (d/2) q.S
    let v := cauchyCurveArclengthTangent u (2*d) (d/2) q.S
    let Z₀ := D.Z (lensHorizontal (q.c₁*ρ) j stop)
    let c := min (q.my/d8LensTurnSpeedCap dlo) VG⁻¹
    (if tip then graphPoint g hi else graphPoint g lo) = Z₀ →
    CauchyNativeParentArcCell A P v L a κ ℓ →
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
      CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
      CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U := by
  intro j d u L P v Z₀ c hSeam W
  obtain ⟨_,hV,hP⟩ := D.parallel_actualStop_heightRate tip bank C hρ hdlo hdhi hSmall hLower hUpper
  have hWb := W.boundedParameterInterval
  have hJb := J.boundedParameterInterval
  have hc : 0 < c := lt_min (div_pos q.my_pos hV) (inv_pos.mpr HG.speed_pos)
  apply W.touchingBlocks_actual J true tip hσ hτ hc
  intro s hs t ht
  let s' := cauchyEndpointFlip ℓ true s
  let t' := cauchyEndpointFlip m tip t
  have hs' : s' ∈ Icc 0 ℓ := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have ht' : t' ∈ Icc 0 m := by
    cases tip
    · exact ht
    · exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hsA : s' ∈ A.support := W.support.symm ▸ hs'
  have htB : t' ∈ B.support := J.support.symm ▸ ht'
  have hPa := W.parentParameter_mem s' hsA
  have hGb := J.parentParameter_mem t' htB
  have hSP : s ≤ L-(a+s') := by
    change s ≤ L-(a+(ℓ-s))
    linarith only [hWb.2]
  let η := -sideSign tip
  have hGP : (q.my/d8LensTurnSpeedCap dlo)*s ≤ η*(Z₀.im-(P (a+s')).im) :=
    (mul_le_mul_of_nonneg_left hSP (div_nonneg q.my_pos.le hV.le)).trans (hP _ hPa)
  have hGG : VG⁻¹*t ≤ η*((G (b+t')).im-Z₀.im) := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ HG.speed_pos).2
    have hIm (y : ℝ) : (graphPoint g y).im = y := by simp [graphPoint,Complex.mul_im]
    cases tip
    · have hz : Z₀.im = lo := by
        change graphPoint g lo = Z₀ at hSeam
        simpa only [hIm] using (congrArg Complex.im hSeam).symm
      have hh := HG.fromLeft _ hGb
      have hη : η = 1 := by simp [η,sideSign]
      change b+t ≤ VG*((G (b+t')).im-lo) at hh
      rw [hη,one_mul,hz,mul_comm _ VG]
      linarith only [hh,hJb.1]
    · have hz : Z₀.im = hi := by
        change graphPoint g hi = Z₀ at hSeam
        simpa only [hIm] using (congrArg Complex.im hSeam).symm
      have hh := HG.fromRight _ hGb
      have hle : t ≤ M-(b+t') := by
        change t ≤ M-(b+(m-t))
        linarith only [hJb.2]
      have hη : η = -1 := by simp [η,sideSign]
      calc
        t ≤ M-(b+t') := hle
        _ ≤ VG*(hi-(G (b+t')).im) := hh
        _ = _ := by rw [hη,hz]; ring
  have hN : η*((G (b+t')).im-(P (a+s')).im) ≤ ‖P (a+s')-G (b+t')‖ := by
    rw [← Complex.sub_im,norm_sub_rev (P (a+s')) (G (b+t'))]
    have hη : η = 1 ∨ η = -1 := by cases tip <;> simp [η,sideSign]
    rcases hη with he|he
    · rw [he,one_mul]
      exact Complex.im_le_norm _
    · rw [he,neg_one_mul]
      exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  change c*(s+t) ≤ ‖A.point s'-B.point t'‖
  rw [W.point hsA,J.point htB]
  calc
    _ = c*s+c*t := by ring
    _ ≤ (q.my/d8LensTurnSpeedCap dlo)*s+VG⁻¹*t :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.1)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1)
    _ ≤ η*(Z₀.im-(P (a+s')).im)+η*((G (b+t')).im-Z₀.im) := add_le_add hGP hGG
    _ = η*((G (b+t')).im-(P (a+s')).im) := by ring
    _ ≤ _ := hN

end Nuttall.DeficitI
