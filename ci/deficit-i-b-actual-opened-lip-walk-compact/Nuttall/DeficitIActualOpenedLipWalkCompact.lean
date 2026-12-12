import Nuttall.DeficitILensOpenedLipWalkCoverage
import Nuttall.DeficitILensCommonCollar

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open LensActualEndpointSupport LensHorizontalOverlap
noncomputable section

/-- Compactness of one literal finite opened physical lip. The
model ray/turn/parallel pieces are the three actual compact images,
the chart inverse is continuous on their genuine disk, and the
middle is its actual joined horizontal graph. The two original
corner equalities identify the exact walk, rather than extending a
chart beyond its admissible physical support. -/
theorem actual_opened_lip_walk_isCompact
    {Q : Scales} {AL AU : ℂ}
    {FL FL₁ FL₂ FU FU₁ FU₂ ZL ZL₁ ZU ZU₁ : ℂ→ℂ}
    (DL : Chart Q AL FL FL₁ FL₂ ZL ZL₁ (-1))
    (DU : Chart Q AU FU FU₁ FU₂ ZU ZU₁ 1)
    (right : Bool) (joined : ℝ→ℝ)
    {ρ aL bL yL yU aU bU : ℝ}
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hStartL₀ : 0<aL) (hStartL : aL≤Q.C₁*ρ) (hStopL : 2*(Q.C₁*ρ)≤bL) (hCapL : bL≤Q.S)
    (hStartU₀ : 0<aU) (hStartU : aU≤Q.C₁*ρ) (hStopU : 2*(Q.C₁*ρ)≤bU) (hCapU : bU≤Q.S)
    (hY : yL<yU) (hJc : ContinuousOn joined (Icc yL yU))
    (hJoinL : ZL (lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) bL) = graphPoint joined yL)
    (hJoinU : ZU (lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) bU) = graphPoint joined yU) :
    let lower := ZL ∘ lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper false right)
    let upper := ZU ∘ lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper true right)
    IsCompact (openedLipWalk lower (graphPoint joined) upper aL bL yL yU aU bU ''
      Icc 0 ((bL-aL)+(yU-yL)+(bU-aU))) := by
  intro lower upper
  have hC : 0<Q.C₁ := Q.c₁_pos.trans_le (by linarith only [hSmall,Q.c₁_pos])
  have hm : 0<Q.c₁*ρ := mul_pos Q.c₁_pos hρ
  have hdm := mul_le_mul_of_nonneg_right hSmall hρ.le
  have hModel (side : Bool) (start stop : ℝ) :
      IsCompact (modelSupport ρ Q.c₁ Q.C₁ start stop side) := by
    let R := lensRay side '' Icc start (Q.C₁*ρ)
    let T := lensTransition ρ Q.c₁ Q.C₁ side '' Icc (Q.C₁*ρ) (2*(Q.C₁*ρ))
    let P := lensHorizontal (Q.c₁*ρ) side '' Icc (2*(Q.C₁*ρ)) stop
    have hR : IsCompact R := isCompact_Icc.image_of_continuousOn
      (fun r _ => (lensRay_jet side r).1.continuousAt.continuousWithinAt)
    have hT : IsCompact T := isCompact_Icc.image_of_continuousOn
      (fun r hr => (lensTransition_jet ⟨hρ,Q.c₁_pos,hC,hSmall,hr.1,hr.2⟩ side).1.continuousAt.continuousWithinAt)
    have hP : IsCompact P := isCompact_Icc.image_of_continuousOn (fun r hr =>
      (lensHorizontal_jet (Q.c₁*ρ) r side hm.le (by nlinarith only [hm,hdm,hr.1])).1.continuousAt.continuousWithinAt)
    exact (hR.union hT).union hP
  have hZL : ContinuousOn ZL (closedBall (0:ℂ) Q.S) :=
    fun p hp => (DL.inverse p hp).1.continuousAt.continuousWithinAt
  have hZU : ContinuousOn ZU (closedBall (0:ℂ) Q.S) :=
    fun p hp => (DU.inverse p hp).1.continuousAt.continuousWithinAt
  let jL := endpointLensUpper false right
  let jU := endpointLensUpper true right
  have hDiskL := (modelSupport_connected_disk_guards jL hρ Q.c₁_pos hC hSmall
    hStartL₀ hStartL hStopL hCapL).1
  have hDiskU := (modelSupport_connected_disk_guards jU hρ Q.c₁_pos hC hSmall
    hStartU₀ hStartU hStopU hCapU).1
  have hLipL := (hModel jL aL bL).image_of_continuousOn
    (hZL.mono (fun z hz => (hDiskL hz).1))
  have hLipU := (hModel jU aU bU).image_of_continuousOn
    (hZU.mono (fun z hz => (hDiskU hz).1))
  have hG : ContinuousOn (graphPoint joined) (Icc yL yU) := by
    change ContinuousOn (fun y : ℝ => (joined y:ℂ)+(y:ℂ)*I) (Icc yL yU)
    exact (Complex.continuous_ofReal.comp_continuousOn hJc).add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hMid := isCompact_Icc.image_of_continuousOn hG
  have hWalk : openedLipWalk lower (graphPoint joined) upper aL bL yL yU aU bU ''
      Icc 0 ((bL-aL)+(yU-yL)+(bU-aU)) =
      (ZL '' modelSupport ρ Q.c₁ Q.C₁ aL bL jL) ∪
        (graphPoint joined '' Icc yL yU) ∪
        (ZU '' modelSupport ρ Q.c₁ Q.C₁ aU bU jU) :=
    actual_opened_lip_walk_image right ZL ZU joined hρ Q.c₁_pos hSmall hStartL hStopL hStartU hStopU
      hY hJoinL hJoinU
  rw [hWalk]
  exact (hLipL.union hMid).union hLipU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_opened_lip_walk_isCompact
