import Nuttall.DeficitICauchyActualRadialMiddleIndexedDispatch
import Nuttall.DeficitICauchyActualFrameRadialIndexedDispatch
import Nuttall.DeficitICauchyActualMiddleFullIndexProjection
import Nuttall.DeficitICauchyActualFrameMiddleBlocks
import Nuttall.DeficitICauchyActualStoppedFrameBlockAssignment
import Nuttall.DeficitICauchyActualStoppedFrameLocalReachCap

/-! Actual full stopped-contour offdiagonal assignment on the one
dependent native arclength index. Every case is constructed from
the verified true geometric families, not supplied as pair data. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
noncomputable section
namespace Nuttall.DeficitI

private def d8ActualNativePairBound (A B : CauchyAnalyticSource) (K : ℝ) (σ τ : ℂ) : Prop :=
  ∃ T U : CauchyArcOp, ‖T‖ ≤ K ∧ ‖U‖ ≤ K ∧
    CauchyEndpointBlockRep A.support B.support A.point B.point B.tangent σ T ∧
    CauchyEndpointBlockRep B.support A.support B.point A.point A.tangent τ U

set_option maxHeartbeats 3200000 in
theorem d8ActualStoppedContour_offdiagAssignment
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
    (σ : D8StoppedContourIndex D8StoppedLipParent → ℂ) (hσ : ∀ p, ‖σ p‖ = 1) :
    let K := d8ActualEntryCap q dlo dhi Vm
    let RR := CauchyPhysicalNativeCells.stoppedContourParents E M (fun bank j => (R bank j).cells)
    let A := CauchyPhysicalNativeCells.physicalSource RR
    ∀ i j : CauchyPhysicalNativeCells.Index RR, i ≠ j → ∃ T : CauchyArcOp,
      ‖T‖ ≤ K ∧ CauchyEndpointBlockRep (A i).support (A j).support
        (A i).point (A j).point (A j).tangent (σ j.1) T := by
  intro K RR A
  let c := 2*min (q.c₁/q.M) 1
  have hMp : 0 < q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  have hc : 0 < c := mul_pos (by norm_num) (lt_min (div_pos q.c₁_pos hMp) zero_lt_one)
  obtain ⟨hρ',hCircleGap,hEarly,_,_,hOpp,hOppBoth,hWidth⟩ :=
    d8OperatorRhoMax_allClearances q hρ
  have hLWidth : ρ ≤ r-l := by rw [hWidthL]; exact hWidth
  have hUWidth : ρ ≤ v-u := by rw [hWidthU]; exact hWidth
  have hLO : l ≤ r := by linarith only [hLWidth,hρ'.1]
  have hUO : u ≤ v := by linarith only [hUWidth,hρ'.1]
  let Cf := max 1 ((9/8 : ℝ)*q.V*q.C₁)
  have hAt : (E true).chart.tip.im = b := by
    rw [hA]; simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have hBt : (E false).chart.tip.im = -b := by
    rw [hB]; simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have hIm (f : Bool) : (E f).chart.tip.im = sideSign f*b := by
    cases f
    · simpa [sideSign] using hBt
    · simpa [sideSign] using hAt
  have hO (f : Bool) : (E f).o = if f then I else -I := by cases f; exact hoL; exact hoU
  have hρE (f : Bool) : (E f).ρ = ρ := by cases f; exact hρL; exact hρU
  obtain ⟨_,hρbU,hρbL,_⟩ := d8ActualStoppedFrames_exact_block_reach E U L DU DL hAt hBt
    hoU hoL hLinU hLinL hρU hρL hCollarU hCollarL hdhi hCbig hρ' hDepth
  have hCU' := d8ActualStoppedFrame_localReachAndCap (E true) U DU hLinU hCU
    hρU hρ' (by simpa only [hρU] using hρbU) hCollarU hDepth
  have hCL' := d8ActualStoppedFrame_localReachAndCap (E false) L DL hLinL hCL
    hρL hρ' (by simpa only [hρL] using hρbL) hCollarL hDepth
  have hCapE (f : Bool) : (E f).C ≤ Cf := by cases f; exact hCL'.1; exact hCU'.1
  have hReach (f : Bool) : (E f).radialReach ≤ b := by cases f; exact hCL'.2; exact hCU'.2
  have hCapF : Cf ≤ K := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,Cf])
  have hCapFF : 104*Cf ≤ K := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,Cf])
  have hCapM : d8MiddleOperatorCap Vm c ≤ K := d8ActualEntryCap_le_of_mem q hdlo hdhi Vm hVm
    (by simp [d8ActualEntryBudgets,c])
  have hFF := d8ActualStoppedFrames_native_blockAssignment E U L DU DL hA hB hoU hoL
    hLinU hLinL hCU hCL hρU hρL hCollarU hCollarL hdhi hCbig hρ' hDepth
    (fun p => σ (.inl p)) (fun p => hσ (.inl p))
  let Z := fun f : Bool => if f then U.Z else L.Z
  let Z₁ := fun f : Bool => if f then U.Z₁ else L.Z₁
  let F := fun f : Bool => if f then (fun z => FU (z-(E true).chart.tip))
    else (fun z => FL (z-(E false).chart.tip))
  let F₁ := fun f : Bool => if f then FU₁ else FL₁
  let F₂ := fun f : Bool => if f then FU₂ else FL₂
  have hCharts (f : Bool) :
      Chart q (E f).chart.tip (F f) (F₁ f) (F₂ f) (Z f) (Z₁ f) (if f then 1 else -1) := by
    cases f
    · exact DL
    · exact DU
  have hZ (f : Bool) : (E f).chart.Z = Z f := by cases f; exact hZL; exact hZU
  have hCollar (f j : Bool) : ((E f).collar j).stop = q.C₁*ρ := by
    cases f
    · exact hCollarL j
    · exact hCollarU j
  have hFM (frame : Bool) (p : CauchyLensEndpointPiece) (j : D8MiddleNativeIndex R)
      {σ₀ τ₀ : ℂ} (hσ₀ : ‖σ₀‖ = 1) (hτ₀ : ‖τ₀‖ = 1) :
      d8ActualNativePairBound ((E frame).analyticSource p) (d8MiddleNativeSource R j) K σ₀ τ₀ := by
    obtain ⟨⟨bank,k⟩,j⟩ := j
    let G := d8MiddleGraphFn (gL bank) (gC bank) (gU bank) k
    have hG := d8MiddleNativeSource_closed_subset_labeledGraph R hLabels
      (⟨(bank,k),j⟩ : D8MiddleNativeIndex R)
    have hI : (d8MiddleNativeSource R ⟨(bank,k),j⟩).closedSource ⊆ graphPoint G '' Icc l v :=
      hG.trans (Set.image_mono (d8MiddleBand_subset_cover hLO hOrder hUO k))
    obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8ActualFrameMiddle_nativeBlocks E G hCharts
      hAt hBt hoU hoL hZ hρE hCollar hρ' hBand hCircleGap hEarly
      ((R bank (.inr k)).chart j) hI (hLength bank k) frame p hσ₀ hτ₀
    exact ⟨T,V,hT.trans ((hCapE frame).trans hCapF),hV.trans ((hCapE frame).trans hCapF),hTR,hVR⟩
  have hFR (f : Bool) (p : CauchyLensEndpointPiece) (tip : Bool)
      (j : D8TipRadialIndex (fun bank par => R bank (.inl (tip,par))))
      {σ₀ τ₀ : ℂ} (hσ₀ : ‖σ₀‖ = 1) (hτ₀ : ‖τ₀‖ = 1) :
      d8ActualNativePairBound ((E f).analyticSource p)
        (d8TipRadialSource (fun bank par => R bank (.inl (tip,par))) j) K σ₀ τ₀ := by
    obtain ⟨⟨bank,par⟩,j⟩ := j
    cases tip
    · exact d8ActualFrameRadial_nativeBlocks E false L DL hIm hO hρE hCapE hReach hDepth hOpp
        hLinL hZL (fun t => by rw [hCollarL t,hρL]) Vm hVm hρ'.1 hdlo hdhi hSmall hCbig
        (R bank (.inl (false,par))) bank par (hStopL bank) (hRadL bank par) j f p hσ₀ hτ₀
    · exact d8ActualFrameRadial_nativeBlocks E true U DU hIm hO hρE hCapE hReach hDepth hOpp
        hLinU hZU (fun t => by rw [hCollarU t,hρU]) Vm hVm hρ'.1 hdlo hdhi hSmall hCbig
        (R bank (.inl (true,par))) bank par (hStopU bank) (hRadU bank par) j f p hσ₀ hτ₀
  have hRM (tip : Bool)
      (i : D8TipRadialIndex (fun bank par => R bank (.inl (tip,par)))) (j : D8MiddleNativeIndex R)
      {σ₀ τ₀ : ℂ} (hσ₀ : ‖σ₀‖ = 1) (hτ₀ : ‖τ₀‖ = 1) :
      d8ActualNativePairBound (d8TipRadialSource (fun bank par => R bank (.inl (tip,par))) i)
        (d8MiddleNativeSource R j) K σ₀ τ₀ := by
    obtain ⟨⟨bank,par⟩,i⟩ := i
    obtain ⟨⟨other,k⟩,j⟩ := j
    cases tip
    · exact d8ActualRadialMiddle_nativeBlocks L false DL Vm hVm hρ' hdlo hdhi hSmall
        (Or.inr hBt) hLO hUO hOrder hLWidth hUWidth hBand hEarly stopL hStopL
        gL gC gU hSeamL R hRadL hMiddle hLength bank par other k i j hσ₀ hτ₀
    · exact d8ActualRadialMiddle_nativeBlocks U true DU Vm hVm hρ' hdlo hdhi hSmall
        (Or.inl hAt) hLO hUO hOrder hLWidth hUWidth hBand hEarly stopU hStopU
        gL gC gU hSeamU R hRadU hMiddle hLength bank par other k i j hσ₀ hτ₀
  intro i j hij
  obtain ⟨i,ix⟩ := i
  obtain ⟨j,jx⟩ := j
  rcases i with f|⟨ib,ik⟩
  · rcases j with g|⟨jb,jk⟩
    · have hfg : f ≠ g := by
        intro h
        subst g
        have hc : (RR (.inl f)).count = 1 := rfl
        have hi : ix.val < 1 := by simpa only [hc] using ix.isLt
        have hj : jx.val < 1 := by simpa only [hc] using jx.isLt
        have he : ix = jx := Fin.ext (by omega)
        exact hij (by cases he; rfl)
      obtain ⟨T,hT,hTR⟩ := hFF f g hfg
      exact ⟨T,hT.trans hCapFF,hTR⟩
    · rcases jk with ⟨jt,jp⟩|jm
      · obtain ⟨T,_,hT,_,hTR,_⟩ := hFR f.1 f.2 jt ⟨(jb,jp),jx⟩ (hσ (.inr (jb,.inl (jt,jp)))) (hσ (.inl f))
        exact ⟨T,hT,hTR⟩
      · obtain ⟨T,_,hT,_,hTR,_⟩ := hFM f.1 f.2 ⟨(jb,jm),jx⟩ (hσ (.inr (jb,.inr jm))) (hσ (.inl f))
        exact ⟨T,hT,hTR⟩
  · rcases j with f|⟨jb,jk⟩
    · rcases ik with ⟨it,ip⟩|im
      · obtain ⟨_,T,_,hT,_,hTR⟩ := hFR f.1 f.2 it ⟨(ib,ip),ix⟩ (hσ (.inr (ib,.inl (it,ip)))) (hσ (.inl f))
        exact ⟨T,hT,hTR⟩
      · obtain ⟨_,T,_,hT,_,hTR⟩ := hFM f.1 f.2 ⟨(ib,im),ix⟩ (hσ (.inr (ib,.inr im))) (hσ (.inl f))
        exact ⟨T,hT,hTR⟩
    · rcases ik with ⟨it,ip⟩|im <;> rcases jk with ⟨jt,jp⟩|jm
      · by_cases hSame : it = jt
        · subst jt
          let ir : D8TipRadialIndex (fun bank par => R bank (.inl (it,par))) := ⟨(ib,ip),ix⟩
          let jr : D8TipRadialIndex (fun bank par => R bank (.inl (it,par))) := ⟨(jb,jp),jx⟩
          have hIn : ir ≠ jr := fun h => hij (congrArg (d8TipRadialToPhysical E R it) h)
          cases it
          · obtain ⟨T,_,hT,_,hTR,_⟩ := d8ActualSameTipRadial_allBlocks L false Vm hVm hρ'.1
              hdlo hdhi hSmall stopL hStopL (fun bank par => R bank (.inl (false,par)))
              hRadL ir jr hIn (hσ (.inr (jb,.inl (false,jp)))) (hσ (.inr (ib,.inl (false,ip))))
            exact ⟨T,hT,hTR⟩
          · obtain ⟨T,_,hT,_,hTR,_⟩ := d8ActualSameTipRadial_allBlocks U true Vm hVm hρ'.1
              hdlo hdhi hSmall stopU hStopU (fun bank par => R bank (.inl (true,par)))
              hRadU ir jr hIn (hσ (.inr (jb,.inl (true,jp)))) (hσ (.inr (ib,.inl (true,ip))))
            exact ⟨T,hT,hTR⟩
        · cases it <;> cases jt
          · exact (hSame rfl).elim
          · obtain ⟨_,T,_,hT,_,hTR⟩ := d8ActualOppositeTipRadial_blocks_from_literal
              U L DU DL hAt hBt hDepth Vm hVm hρ'.1 hdlo hdhi hSmall hOppBoth
              (R jb (.inl (true,jp))) (R ib (.inl (false,ip))) jb ib jp ip
              (hStopU jb) (hStopL ib) (hRadU jb jp) (hRadL ib ip) jx ix (hσ (.inr (ib,.inl (false,ip)))) (hσ (.inr (jb,.inl (true,jp))))
            exact ⟨T,hT,hTR⟩
          · obtain ⟨T,_,hT,_,hTR,_⟩ := d8ActualOppositeTipRadial_blocks_from_literal
              U L DU DL hAt hBt hDepth Vm hVm hρ'.1 hdlo hdhi hSmall hOppBoth
              (R ib (.inl (true,ip))) (R jb (.inl (false,jp))) ib jb ip jp
              (hStopU ib) (hStopL jb) (hRadU ib ip) (hRadL jb jp) ix jx (hσ (.inr (jb,.inl (false,jp)))) (hσ (.inr (ib,.inl (true,ip))))
            exact ⟨T,hT,hTR⟩
          · exact (hSame rfl).elim
      · obtain ⟨T,_,hT,_,hTR,_⟩ := hRM it ⟨(ib,ip),ix⟩ ⟨(jb,jm),jx⟩ (hσ (.inr (jb,.inr jm))) (hσ (.inr (ib,.inl (it,ip))))
        exact ⟨T,hT,hTR⟩
      · obtain ⟨_,T,_,hT,_,hTR⟩ := hRM jt ⟨(jb,jp),jx⟩ ⟨(ib,im),ix⟩ (hσ (.inr (ib,.inr im))) (hσ (.inr (jb,.inl (jt,jp))))
        exact ⟨T,hT,hTR⟩
      · let imid : D8MiddleNativeIndex R := ⟨(ib,im),ix⟩
        let jmid : D8MiddleNativeIndex R := ⟨(jb,jm),jx⟩
        have hIn : imid ≠ jmid := fun h => hij (congrArg (D8MiddleNativeIndex.toPhysical E R) h)
        obtain ⟨T,_,hT,_,hTR,_⟩ := d8MiddleNative_allBlocks_of_actualHeights
          R gL gC gU Vm hρ'.1 hc hOrder hMiddle hLength hLat imid jmid hIn (hσ (.inr (jb,.inr jm))) (hσ (.inr (ib,.inr im)))
        exact ⟨T,hT.trans hCapM,hTR⟩

end Nuttall.DeficitI
