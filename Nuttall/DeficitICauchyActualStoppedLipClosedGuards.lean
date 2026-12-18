import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyActualClosedCollarModelSupport
import Nuttall.DeficitILensModelSupportOriginalSource

/-! Closed physical guards for the actual finite lip negative-bank L² proof.
The collar, endpoint continuations and original-height middle are the
existing same-label carriers. No estimate of H or its representation
is assumed or proved in this geometry lemma. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open LensCommonCollar LensHorizontalOverlap LensGlobalBlend LensActualEndpointSupport
open LensEndpointAngles LensPhysicalOrientation
open TruncatedDeformation CurvedRoot PhysicalCutClearance

set_option autoImplicit false

set_option maxHeartbeats 1550000 in
theorem d8ActualStoppedLip_closed_guards_of_same_physical_data
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Q : Scales)
    (F F₁ F₂ Z Z₁ : Bool → ℂ→ℂ) (a b ρ M : ℝ) (χ : ℝ→ℝ)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (Z tip) (Z₁ tip)
      (sideSign tip))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hρ : 0<ρ) (hb : 0<b) (hDepth : Q.V*Q.S≤b) (hSmall : 2*Q.c₁≤Q.C₁)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hLower : -b≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤b)
    (rExit stop : Bool→Bool→ℝ)
    (hRay : ∀ tip j t, (E tip).chart.point j t=Z tip (lensRay j t))
    (hStart : ∀ tip j, ((E tip).collar j).start=rExit tip j)
    (hStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    (hExit : ∀ tip j, 0<rExit tip j ∧ rExit tip j≤Q.C₁*ρ)
    (hEnd : 2*(Q.C₁*ρ)≤Q.upper) (hStopLe : ∀ tip right, stop tip right≤Q.upper)
    (gL g gU : Bool→ℝ→ℝ) (rL u₀ : ℝ)
    (hCutSlit : ∀ tip, ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      Z tip l∉curvedCut b χ) :
    let lo := d8ActualStoppedLensSeam E Q false
    let hi := d8ActualStoppedLensSeam E Q true
    let P := fun right => graphPoint (d8LipMiddleAbscissa rL u₀ (gL right) (g right) (gU right)) '' Icc lo hi
    let S := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j
    let guard := fun w : ℂ => w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧
      w∉curvedCut b χ ∧ w∉range (physicalMomentPoint a b χ)
    (∀ right, D8LipMiddleData (gL right) (g right) (gU right) lo rL u₀ hi) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (Z false) (Z true) ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (g right) (gU right) lo rL u₀ hi) →
    (∀ tip j, ∀ l∈S tip j, Z tip l∈physicalCutTube (curvedCut b χ) (M*ρ)) →
    (∀ right, ∀ w∈P right, w∈physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ) →
    (∀ tip right, ∀ w∈((E tip).analyticSource
      (.inr (some (endpointLensUpper tip right)))).closedSource, guard w) ∧
    (∀ right j, ∀ w∈(N right j).closedSource, guard w) := by
  intro lo hi P S guard hJ hLabels hTubeEnd hTubeMiddle
  have hw : 0<d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1
  have hlo : -b<lo := by
    change -b<((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q
    linarith only [hLower,hw]
  have hhi : hi<b := by
    change -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im)-d8AxisFixedWidth Q<b
    rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
    linarith only [hUpper,hw]
  have hQ₁ : 0<Q.C₁ := (by linarith only [Q.c₁_pos] : 0<2*Q.c₁).trans_le hSmall
  have hQS : Q.upper≤Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hGEnd (tip j : Bool) {l : ℂ} (hl : l∈S tip j) : guard (Z tip l) := by
    have hDisk := (modelSupport_connected_disk_guards j hρ Q.c₁_pos hQ₁ hSmall
      (hExit tip j).1 (hExit tip j).2 hEnd hQS).1 hl
    have hK := hCutSlit tip l hDisk
    exact ⟨hTubeEnd tip j l hl,hK,(C tip).modelSupport_off_original_mellin_source j
      (hTip tip) hb hDepth hρ hSmall (hExit tip j).1 (hExit tip j).2 hEnd hQS hEnds hl hK⟩
  have hGMid (right : Bool) {z : ℂ} (hz : z∈P right) : guard z := by
    have hAdm := hTubeMiddle right z hz
    have hy : z.im∈Ioo (-b) b := by
      obtain ⟨y,hy,rfl⟩ := hz
      have hIm : (graphPoint (d8LipMiddleAbscissa rL u₀ (gL right) (g right) (gU right)) y).im=y := by
        simp [graphPoint,Complex.mul_im]
      rw [hIm]
      exact ⟨lt_of_lt_of_le hlo hy.1,lt_of_le_of_lt hy.2 hhi⟩
    exact ⟨hAdm.1,hAdm.2,physicalMiddle_off_original_mellin_source_of_offCut hEnds hy hAdm.2⟩
  refine ⟨?_,?_⟩
  · intro tip right z hz
    obtain ⟨l,hl,rfl⟩ := d8ActualClosedCollar_subset_same_modelSupport E Q Z ρ rExit
      hRay hStart hStop tip right hz
    exact hGEnd tip (endpointLensUpper tip right) hl
  · intro right j z hz
    rcases j with ⟨tip,par⟩|j
    · have hIncl := d8StoppedLipLabelCarriers_radial_subset_modelSupport
        (rExitL := rExit false (endpointLensUpper false right))
        (rExitU := rExit true (endpointLensUpper true right))
        (hLabels right) (hStopLe false right) (hStopLe true right) tip par
      have H := hIncl hz
      cases tip
      · obtain ⟨l,hl,rfl⟩ := H
        exact hGEnd false (endpointLensUpper false right) hl
      · obtain ⟨l,hl,rfl⟩ := H
        exact hGEnd true (endpointLensUpper true right) hl
    · exact hGMid right (d8ActualMiddleLabel_closedSource_subset_joined (hJ right) (hLabels right) j hz)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedLip_closed_guards_of_same_physical_data
