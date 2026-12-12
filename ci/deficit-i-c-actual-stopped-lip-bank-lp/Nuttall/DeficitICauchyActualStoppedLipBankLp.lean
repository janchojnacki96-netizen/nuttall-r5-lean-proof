import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyLensEndpointOffContour
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitID8RowNorm
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Finite, physically fixed-label H rows on the true native lip
supports. This is an L² receipt only: the proof never selects a
normal approach or assumes a global Cauchy representation. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube TruncatedDeformation
open HomogeneousRow CurvedRoot OuterLog
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 1100000 in
private theorem actual_lip_bank_memLp_on_native_segment
    (A : CauchyAnalyticSource) {length : ℝ}
    (hSupport : A.support=Icc 0 length) (hPoint : ContinuousOn A.point A.support)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam d ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ) (right : Bool)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    {U V T : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V T) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let g := if right then none else some true
    d=4*(q:ℝ)*ε → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ w∈A.closedSource,
      w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧
        w∉curvedCut b χ ∧ w∉range (physicalMomentPoint a b χ)) →
    MemLp (fun s => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell g (A.point s))
      2 (volume.restrict A.support) := by
  classical
  intro ε g hDE hA hInt hGuard
  let H := fun s : ℝ => d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell g (A.point s)
  let μ : Measure ℝ := volume.restrict A.support
  have hVol : volume A.support<⊤ := by
    rw [hSupport]
    exact isCompact_Icc.measure_lt_top
  letI : IsFiniteMeasure μ := ⟨by simpa only [μ,Measure.restrict_apply_univ] using hVol⟩
  have hCont : ContinuousOn H A.support := by
    intro s hs
    let w := A.point s
    have hw : w∈A.closedSource := subset_closure ⟨s,hs,rfl⟩
    obtain ⟨hwTube,hwCut,hwOff⟩ := hGuard w hw
    have hHard := (HT.tube_disk_pointwise w hwTube w (mem_closedBall_self hρ)).1
    have hW : 128≤d*w.re := by
      exact (by simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero] using hHard : 128<d*w.re).le
    have hAA : 128≤(4*(q:ℝ)*ε)*a := by rwa [←hDE]
    have hWW : 128≤(4*(q:ℝ)*ε)*w.re := by rwa [←hDE]
    have hII : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (scaledMellinWeight q t (4*(q:ℝ)*ε))) := by rwa [←hDE]
    have hB := actual_mellin_outer_lip_fixed_label_H_continuousAt (R:=R) hq c t hX ell g
      hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hwCut hwOff HT HS hDE hAA hWW hII
    have hB' : ContinuousAt (fun z => physicalMellinLensRow g q p a b u h R lam d ε χ c ell z
        ᵥ* physicalMellinOuterModelInv a b d χ z) w := by
      rw [hDE]
      exact hB
    let J : (Fin 2 → ℂ) →L[ℂ] D8Row :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap
    have hLift : ContinuousAt (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell g) w :=
      J.continuous.continuousAt.tendsto.comp hB'.tendsto
    exact hLift.comp_continuousWithinAt (hPoint s hs)
  letI : MeasurableSpace D8Row := borel D8Row
  letI : BorelSpace D8Row := ⟨rfl⟩
  have hMeasPad : Measurable (A.support.piecewise H (fun _ => 0)) :=
    hCont.measurable_piecewise continuousOn_const A.support_measurable
  have hMeas : AEStronglyMeasurable H μ := by
    have hPad : AEStronglyMeasurable (A.support.piecewise H (fun _ => 0)) μ :=
      hMeasPad.aestronglyMeasurable
    apply hPad.congr
    filter_upwards [ae_restrict_mem (μ:=volume) A.support_measurable] with s hs
    simp only [Set.piecewise,if_pos hs]
  have hK : IsCompact A.support := by rw [hSupport]; exact isCompact_Icc
  obtain ⟨B0,hB0⟩ := hK.bddAbove_image hCont.norm
  have hBd : ∀ᵐ s ∂μ, ‖H s‖≤B0 := by
    filter_upwards [ae_restrict_mem (μ:=volume) A.support_measurable] with s hs
    exact hB0 ⟨s,hs,rfl⟩
  exact MemLp.of_bound hMeas B0 hBd

set_option maxHeartbeats 1500000 in
theorem d8ActualStoppedLip_negativeBank_memLp
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (W : ∀ right j, CauchyPhysicalNativeArcRefinement (N right j))
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam d ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    {U V T : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V T) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let RR : D8StoppedArcRefinement N := W
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N RR)
    let guard (w : ℂ) := w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧
      w∉curvedCut b χ ∧ w∉range (physicalMomentPoint a b χ)
    let Hminus (right : Bool) (F : CauchyAnalyticSource) (s : ℝ) :=
      d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
        (if right then none else some true) (F.point s)
    d=4*(q:ℝ)*ε → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ tip right, ∀ w∈((E tip).analyticSource
      (.inr (some (endpointLensUpper tip right)))).closedSource, guard w) →
    (∀ right j, ∀ w∈(N right j).closedSource, guard w) →
    (∀ tip right, let F := (E tip).analyticSource (.inr (some (endpointLensUpper tip right)))
      MemLp (Hminus right F) 2 (volume.restrict F.support)) ∧
    (∀ (right : Bool) (j : D8StoppedLipParent)
       (k : Fin (d8StoppedArcParents E N RR (.inr (right,j))).count),
      let F := A ⟨.inr (right,j),k⟩
      MemLp (Hminus right F) 2 (volume.restrict F.support)) := by
  intro ε RR A guard Hminus hD hA hInt hCollar hParent
  constructor
  · intro tip right F
    let j := endpointLensUpper tip right
    have hSup : F.support=Icc 0 ((E tip).collar j).len := rfl
    have hFrom : EqOn F.point ((E tip).collar j).point F.support :=
      (E tip).analyticSource_point (.inr (some j))
    have hG : ContinuousOn ((E tip).collar j).point F.support := by
      rw [hSup]
      exact ((E tip).collar j).finiteData.continuousOn
    exact actual_lip_bank_memLp_on_native_segment F hSup (hG.congr hFrom)
      hq t hX c ell right hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight HT HS hD hA hInt
      (hCollar tip right)
  · intro right j k F
    let D := W right j
    have hCell : CauchyNativeParentArcCell F D.parentPoint D.parentTangent
        D.parentLength (D.start k) D.curvature D.length := D.chart k
    have hG : ContinuousOn (fun s => D.parentPoint (D.start k+s)) F.support := by
      intro s hs
      exact (hCell.shortData.curveDeriv s (hCell.support ▸ hs)).continuousAt.continuousWithinAt
    have hSub : F.closedSource ⊆ (N right j).closedSource := D.cells.source_subset_parent k
    exact actual_lip_bank_memLp_on_native_segment F hCell.support (hG.congr hCell.point)
      hq t hX c ell right hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight HT HS hD hA hInt
      (fun w hw => hParent right j w (hSub hw))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedLip_negativeBank_memLp
