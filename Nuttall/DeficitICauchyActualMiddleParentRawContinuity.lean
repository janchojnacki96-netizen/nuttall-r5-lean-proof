import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIMellinActualOuterLipHContinuity
import Nuttall.DeficitILensModelSupportOriginalSource
import Nuttall.DeficitID8RowNorm

/-! The exact raw H field on a physical middle parent is continuous
at its true closed support, for either fixed label. This consumes
Mellin fixed-label continuity and the original-source avoidance
geometry; it does not choose, or take limits on, either bank. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube TruncatedDeformation
open HomogeneousRow CurvedRoot OuterLog
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 900000 in
theorem d8ActualMellinLipRawRow_continuousAt_of_tube
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam d ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ) (region : Option Bool)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    {U V T : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V T)
    {w : ℂ} (hwTube : w∈physicalCutTube (curvedCut b χ) (M*ρ))
    (hwK : w∉curvedCut b χ) (hwSrc : w∉range (physicalMomentPoint a b χ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    d=4*(q:ℝ)*ε → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    ContinuousAt (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell region) w := by
  intro ε hD hA hInt
  have hHard := (HT.tube_disk_pointwise w hwTube w (mem_closedBall_self hρ)).1
  have hW : 128≤d*w.re := by
    exact (by simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hHard : 128<d*w.re).le
  have hAA : 128≤(4*(q:ℝ)*ε)*a := by rwa [←hD]
  have hWW : 128≤(4*(q:ℝ)*ε)*w.re := by rwa [←hD]
  have hII : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t (4*(q:ℝ)*ε))) := by rwa [←hD]
  have hB := actual_mellin_outer_lip_fixed_label_H_continuousAt (R:=R) hq c t hX ell region
    hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight hwK hwSrc HT HS hD hAA hWW hII
  have hB' : ContinuousAt (fun z => physicalMellinLensRow region q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z) w := by
    rw [hD]
    exact hB
  let J : (Fin 2 → ℂ) →L[ℂ] D8Row :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap
  exact J.continuous.continuousAt.tendsto.comp hB'.tendsto

set_option maxHeartbeats 1300000 in
theorem d8ActualMiddleParent_lipRaw_continuousAt_of_admitted_middle
    (Q : Scales) (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (ZL ZU : ℂ→ℂ) (stopL stopU : Bool→ℝ)
    (lL rL u₀ u₁ : ℝ) (gL gC gU : Bool→ℝ→ℝ)
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam d ρ δ Kmax M Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    (D : ∀ right, D8LipMiddleData (gL right) (gC right) (gU right) lL rL u₀ u₁)
    (C : ∀ right, D8StoppedLipLabelCarriers (N right) ZL ZU ρ Q.c₁ Q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (gC right) (gU right) lL rL u₀ u₁)
    (hBand : Icc lL u₁ ⊆ Icc (-b+Q.my*Q.t₀) (b-Q.my*Q.t₀))
    (c : Fin p→ℂ) (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    {U V T : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V T) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let middle := fun right => graphPoint (d8LipMiddleAbscissa rL u₀
      (gL right) (gC right) (gU right)) '' Icc lL u₁
    (∀ right, ∀ w∈middle right, w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧ w∉curvedCut b χ) →
    d=4*(q:ℝ)*ε → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    ∀ (right : Bool) (j : Option Bool), ∀ w∈(N right (.inr j)).closedSource,
      ∀ g : Option Bool, ContinuousAt (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell g) w := by
  intro ε middle hAdm hD hA hInt right j w hw g
  have hMem : w∈middle right := by
    change w∈graphPoint (d8LipMiddleAbscissa rL u₀ (gL right) (gC right) (gU right)) '' Icc lL u₁
    rw [(D right).image_union]
    cases j with
    | none =>
      rw [(C right).centralMiddle] at hw
      exact Or.inl (Or.inr hw)
    | some k =>
      cases k
      · rw [(C right).lowerMiddle] at hw
        exact Or.inl (Or.inl hw)
      · rw [(C right).upperMiddle] at hw
        exact Or.inr hw
  have hY : w.im∈Ioo (-b) b := by
    obtain ⟨y,hy,rfl⟩ := hMem
    have hIm : (graphPoint (d8LipMiddleAbscissa rL u₀ (gL right) (gC right) (gU right)) y).im=y := by
      simp [graphPoint,Complex.mul_im]
    rw [hIm]
    have hIn := hBand hy
    have hPad : 0<Q.my*Q.t₀ := mul_pos Q.my_pos Q.t₀_pos
    exact ⟨by linarith only [hIn.1,hPad],by linarith only [hIn.2,hPad]⟩
  obtain ⟨hTube,hK⟩ := hAdm right w hMem
  have hSource := physicalMiddle_off_original_mellin_source_of_offCut hEnds hY hK
  exact d8ActualMellinLipRawRow_continuousAt_of_tube hq t hX c ell g
    hu hh hb hρ ha hb₂ hDegree hχ hEnds hRight HT HS hTube hK hSource hD hA hInt

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualMellinLipRawRow_continuousAt_of_tube
#print axioms Nuttall.DeficitI.d8ActualMiddleParent_lipRaw_continuousAt_of_admitted_middle
