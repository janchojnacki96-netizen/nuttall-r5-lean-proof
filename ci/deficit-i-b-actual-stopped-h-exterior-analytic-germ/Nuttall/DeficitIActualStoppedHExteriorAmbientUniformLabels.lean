import Nuttall.DeficitIActualStoppedOuterActiveLabelCutTube
import Nuttall.DeficitIMellinActualRawNoneHAnalytic

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Everywhere nonreal outside the physical disks and off the original
source, the literal H has an ambient bound without a locally constant
lens label assumption. Inside the tube bound the three exact analytic
raw rows; outside it, active labels cannot approach, and the actual
raw-none row is analytic without Mellin real-part clearance. -/
theorem actual_stopped_H_exterior_ambient_nonreal_off_source
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hb : 0 < b) (hu : 0 < u)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ D>0, ∀ᶠ z in 𝓝 w, ‖(H z).ofLp j‖≤D := by
  intro ε d H yL yU g hMid hdEq ha hg
  let Λ := max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))
  let Raw (t : Option Bool) := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell t
  let label := d8ActualStoppedOuterLensLabel E Q ρ F χ
  have hDist := actual_stopped_outer_activeLabel_infDist_le E Q F F₁ F₂ Z₁ C hρ hSmall hAxis hMid
  have hN : ∀ u : Bool, ∀ᶠ z in 𝓝 w, (E u).ρ<‖z-(E u).chart.tip‖ := by
    intro u
    exact ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk u))
  have hOuter : H =ᶠ[𝓝 w] (fun z => Raw (label z) z) := by
    filter_upwards [hN false,hN true] with z h0 h1
    have hD (u : Bool) : (E u).ρ≤‖z-(E u).chart.tip‖ := by
      cases u
      · exact h0.le
      · exact h1.le
    exact d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hD
  have hNone : AnalyticAt ℂ (fun z => (Raw none z).ofLp j) w :=
    actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.le hb hu HT HS hχ hEnds hRight
      hSource hIm ell hdEq ha hg j
  have hPoint (t : Option Bool) (hCont : ContinuousAt (fun z => (Raw t z).ofLp j) w) :
      ∀ᶠ z in 𝓝 w, ‖(Raw t z).ofLp j‖≤‖(Raw t w).ofLp j‖+1 :=
    (hCont.norm.tendsto.eventually (Iio_mem_nhds (by linarith))).mono (fun _ hz => le_of_lt hz)
  by_cases hU : w∈physicalCutTube (curvedCut b χ) (M*ρ)
  · have hClear : 128 < d*w.re := by
      have hD := (HT.tube_disk_pointwise w hU w (mem_closedBall_self hρ.le)).1
      rw [hdEq] at hD
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hD
    have hA (t : Option Bool) : AnalyticAt ℂ (fun z => (Raw t z).ofLp j) w :=
      actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
        (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.le hb hu HT HS hχ hEnds hRight hSource hIm
        t ell hdEq ha hClear hg j
    let D := max (‖(Raw none w).ofLp j‖+1)
      (max (‖(Raw (some false) w).ofLp j‖+1) (‖(Raw (some true) w).ofLp j‖+1))
    have hPos : 0 < D := (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one).trans_le
      (le_max_left _ _)
    refine ⟨D,hPos,?_⟩
    filter_upwards [hOuter,hPoint none hNone.continuousAt,
      hPoint (some false) (hA _).continuousAt,hPoint (some true) (hA _).continuousAt]
      with z hz h0 h1 h2
    rw [hz]
    cases hTag : label z with
    | none => exact h0.trans (le_max_left _ _)
    | some t =>
      cases t
      · exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact h2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hFar : Λ*ρ < infDist w (curvedCut b χ) := by
      change ¬ infDist w (curvedCut b χ) < M*ρ at hU
      exact (mul_lt_mul_of_pos_right hM hρ).trans_le (le_of_not_gt hU)
    have hInf : ContinuousAt (fun z : ℂ => infDist z (curvedCut b χ)) w :=
      (Metric.continuous_infDist_pt (curvedCut b χ)).continuousAt
    have hF : ∀ᶠ z in 𝓝 w, Λ*ρ < infDist z (curvedCut b χ) :=
      hInf.tendsto.eventually (Ioi_mem_nhds hFar)
    refine ⟨‖(Raw none w).ofLp j‖+1,add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one,?_⟩
    filter_upwards [hOuter,hF,hPoint none hNone.continuousAt] with z hz hf hB
    have hEmpty : label z=none := by
      by_contra hAct
      exact (not_le_of_gt hf) (hDist z hAct)
    rw [hz,hEmpty]
    exact hB

set_option maxHeartbeats 2200000 in
/-- The no-clearance exterior estimate upgrades to exact ordinary
holomorphy as soon as the actual geometry gives a single raw bank germ.
The same conformal clearance is recovered only where it is needed. -/
theorem actual_stopped_H_exterior_analyticAt_of_ordinary_fixed_raw_bank
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hb : 0 < b) (hu : 0 < u)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∃ t : Option Bool, H =ᶠ[𝓝 w]
      d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell t) →
    AnalyticAt ℂ (fun z => (H z).ofLp j) w := by
  intro ε d H yL yU g hMid hdEq ha hg hFixed
  let Λ := max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))
  let Raw (t : Option Bool) := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell t
  let label := d8ActualStoppedOuterLensLabel E Q ρ F χ
  have hDist := actual_stopped_outer_activeLabel_infDist_le E Q F F₁ F₂ Z₁ C hρ hSmall hAxis hMid
  have hN : ∀ u : Bool, ∀ᶠ z in 𝓝 w, (E u).ρ<‖z-(E u).chart.tip‖ := by
    intro u
    exact ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk u))
  have hOuter : H =ᶠ[𝓝 w] (fun z => Raw (label z) z) := by
    filter_upwards [hN false,hN true] with z h0 h1
    have hD (u : Bool) : (E u).ρ≤‖z-(E u).chart.tip‖ := by
      cases u
      · exact h0.le
      · exact h1.le
    exact d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hD
  have hNone : AnalyticAt ℂ (fun z => (Raw none z).ofLp j) w :=
    actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.le hb hu HT HS hχ hEnds hRight
      hSource hIm ell hdEq ha hg j
  by_cases hU : w∈physicalCutTube (curvedCut b χ) (M*ρ)
  · have hClear : 128 < d*w.re := by
      have hD := (HT.tube_disk_pointwise w hU w (mem_closedBall_self hρ.le)).1
      rw [hdEq] at hD
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hD
    have hA (t : Option Bool) : AnalyticAt ℂ (fun z => (Raw t z).ofLp j) w :=
      actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
        (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.le hb hu HT HS hχ hEnds hRight hSource hIm
        t ell hdEq ha hClear hg j
    obtain ⟨t,ht⟩ := hFixed
    exact (hA t).congr (ht.symm.mono (fun _ hz => congrArg (fun v : D8Row => v.ofLp j) hz))
  · have hFar : Λ*ρ < infDist w (curvedCut b χ) := by
      change ¬ infDist w (curvedCut b χ) < M*ρ at hU
      exact (mul_lt_mul_of_pos_right hM hρ).trans_le (le_of_not_gt hU)
    have hInf : ContinuousAt (fun z : ℂ => infDist z (curvedCut b χ)) w :=
      (Metric.continuous_infDist_pt (curvedCut b χ)).continuousAt
    have hF : ∀ᶠ z in 𝓝 w, Λ*ρ < infDist z (curvedCut b χ) :=
      hInf.tendsto.eventually (Ioi_mem_nhds hFar)
    apply hNone.congr
    filter_upwards [hOuter,hF] with z hz hf
    have hEmpty : label z = none := by
      by_contra hAct
      exact (not_le_of_gt hf) (hDist z hAct)
    exact (congrArg (fun v : D8Row => v.ofLp j) (hz.trans (by rw [hEmpty]))).symm

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_ambient_nonreal_off_source

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_analyticAt_of_ordinary_fixed_raw_bank
