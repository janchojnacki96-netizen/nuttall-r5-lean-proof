import Nuttall.DeficitICauchyActualStoppedH

/-! True circle admission for the single global stopped H. On a
full neighborhood of a physical circle point the existing
one-circle evaluator is the restriction of that H, using the
same coefficient, chart, and both parametrix and outer value. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Topology ComplexConjugate Matrix.Norms.Operator

set_option autoImplicit false

private theorem d8ActualStoppedCircleLabel_eq_profile
    {Q : Scales} {ρ : ℝ} (hc : 0 < Q.C₁*ρ) (tip : Bool)
    {z : ℂ} (hz : ‖z‖ ≤ Q.C₁*ρ) :
    endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) z =
      endpointCircleLensRegion tip z := by
  rw [endpointTwoLipAngularRegion_profile_collar hc tip hz]
  cases tip <;> simp [endpointTwoLipAngularRegion, endpointCircleLensRegion, endpointLensUpper]

/-- The literal native circle has a full two-dimensional
neighborhood in its *own* vertical band, away from the other
disk. This uses the same attained inward anchor supplying lL/uU;
the fixed width is larger than the circle radius. -/
theorem d8ActualStoppedCircle_eventually_height_and_other_disk
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (tip : Bool)
    {ρ : ℝ} {v : ℂ}
    (hρ : ∀ i, (E i).ρ = ρ) (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hv : ‖v-(E tip).chart.tip‖=ρ) :
    ∀ᶠ z in 𝓝 v,
      (if tip then d8ActualStoppedLensSeam E Q true < z.im
        else z.im < d8ActualStoppedLensSeam E Q false) ∧
      (E (!tip)).ρ < ‖z-(E (!tip)).chart.tip‖ := by
  have hV : |v.im-(E tip).chart.tip.im| ≤ ρ := by
    rw [←Complex.sub_im, ←hv]
    exact Complex.abs_im_le_norm _
  have hY : ∀ᶠ z : ℂ in 𝓝 v, if tip then
      d8ActualStoppedLensSeam E Q true < z.im
      else z.im < d8ActualStoppedLensSeam E Q false := by
    cases tip
    · have hy : v.im < d8ActualStoppedLensSeam E Q false := by
        change v.im < ((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q
        linarith only [(abs_le.mp hV).2,hWidth,hLower]
      exact (Complex.continuous_im.continuousAt.tendsto).eventually (Iio_mem_nhds hy)
    · have hy : d8ActualStoppedLensSeam E Q true < v.im := by
        change -(((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im) -
          d8AxisFixedWidth Q < v.im
        rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
        linarith only [(abs_le.mp hV).1,hWidth,hUpper]
      exact (Complex.continuous_im.continuousAt.tendsto).eventually (Ioi_mem_nhds hy)
  have hOther : (E (!tip)).ρ < ‖v-(E (!tip)).chart.tip‖ := by
    have H := dist_triangle (E tip).chart.tip v (E (!tip)).chart.tip
    simp only [dist_eq_norm] at H
    rw [norm_sub_rev (E tip).chart.tip v, hv] at H
    rw [hρ]
    linarith only [H,hSeparate]
  have hNorm : Continuous fun z : ℂ => ‖z-(E (!tip)).chart.tip‖ :=
    (continuous_id.sub continuous_const).norm
  exact hY.and (hNorm.continuousAt.tendsto.eventually (Ioi_mem_nhds hOther))

/-- Equality of the actual global H with the checked physical
one-circle formula on a full neighborhood, not just along one
sign of normal approach. No extra regularity, jump, or branch
limit is derived here. -/
theorem d8ActualStoppedH_eventually_eq_localCircle
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (tip : Bool) {v : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (sideSign tip))
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ = ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (hv : ‖v-(E tip).chart.tip‖=ρ) :
    let φ := fun w : ℂ => LowerEndpointGraph.phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else OuterReflection.lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let Hloc := fun z : ℂ => WithLp.toLp 2 (if ‖z-(E tip).chart.tip‖<ρ then
      S z ᵥ* (P z)⁻¹ else S z ᵥ* physicalMellinOuterModelInv a b d χ z)
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 v] Hloc := by
  intro φ PU P S Hloc
  have hV : v ∈ closedBall (E tip).chart.tip Q.R := by
    rw [mem_closedBall,dist_eq_norm,hv]
    exact hρR.le
  have hRad : ‖F tip v‖ < Q.C₁*ρ := by
    have H := C.forward_norm_le_dist_tip hV
    rw [hv] at H
    exact H.trans_lt (mul_lt_mul_of_pos_right hUC hρ₀)
  have hFR : ContinuousAt (fun z : ℂ => ‖F tip z‖) v :=
    ((C.forward v hV).1.continuousAt).norm
  have hNF : ∀ᶠ z in 𝓝 v, ‖F tip z‖ < Q.C₁*ρ :=
    hFR.tendsto.eventually (Iio_mem_nhds hRad)
  have hNor : Continuous fun z : ℂ => ‖z-(E tip).chart.tip‖ :=
    (continuous_id.sub continuous_const).norm
  have hNR : ∀ᶠ z : ℂ in 𝓝 v, ‖z-(E tip).chart.tip‖ < Q.R :=
    hNor.continuousAt.tendsto.eventually (Iio_mem_nhds (hv.symm ▸ hρR))
  have hBand := d8ActualStoppedCircle_eventually_height_and_other_disk E Q tip hρ
    hWidth hLower hUpper hSeparate hv
  have hc : 0 < Q.C₁*ρ := mul_pos (Q.U_pos.trans hUC) hρ₀
  filter_upwards [hNF,hNR,hBand] with z hzF hzR hzBand
  by_cases hIn : ‖z-(E tip).chart.tip‖ < ρ
  · have hz : ‖z-(E tip).chart.tip‖ < (E tip).ρ := by simpa only [hρ] using hIn
    have H := d8ActualStoppedH_inside E Q F n p a b u h R lam d ε ρ χ c ell tip hz hzBand.2.le
    have hP : (if tip then PU z else OuterReflection.lowerParametrixReflection PU z) = P z := by
      cases tip <;> rfl
    calc
      _ = WithLp.toLp 2 (S z ᵥ* (if tip then PU z else OuterReflection.lowerParametrixReflection PU z)⁻¹) := H
      _ = Hloc z := by simp only [Hloc,if_pos hIn] <;> rw [hP]
  · have hOutside (j : Bool) : (E j).ρ ≤ ‖z-(E j).chart.tip‖ := by
      by_cases hj : j=tip
      · subst j
        simpa only [hρ] using le_of_not_gt hIn
      · have hOpp : j=(!tip) := by cases j <;> cases tip <;> first | rfl | exact (hj rfl).elim
        simpa only [hOpp] using hzBand.2.le
    rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hOutside]
    rw [d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hzBand.1
      ⟨hzR,hzF.trans_le hCutρ⟩,d8ActualStoppedCircleLabel_eq_profile hc tip hzF.le]
    simp only [d8ActualMellinLipRawRow,Hloc,if_neg hIn,S]

end Nuttall.DeficitI
