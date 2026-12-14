import Nuttall.DeficitICauchyActualStoppedHOutwardChart
import Nuttall.DeficitICauchyActualStoppedHChartBuffer

/-! On a neighborhood of every open point of either true physical
outward ray, the exact global H is its raw exterior row. No separate
external H or hypothetical global representation is assumed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

set_option autoImplicit false

theorem d8ActualStoppedOutRay_physical_admission
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {b ρ s : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ∀ j, (E j).ρ=ρ) (hB : ∀ j, (E j).chart.tip.im=LensHorizontalOverlap.sideSign j*b)
    (hO : (E tip).o = if tip then I else -I) (hρ₀ : 0<ρ) (hb : 0<b) (hs : 0<s) :
    let v := (E tip).outRay s
    v-(E tip).chart.tip=((LensHorizontalOverlap.sideSign tip*(ρ+s):ℝ):ℂ)*I ∧
    (if tip then d8ActualStoppedLensSeam E Q true<v.im
      else v.im<d8ActualStoppedLensSeam E Q false) ∧
    ∀ j, (E j).ρ<‖v-(E j).chart.tip‖ := by
  intro v
  have hEq : v-(E tip).chart.tip=((LensHorizontalOverlap.sideSign tip*(ρ+s):ℝ):ℂ)*I := by
    dsimp only [v, CauchyLensEndpointAssemblyData.outRay, cauchyCircleOutRay]
    rw [hρ,hO]
    cases tip <;> simp [LensHorizontalOverlap.sideSign] <;> ring
  have hIm : v.im=(E tip).chart.tip.im+LensHorizontalOverlap.sideSign tip*(ρ+s) := by
    have hI := congrArg Complex.im hEq
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,add_zero] at hI
    linarith only [hI]
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hA := C.axisHeight_increment_closedModel (t := 0) (u := Q.t₀)
    ⟨le_rfl,hS.le⟩ ⟨Q.t₀_pos.le,Q.t₀_lt_t₁.le.trans Q.t₁_lt_S.le⟩ Q.t₀_pos.le
  rw [sub_zero, Complex.ofReal_zero,neg_zero,C.zero] at hA
  have hW : 0<d8AxisFixedWidth Q := (d8AxisFixedWidth_admissible Q).1
  have hDepth := mul_pos Q.my_pos Q.t₀_pos
  refine ⟨hEq,?_,?_⟩
  · cases tip
    · change v.im < ((E false).chart.Z (-(Q.t₀:ℂ))).im+d8AxisFixedWidth Q
      norm_num [LensHorizontalOverlap.sideSign] at hA hIm
      linarith only [hW,hA,hIm,hDepth,hρ₀,hs]
    · change -((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im-d8AxisFixedWidth Q < v.im
      rw [d8ConjChart_negativeAxis,Complex.conj_im,neg_neg]
      norm_num [LensHorizontalOverlap.sideSign] at hA hIm
      linarith only [hW,hA,hIm,hDepth,hρ₀,hs]
  · intro j
    have hD := Complex.abs_im_le_norm (v-(E j).chart.tip)
    rw [Complex.sub_im] at hD
    have hP := (le_abs_self _).trans hD
    have hN := (neg_le_abs _).trans hD
    rw [hρ]
    cases tip <;> cases j <;>
      simp only [hB] at hIm hP hN <;>
      norm_num [LensHorizontalOverlap.sideSign] at hIm hP hN <;>
      linarith only [hIm,hP,hN,hb,hs]

set_option maxHeartbeats 1050000 in
theorem d8ActualStoppedOuterLensLabel_eventually_none_outRay
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ s : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (ht : 0<ρ+s)
    (χ : ℝ → ℝ) :
    let v := (E tip).outRay s
    v-(E tip).chart.tip=((LensHorizontalOverlap.sideSign tip*(ρ+s):ℝ):ℂ)*I →
    (if tip then d8ActualStoppedLensSeam E Q true<v.im
      else v.im<d8ActualStoppedLensSeam E Q false) →
    ∀ᶠ z in 𝓝 v, d8ActualStoppedOuterLensLabel E Q ρ F χ z = none := by
  intro v hV hAt
  have hY : ∀ᶠ z : ℂ in 𝓝 v, if tip then
      d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact (Complex.continuous_im.tendsto v).eventually (Iio_mem_nhds hAt)
    · exact (Complex.continuous_im.tendsto v).eventually (Ioi_mem_nhds hAt)
  have hNorm (i : Bool) : Continuous fun z : ℂ => ‖z-(E i).chart.tip‖ :=
    (continuous_id.sub continuous_const).norm
  have hLabel (z : ℂ) (hy : if tip then d8ActualStoppedLensSeam E Q true<z.im
      else z.im<d8ActualStoppedLensSeam E Q false)
      (hNone : d8ActualStoppedEndpointChartRegion E Q F tip z →
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)=none) :
      d8ActualStoppedOuterLensLabel E Q ρ F χ z=none := by
    by_cases hZ : d8ActualStoppedEndpointChartRegion E Q F tip z
    · rw [d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hy hZ,hNone hZ]
    · cases tip
      · have hY' : z.im<d8ActualStoppedLensSeam E Q false := hy
        simp only [d8ActualStoppedOuterLensLabel,if_pos hY',if_neg hZ]
      · have hY' : d8ActualStoppedLensSeam E Q true<z.im := hy
        have hL : ¬ z.im<d8ActualStoppedLensSeam E Q false :=
          not_lt_of_ge (hOrder.trans hY'.le)
        simp only [d8ActualStoppedOuterLensLabel,if_neg hL,if_pos hY',if_neg hZ]
  have hShell : ∀ᶠ z in 𝓝 v,
      (if tip then d8ActualStoppedLensSeam E Q true<z.im
        else z.im<d8ActualStoppedLensSeam E Q false) →
      (d8ActualStoppedEndpointChartRegion E Q F tip z →
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)=none) := by
    by_cases hPhys : ‖v-(E tip).chart.tip‖<Q.R
    · have hPP : v∈closedBall (E tip).chart.tip Q.R := mem_closedBall.mpr
        (by simpa only [dist_eq_norm] using hPhys.le)
      have hCont := (C.forward v hPP).1.continuousAt
      by_cases hMod : ‖F tip v‖ < Q.S
      · have hM : F tip v∈closedBall (0:ℂ) Q.S := mem_closedBall.mpr
          (by simpa only [dist_zero_right] using hMod.le)
        have hR := (C.outward_vertical_forward_re ht hV hPP hM).2
        have hRe : ∀ᶠ z in 𝓝 v, 0<(F tip z).re :=
          ((Complex.continuous_re.continuousAt.comp hCont).tendsto).eventually (Ioi_mem_nhds hR)
        exact hRe.mono fun z hz _ _ =>
          endpointTwoLipAngularRegion_none_of_re_nonneg hρ.1 Q.c₁_pos hSmall tip hz.le
      · have ht₁ : Q.t₁ < ‖F tip v‖ := Q.t₁_lt_S.trans_le (le_of_not_gt hMod)
        have hMod' : ∀ᶠ z in 𝓝 v, Q.t₁<‖F tip z‖ :=
          hCont.norm.tendsto.eventually (Ioi_mem_nhds ht₁)
        filter_upwards [hMod'] with z hz
        intro hy hZ
        by_contra hAct
        exact (not_lt_of_ge hz.le)
          (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer E Q F F₁ F₂ Z₁ tip C
            hρ hSmall hPad hWidth hy hZ hAct).1
    · have hReach : Q.V*Q.t₁ < ‖v-(E tip).chart.tip‖ :=
        Q.physical_clearance.trans_le (le_of_not_gt hPhys)
      have hPhys' : ∀ᶠ z in 𝓝 v, Q.V*Q.t₁<‖z-(E tip).chart.tip‖ :=
        (hNorm tip).continuousAt.tendsto.eventually (Ioi_mem_nhds hReach)
      filter_upwards [hPhys'] with z hz
      intro hy hZ
      by_contra hAct
      exact (not_le_of_gt hz)
        (d8ActualStoppedEndpoint_activeLabel_in_chart_buffer E Q F F₁ F₂ Z₁ tip C
          hρ hSmall hPad hWidth hy hZ hAct).2
  filter_upwards [hY,hShell] with z hy hReg
  exact hLabel z hy (hReg hy)

set_option maxHeartbeats 1050000 in
theorem d8ActualStoppedH_eventually_eq_raw_none_outRay
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool) {ρ s : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (ht : 0<ρ+s)
    (n p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) :
    let v := (E tip).outRay s
    v-(E tip).chart.tip=((LensHorizontalOverlap.sideSign tip*(ρ+s):ℝ):ℂ)*I →
    (if tip then d8ActualStoppedLensSeam E Q true<v.im
      else v.im<d8ActualStoppedLensSeam E Q false) →
    (∀ j, (E j).ρ<‖v-(E j).chart.tip‖) →
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 v]
      d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell none := by
  intro v hV hAt hDisk
  have hTag := d8ActualStoppedOuterLensLabel_eventually_none_outRay
    E Q F F₁ F₂ Z₁ tip (s := s) C hρ hSmall hPad hWidth hOrder ht χ hV hAt
  have hD (j : Bool) : ∀ᶠ z in 𝓝 v, (E j).ρ<‖z-(E j).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk j))
  filter_upwards [hTag,hD false,hD true] with z hz h0 h1
  have hDz (j : Bool) : (E j).ρ≤‖z-(E j).chart.tip‖ := by
    cases j
    · exact h0.le
    · exact h1.le
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hDz,hz]

end Nuttall.DeficitI
