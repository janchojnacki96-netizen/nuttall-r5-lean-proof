import Nuttall.DeficitIActualCutDirectOrdinaryModelBankSign
import Nuttall.DeficitIActualStoppedHEndpointOrdinaryRawBank
import Nuttall.DeficitIActualUpperKNegativeAxisAngleBanks

namespace Nuttall.DeficitI
open Complex Set Filter Metric CurvedRoot CurvedQuarterRoot TruncatedDeformation
  LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open scoped Topology
noncomputable section

private theorem actual_endpoint_profile_width_strict
    {Q : Scales} {ρ r : ℝ} (hρ : 0<ρ) (hs : 2*Q.c₁≤Q.C₁) (hr : 0<r) :
    0 < lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (r^2) ∧
      lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (r^2) < Real.pi := by
  have hC : 0<Q.C₁ := by linarith only [hs,Q.c₁_pos]
  have hd := mul_pos hC hρ
  by_cases hB : r ≤ Q.C₁*ρ
  · rw [lensTurnAngleAtSq_collar_core hd hr.le hB]
    constructor <;> linarith only [Real.pi_pos]
  · have hCut := (lensCutoff_bounds ρ Q.C₁ r hd).1
    have h := lensBlend_bounds ρ Q.c₁ Q.C₁ r (lensCutoff ρ Q.C₁ r)
      hρ Q.c₁_pos hC hs (le_of_not_ge hB) hCut.1 hCut.2
    have hA : 0<lensAlpha ρ Q.c₁ Q.C₁ r := h.1.trans_le h.2.1
    have hB' : lensAlpha ρ Q.c₁ Q.C₁ r ≤ Real.pi/3 := h.2.2
    rw [lensTurnAngleAtSq,Real.sqrt_sq hr.le]
    constructor <;> linarith only [hA,hB',Real.pi_pos]

set_option maxHeartbeats 2400000 in
/-- At a regular endpoint part of old K outside the Airy disks, the
physical west/east filters select the actual raw rows some true
and some false. The argument is taken along the strict filters;
its total value on K is never used. -/
theorem actual_stopped_endpoint_K_ordinary_raw_labels
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (tip : Bool) {F₁ F₂ Z Z₁ : ℂ→ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ Z Z₁ (sideSign tip))
    {y t : ℝ} (ht : 0<t) (htS : t<Q.S) (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁)
    (hχ : ContinuousAt χ y)
    (hAst : cartPoint (χ y) y = Z (-(t:ℂ)))
    (hPhys : cartPoint (χ y) y∈ball (E tip).chart.tip Q.R)
    (hAxis : ∀ᶠ y' in 𝓝 y, (F tip (graphPoint χ y')).im=0)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true) :
    let w := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    (∀ e, (E e).ρ<‖w-(E e).chart.tip‖) →
    (if tip then d8ActualStoppedLensSeam E Q true<w.im else w.im<d8ActualStoppedLensSeam E Q false) →
    (H =ᶠ[𝓝[betweenCuts a b χ] w] raw (some true)) ∧
    (H =ᶠ[𝓝[rightPatch a b χ] w] raw (some false)) := by
  intro w H raw hOut hHeight
  let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
  have hBall : -(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.le]
    exact htS.le
  have hAst' : w=Z (-(t:ℂ)) := hAst
  have hRight' : F tip w = -(t:ℂ) := by rw [hAst']; exact C.right _ hBall
  have hInM : F tip w∈ball (0:ℂ) Q.S := by
    rw [hRight',mem_ball,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.le]
    exact htS
  have hCF : ContinuousAt (F tip) w := (C.forward w (ball_subset_closedBall hPhys)).1.continuousAt
  have hSigns := C.ordinary_model_sign_near_actual_cut_no_radial_margin
    (χ := χ) hPhys (by simp only [cartPoint_re,cartPoint_im])
    (by simpa only [w,cartPoint_im] using hχ) ht htS hAst
    (by simpa only [w,cartPoint_im] using hAxis)
  have hN : ‖F tip w‖=t := by rw [hRight',norm_neg,Complex.norm_of_nonneg ht.le]
  have hT : ContinuousAt (fun z => θ (‖F tip z‖^2)) w := by
    have hb : ContinuousAt θ (‖F tip w‖^2) :=
      lensTurnAngleAtSq_continuousAt_pos ρ Q.c₁ Q.C₁ (by rw [hN]; positivity)
    have hc : ContinuousAt (fun z : ℂ => ‖F tip z‖^2) w := hCF.norm.pow 2
    have hComp : ContinuousAt (θ ∘ (fun z : ℂ => ‖F tip z‖^2)) w :=
      ContinuousAt.comp (f := fun z : ℂ => ‖F tip z‖^2) (g := θ) (x := w) hb hc
    exact hComp
  have hp := actual_endpoint_profile_width_strict (Q:=Q) hρ hSmall ht
  rw [←hN] at hp
  have hP := isOpen_ball.mem_nhds hPhys
  have hM := hCF.tendsto.eventually (isOpen_ball.mem_nhds hInM)
  have hOut' (e : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E e).ρ<‖z-(E e).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hOut e))
  have hHeight' : ∀ᶠ z : ℂ in 𝓝 w,
      if tip then d8ActualStoppedLensSeam E Q true<z.im else z.im<d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hHeight)
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hHeight)
  have hRaw : ∀ᶠ z in 𝓝 w, H z=raw (endpointTwoLipAngularRegion tip θ (F tip z)) z := by
    filter_upwards [hP,hM,hOut' false,hOut' true,hHeight'] with z h₁ h₂ h₃ h₄ h₅
    have hD (e : Bool) : (E e).ρ≤‖z-(E e).chart.tip‖ := by
      cases e
      · exact h₃.le
      · exact h₄.le
    have hChart : d8ActualStoppedEndpointChartRegion E Q F tip z := by
      exact ⟨by simpa only [mem_ball,dist_eq_norm] using h₁,
        by simpa only [mem_ball,dist_zero_right] using h₂⟩
    rw [show H z=d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z from rfl,
      d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hD,
      d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hSeam h₅ hChart]
  have hRe : (F tip w).re<0 := by simpa only [hRight',Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr ht
  have hIm : (F tip w).im=0 := by simp [hRight']
  let west := 𝓝[betweenCuts a b χ] w
  let east := 𝓝[rightPatch a b χ] w
  have hL₀ : west ≤ 𝓝 w := nhdsWithin_le_nhds
  have hL₁ : east ≤ 𝓝 w := nhdsWithin_le_nhds
  have hW : ∀ᶠ z in west, (-sideSign tip)*(F tip z).im<0 := by
    filter_upwards [hSigns.filter_mono hL₀,
      (self_mem_nhdsWithin : ∀ᶠ z in west, z∈betweenCuts a b χ)] with z hz hs
    exact hz.1 hs.2.2
  have hE : ∀ᶠ z in east, 0<(-sideSign tip)*(F tip z).im := by
    filter_upwards [hSigns.filter_mono hL₁,
      (self_mem_nhdsWithin : ∀ᶠ z in east, z∈rightPatch a b χ)] with z hz hs
    exact hz.2 hs.2.2
  have hPlus {f : Filter ℂ} (hf : f≤𝓝 w) (hI : ∀ᶠ z in f, 0<(F tip z).im) :
      ∀ᶠ z in f, endpointTwoLipAngularRegion tip θ (F tip z)=some tip := by
    have hFW : Tendsto (F tip) f (𝓝[{v : ℂ | 0≤v.im}] (F tip w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hCF.tendsto.mono_left hf,hI.mono (fun _ h => h.le)⟩
    have hArg := (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hRe hIm).comp hFW
    have hLt := (hT.tendsto.mono_left hf).eventually_lt hArg hp.2
    exact hLt.mono (fun z hz => by
      change θ (‖F tip z‖^2) < (F tip z).arg at hz
      simp only [endpointTwoLipAngularRegion,if_pos hz])
  have hMinus {f : Filter ℂ} (hf : f≤𝓝 w) (hI : ∀ᶠ z in f, (F tip z).im<0) :
      ∀ᶠ z in f, endpointTwoLipAngularRegion tip θ (F tip z)=some (!tip) := by
    have hFE : Tendsto (F tip) f (𝓝[{v : ℂ | v.im<0}] (F tip w)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hCF.tendsto.mono_left hf,hI⟩
    have hArg := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hRe hIm).comp hFE
    have hNegR : ContinuousAt (fun r : ℝ => -r) (θ (‖F tip w‖^2)) :=
      continuous_neg.continuousAt
    have hNeg : Tendsto (fun z => -θ (‖F tip z‖^2)) f (𝓝 (-θ (‖F tip w‖^2))) :=
      hNegR.tendsto.comp (hT.tendsto.mono_left hf)
    have hLt := hArg.eventually_lt hNeg (neg_lt_neg hp.2)
    have hPos := (hT.tendsto.mono_left hf).eventually (Ioi_mem_nhds hp.1)
    filter_upwards [hLt,hPos] with z hz hpz
    change (F tip z).arg < -θ (‖F tip z‖^2) at hz
    have hA : 0<θ (‖F tip z‖^2) := hpz
    have hN : ¬ θ (‖F tip z‖^2)<(F tip z).arg := by linarith only [hz,hA]
    simp only [endpointTwoLipAngularRegion,if_neg hN,if_pos hz]
  constructor
  · have hLabel : ∀ᶠ z in west, endpointTwoLipAngularRegion tip θ (F tip z)=some true := by
      cases tip
      · exact hMinus hL₀ (by simpa only [sideSign,Bool.false_eq_true,if_false,neg_neg,one_mul] using hW)
      · exact hPlus hL₀ (by simpa only [sideSign,if_true,neg_one_mul,neg_lt_zero] using hW)
    filter_upwards [hRaw.filter_mono hL₀,hLabel] with z hz hl
    rwa [hl] at hz
  · have hLabel : ∀ᶠ z in east, endpointTwoLipAngularRegion tip θ (F tip z)=some false := by
      cases tip
      · exact hPlus hL₁ (by simpa only [sideSign,Bool.false_eq_true,if_false,neg_neg,one_mul] using hE)
      · exact hMinus hL₁ (by simpa only [sideSign,if_true,neg_one_mul,neg_pos] using hE)
    filter_upwards [hRaw.filter_mono hL₁,hLabel] with z hz hl
    rwa [hl] at hz

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_endpoint_K_ordinary_raw_labels
