import Nuttall.DeficitIActualStoppedEndpointKOrdinaryRawLabels
import Nuttall.DeficitIActualEndpointKAxisAdmissionOfStrictStopHeight
import Nuttall.DeficitID10ActualWronskianPhysicalBandsOfRadius

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensHorizontalOverlap

open scoped Topology

noncomputable section

set_option autoImplicit false

-- The corresponding Deficit I lemma is private.

private theorem b47_profile_width
    {Q : Scales} {ρ r : ℝ}
    (hρ : 0<ρ)
    (hs : 2*Q.c₁≤Q.C₁)
    (hr : 0<r) :
    0<lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (r^2) ∧
    lensTurnAngleAtSq ρ Q.c₁ Q.C₁ (r^2)<Real.pi := by

  have hC : 0<Q.C₁ := by
    linarith only [hs,Q.c₁_pos]

  have hd := mul_pos hC hρ

  by_cases hB : r≤Q.C₁*ρ

  · rw [lensTurnAngleAtSq_collar_core hd hr.le hB]
    constructor <;> linarith only [Real.pi_pos]

  · have hCut :=
      (lensCutoff_bounds ρ Q.C₁ r hd).1

    have h :=
      lensBlend_bounds ρ Q.c₁ Q.C₁ r
        (lensCutoff ρ Q.C₁ r)
        hρ Q.c₁_pos hC hs
        (le_of_not_ge hB) hCut.1 hCut.2

    have hA : 0<lensAlpha ρ Q.c₁ Q.C₁ r :=
      h.1.trans_le h.2.1

    have hB' :
        lensAlpha ρ Q.c₁ Q.C₁ r≤Real.pi/3 :=
      h.2.2

    rw [lensTurnAngleAtSq,Real.sqrt_sq hr.le]

    constructor <;>
      linarith only [hA,hB',Real.pi_pos]

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weight-independent exterior old-K labels.

    Endpoint windows use actual negative-axis
    admission and the moving angular profile.

    The middle uses the same stopped graph rails.

    Output filters are exactly those of B44. -/
theorem firstMode_exterior_K_outer_labels
    (G : D10ActualStoppedContour)
    {b ρ : ℝ}
    {χ : ℝ → ℝ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S
        (dlo tip) (dhi tip) G.Q.K)
    (C : ∀ tip,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip,
      (G.E tip).chart.Z=(D tip).Z)
    (hTip : ∀ tip,
      (G.E tip).chart.tip.im=sideSign tip*b)
    (hAxis : ∀ tip r, r∈Icc 0 G.Q.S →
      (D tip).Z (-(r:ℂ))∈curvedCut b χ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hρ : 0<ρ)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hSeam :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    {a y : ℝ}
    (hy : y∈Ioo (-b) b)
    (hYL : y≠d8ActualStoppedLensSeam G.E G.Q false)
    (hYU : y≠d8ActualStoppedLensSeam G.E G.Q true) :

    let k := cartPoint (χ y) y

    let rail :=
      d8ActualStoppedLensMiddleAbscissa
        G.E G.Q ρ χ

    let label :=
      d8ActualStoppedOuterLensLabel
        G.E G.Q ρ G.F χ

    let west := 𝓝[betweenCuts a b χ] k
    let east := 𝓝[rightPatch a b χ] k

    (y∈Ioo
      (d8ActualStoppedLensSeam G.E G.Q false)
      (d8ActualStoppedLensSeam G.E G.Q true) →
        ContinuousAt (rail false) y ∧
        ContinuousAt (rail true) y ∧
        rail false y<χ y ∧
        χ y<rail true y) →

    (∀ᶠ z in west, label z=some true) ∧
    (∀ᶠ z in east, label z=some false) := by

  classical
  intro k rail label west east hMiddle

  have hχy : ContinuousAt χ y :=
    (hχ y (Ioo_subset_Icc_self hy)).continuousAt
      (Icc_mem_nhds hy.1 hy.2)

  have hI : Tendsto Complex.im (𝓝 k) (𝓝 y) := by
    simpa only [k,cartPoint_im] using
      (Complex.continuous_im.continuousAt.tendsto :
        Tendsto Complex.im (𝓝 k) (𝓝 k.im))

  have hP : Tendsto Complex.re (𝓝 k) (𝓝 (χ y)) := by
    simpa only [k,cartPoint_re] using
      (Complex.continuous_re.continuousAt.tendsto :
        Tendsto Complex.re (𝓝 k) (𝓝 k.re))

  -- Both strict endpoint windows.

  have endpoint (tip : Bool)
      (hh : if tip then
        d8ActualStoppedLensSeam G.E G.Q true<y
        else
          y<d8ActualStoppedLensSeam G.E G.Q false) :

      (∀ᶠ z in west, label z=some true) ∧
      (∀ᶠ z in east, label z=some false) := by

    obtain ⟨t,ht,hAst,hPhys,hNear⟩ :=
      actual_endpoint_K_axis_admission_of_strict_stop_height
        G.E G.Q G.F F₁ F₂ tip
        (D tip) (C tip) (hZ tip) (hTip tip)
        (hAxis tip) hy hh

    let F := G.F tip

    let θ :=
      lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁

    have hBall :
        -(t:ℂ)∈closedBall (0:ℂ) G.Q.S := by
      rw [mem_closedBall,dist_zero_right,
        norm_neg,Complex.norm_of_nonneg ht.1.le]
      exact ht.2.le

    have hFk : F k= -(t:ℂ) := by
      change G.F tip (cartPoint (χ y) y)=_
      rw [hAst]
      exact (C tip).right _ hBall

    have hM : F k∈ball (0:ℂ) G.Q.S := by
      rw [hFk,mem_ball,dist_zero_right,
        norm_neg,Complex.norm_of_nonneg ht.1.le]
      exact ht.2

    have hFc : ContinuousAt F k :=
      ((C tip).forward _
        (ball_subset_closedBall hPhys)).1.continuousAt

    have hSigns :=
      (C tip).ordinary_model_sign_near_actual_cut_no_radial_margin
        (χ:=χ) hPhys
        (by simp only [cartPoint_re,cartPoint_im])
        (by simpa only [cartPoint_im] using hχy)
        ht.1 ht.2 hAst
        (by simpa only [cartPoint_im] using hNear)

    have hNorm : ‖F k‖=t := by
      rw [hFk,norm_neg,
        Complex.norm_of_nonneg ht.1.le]

    have hT :
        ContinuousAt (fun z => θ (‖F z‖^2)) k := by

      have hA : ContinuousAt θ (‖F k‖^2) :=
        lensTurnAngleAtSq_continuousAt_pos
          ρ G.Q.c₁ G.Q.C₁
          (by rw [hNorm]; exact pow_pos ht.1 _)

      have hN : ContinuousAt (fun z : ℂ => ‖F z‖ ^ 2) k := hFc.norm.pow 2
      exact ContinuousAt.comp (f := fun z : ℂ => ‖F z‖ ^ 2) hA hN

    have hp := b47_profile_width
      (Q:=G.Q) hρ hSmall ht.1

    rw [←hNorm] at hp

    have hRe : (F k).re<0 := by
      simpa only [hFk,Complex.neg_re,
        Complex.ofReal_re] using neg_lt_zero.mpr ht.1

    have hIm : (F k).im=0 := by
      simp [hFk]

    have hW : ∀ᶠ z in west,
        (-sideSign tip)*(F z).im<0 := by

      filter_upwards [
        hSigns.filter_mono
          (show west≤𝓝 k from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin :
          ∀ᶠ z in west, z∈betweenCuts a b χ)]
        with z hz hs

      exact hz.1 hs.2.2

    have hE : ∀ᶠ z in east,
        0<(-sideSign tip)*(F z).im := by

      filter_upwards [
        hSigns.filter_mono
          (show east≤𝓝 k from nhdsWithin_le_nhds),
        (self_mem_nhdsWithin :
          ∀ᶠ z in east, z∈rightPatch a b χ)]
        with z hz hs

      exact hz.2 hs.2.2

    have hPlus {l : Filter ℂ}
        (hl : l≤𝓝 k)
        (hi : ∀ᶠ z in l, 0<(F z).im) :
        ∀ᶠ z in l,
          endpointTwoLipAngularRegion tip θ (F z)=
            some tip := by

      have hF :
          Tendsto F l
            (𝓝[{v : ℂ | 0≤v.im}] (F k)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hFc.tendsto.mono_left hl,
            hi.mono (fun _ hz => hz.le)⟩

      have hArg :=
        (Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
          hRe hIm).comp hF

      have hLt :=
        (hT.tendsto.mono_left hl).eventually_lt
          hArg hp.2

      exact hLt.mono (fun z hz => by
        change θ (‖F z‖^2)<(F z).arg at hz
        simp only [endpointTwoLipAngularRegion,
          if_pos hz])

    have hMinus {l : Filter ℂ}
        (hl : l≤𝓝 k)
        (hi : ∀ᶠ z in l, (F z).im<0) :
        ∀ᶠ z in l,
          endpointTwoLipAngularRegion tip θ (F z)=
            some (!tip) := by

      have hF :
          Tendsto F l
            (𝓝[{v : ℂ | v.im<0}] (F k)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hFc.tendsto.mono_left hl,hi⟩

      have hArg :=
        (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero
          hRe hIm).comp hF

      have hNeg : Tendsto
          (fun z => -θ (‖F z‖^2)) l
          (𝓝 (-θ (‖F k‖^2))) :=
        (hT.tendsto.mono_left hl).neg

      have hLt :=
        hArg.eventually_lt hNeg (neg_lt_neg hp.2)

      have hPos :=
        (hT.tendsto.mono_left hl).eventually
          (Ioi_mem_nhds hp.1)

      filter_upwards [hLt,hPos] with z hz hpz

      change (F z).arg< -θ (‖F z‖^2) at hz

      have hA : 0<θ (‖F z‖^2) := hpz

      have hn : ¬ θ (‖F z‖^2)<(F z).arg := by
        linarith only [hz,hA]

      simp only [endpointTwoLipAngularRegion,
        if_neg hn,if_pos hz]

    -- Actual outer selector agrees with the
    -- endpoint classifier on a full neighborhood.

    have hHeight : ∀ᶠ z in 𝓝 k,
        if tip then
          d8ActualStoppedLensSeam G.E G.Q true<z.im
        else
          z.im<d8ActualStoppedLensSeam G.E G.Q false := by

      cases tip
      · exact hI.eventually (Iio_mem_nhds hh)
      · exact hI.eventually (Ioi_mem_nhds hh)

    have hSel : ∀ᶠ z in 𝓝 k,
        label z=
          endpointTwoLipAngularRegion tip θ (F z) := by

      filter_upwards [
        (show ∀ᶠ z in 𝓝 k,
          z∈ball (G.E tip).chart.tip G.Q.R
          from isOpen_ball.mem_nhds hPhys),
        hFc.tendsto.eventually
          (isOpen_ball.mem_nhds hM),
        hHeight] with z hzR hzM hzH

      have hzChart :
          d8ActualStoppedEndpointChartRegion
            G.E G.Q G.F tip z := by

        exact ⟨
          by simpa only [mem_ball,dist_eq_norm]
            using hzR,
          by simpa only [mem_ball,dist_zero_right]
            using hzM⟩

      exact d8ActualStoppedOuterLensLabel_endpoint
        G.E G.Q G.F ρ χ tip
        hSeam hzH hzChart

    have hTagW : ∀ᶠ z in west,
        endpointTwoLipAngularRegion tip θ (F z)=
          some true := by

      cases tip

      · exact hMinus nhdsWithin_le_nhds
          (by simpa only [
            sideSign,Bool.false_eq_true,
            if_false,neg_neg,one_mul] using hW)

      · exact hPlus nhdsWithin_le_nhds
          (by simpa only [
            sideSign,if_true,
            neg_one_mul,neg_lt_zero] using hW)

    have hTagE : ∀ᶠ z in east,
        endpointTwoLipAngularRegion tip θ (F z)=
          some false := by

      cases tip

      · exact hPlus nhdsWithin_le_nhds
          (by simpa only [
            sideSign,Bool.false_eq_true,
            if_false,neg_neg,one_mul] using hE)

      · exact hMinus nhdsWithin_le_nhds
          (by simpa only [
            sideSign,if_true,
            neg_one_mul,neg_pos] using hE)

    constructor

    · filter_upwards [
        hSel.filter_mono
          (show west≤𝓝 k from nhdsWithin_le_nhds),
        hTagW] with z hz ht

      exact hz.trans ht

    · filter_upwards [
        hSel.filter_mono
          (show east≤𝓝 k from nhdsWithin_le_nhds),
        hTagE] with z hz ht

      exact hz.trans ht

  by_cases hLow :
      y<d8ActualStoppedLensSeam G.E G.Q false

  · exact endpoint false hLow

  by_cases hUp :
      d8ActualStoppedLensSeam G.E G.Q true<y

  · exact endpoint true hUp

  -- Remaining strict middle window.

  have hMid : y∈Ioo
      (d8ActualStoppedLensSeam G.E G.Q false)
      (d8ActualStoppedLensSeam G.E G.Q true) :=
    ⟨lt_of_le_of_ne (le_of_not_gt hLow) hYL.symm,
      lt_of_le_of_ne (le_of_not_gt hUp) hYU⟩

  obtain ⟨hLG,hRG,hL,hR⟩ := hMiddle hMid

  have hLeft :=
    (hLG.tendsto.comp hI).eventually_lt hP hL

  have hRight :=
    hP.eventually_lt (hRG.tendsto.comp hI) hR

  have hY :=
    hI.eventually (Ioo_mem_nhds hMid.1 hMid.2)

  have hSel : ∀ᶠ z in 𝓝 k,
      label z=
        openedGraphLipRegion
          (rail false) (rail true) χ z := by

    filter_upwards [hY] with z hz

    exact d8ActualStoppedOuterLensLabel_middle
      G.E G.Q G.F ρ χ (Ioo_subset_Icc_self hz)

  constructor

  · filter_upwards [
      hSel.filter_mono
        (show west≤𝓝 k from nhdsWithin_le_nhds),
      hLeft.filter_mono
        (show west≤𝓝 k from nhdsWithin_le_nhds),
      hRight.filter_mono
        (show west≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west, z∈betweenCuts a b χ)]
      with z hA hL hR hs

    change rail false z.im<z.re at hL
    change z.re<rail true z.im at hR

    rw [hA]

    simp only [openedGraphLipRegion,
      if_neg (not_or.mpr
        ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
      if_pos hs.2.2]

  · filter_upwards [
      hSel.filter_mono
        (show east≤𝓝 k from nhdsWithin_le_nhds),
      hLeft.filter_mono
        (show east≤𝓝 k from nhdsWithin_le_nhds),
      hRight.filter_mono
        (show east≤𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east, z∈rightPatch a b χ)]
      with z hA hL hR hs

    change rail false z.im<z.re at hL
    change z.re<rail true z.im at hR

    rw [hA]

    simp only [openedGraphLipRegion,
      if_neg (not_or.mpr
        ⟨not_lt_of_gt hL,not_lt_of_gt hR⟩),
      if_neg (not_lt_of_gt hs.2.2),
      if_pos hs.2.2]

end
end Nuttall.DeficitII
