import Nuttall.DeficitIIFirstModeUpperCircleLocalDispatch

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal lower-circle dispatch at radius ε⁸.

    Only the parametrix is reflected.
    The original coefficient vector, lower
    source row and lower selector are retained.

    No reflection of the entire H, ordinary
    bank limits or global hRep is assumed. -/
theorem firstMode_lower_circle_local_dispatch
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E false).chart.tip
      (G.F false) F₁ F₂
      (G.E false).chart.Z Z₁ (-1))
    (hρ : 0<ε^8)
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hρR : ε^8<G.Q.R)
    (hWidth : ε^8<d8AxisFixedWidth G.Q)
    (hLower :
      (G.E false).chart.tip.im≤
        ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper :
      ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im≤
        (G.E true).chart.tip.im)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (hSeparate : 2*ε^8<
      ‖(G.E false).chart.tip-
        (G.E true).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    {w : ℂ}
    (hw : ‖w-(G.E false).chart.tip‖=ε^8) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let PL := lowerParametrixReflection PU

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion false (G.F false z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PL z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
      =ᶠ[𝓝 w]
      (fun z =>
        if ‖z-(G.E false).chart.tip‖<ε^8
        then Hin z else Hout z) := by

  classical
  intro ell φ PU PL S Hin Hout

  have hwR :
      w∈closedBall (G.E false).chart.tip G.Q.R := by
    rw [mem_closedBall,dist_eq_norm,hw]
    exact hρR.le

  have hModel :
      ‖G.F false w‖<G.Q.C₁*ε^8 := by
    have he := C.forward_norm_le_dist_tip hwR
    rw [hw] at he
    exact he.trans_lt
      (mul_lt_mul_of_pos_right hUC hρ)

  have hFC :
      ContinuousAt (G.F false) w :=
    (C.forward w hwR).1.continuousAt

  have hNF :
      ∀ᶠ z in 𝓝 w,
        ‖G.F false z‖<G.Q.C₁*ε^8 :=
    hFC.norm.tendsto.eventually
      (Iio_mem_nhds hModel)

  have hNorm : Continuous
      (fun z : ℂ =>
        ‖z-(G.E false).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm

  have hNR :
      ∀ᶠ z in 𝓝 w,
        ‖z-(G.E false).chart.tip‖<G.Q.R :=
    hNorm.continuousAt.tendsto.eventually
      (Iio_mem_nhds (hw.symm ▸ hρR))

  -- Actual lower endpoint band and clearance
  -- from the opposite, upper disk.

  have hBand :=
    d8ActualStoppedCircle_eventually_height_and_other_disk
      G.E G.Q false hRad hWidth
      hLower hUpper hSeparate hw

  have hc : 0<G.Q.C₁*ε^8 :=
    mul_pos (G.Q.U_pos.trans hUC) hρ

  filter_upwards [hNF,hNR,hBand]
    with z hzF hzR hzBand

  have hOther :
      (G.E true).ρ<‖z-(G.E true).chart.tip‖ :=
    hzBand.2

  by_cases hIn :
      ‖z-(G.E false).chart.tip‖<ε^8

  · -- The literal lower inner evaluator.

    simp only [firstModeStoppedH,
      hRad false,if_pos hIn,
      Hin,S,PL,PU,φ]
    rw [if_neg (by decide : (false : Bool) ≠ true)]

  · -- Outside both actual disks.

    have hOutside (e : Bool) :
        (G.E e).ρ≤‖z-(G.E e).chart.tip‖ := by
      cases e
      · rw [hRad false]
        exact le_of_not_gt hIn
      · exact hOther.le

    rw [firstModeStoppedH_outer
      G q p a b u h R lam d ε (ε^8)
      χ c ell hOutside]

    -- Preserve the actual LOWER lens label.
    -- The collar profile has not reached
    -- its radial transition.

    have hLabel :
        endpointTwoLipAngularRegion false
          (lensTurnAngleAtSq
            (ε^8) G.Q.c₁ G.Q.C₁)
          (G.F false z) =
        endpointCircleLensRegion false
          (G.F false z) := by

      rw [endpointTwoLipAngularRegion_profile_collar
        hc false hzF.le]

      simp [endpointTwoLipAngularRegion,
        endpointCircleLensRegion,endpointLensUpper]

    rw [d8ActualStoppedOuterLensLabel_endpoint
      G.E G.Q G.F (ε^8) χ false
      hOrder hzBand.1
      ⟨hzR,hzF.trans_le hClip⟩,hLabel]

    simp only [Hout,S,firstModeLipRawRow,
      if_neg hIn]

end
end Nuttall.DeficitII
