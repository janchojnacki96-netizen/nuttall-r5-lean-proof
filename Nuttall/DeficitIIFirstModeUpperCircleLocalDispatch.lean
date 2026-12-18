-- Nuttall/DeficitIIFirstModeUpperCircleLocalDispatch.lean

import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitICauchyActualStoppedHCircle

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
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal upper-circle dispatch at radius ε⁸.

    The stopped evaluator, coefficient vector,
    chart, phase and outer model are unchanged.

    This identity holds on an ambient neighborhood.
    It does not assert continuity at circle nodes
    or equality of the two ordinary banks. -/
theorem firstMode_upper_circle_local_dispatch
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    (χ : ℝ → ℝ)
    (c : Fin p → ℂ)
    {F₁ F₂ Z₁ : ℂ → ℂ}
    (C : Chart G.Q (G.E true).chart.tip
      (G.F true) F₁ F₂
      (G.E true).chart.Z Z₁ 1)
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
      ‖(G.E true).chart.tip-
        (G.E false).chart.tip‖)
    (hUC : G.Q.U<G.Q.C₁)
    (hClip : G.Q.C₁*ε^8≤G.Q.S)
    {w : ℂ}
    (hw : ‖w-(G.E true).chart.tip‖=ε^8) :

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let S := fun z =>
      firstModeLensRow
        (endpointCircleLensRegion true (G.F true z))
        q p a b u h R lam d ε χ c ell z

    let Hin := fun z =>
      WithLp.toLp 2 (S z ᵥ* (PU z)⁻¹)

    let Hout := fun z =>
      WithLp.toLp 2
        (S z ᵥ* firstModeOuterModelInv a b d χ z)

    firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
      =ᶠ[𝓝 w]
      (fun z =>
        if ‖z-(G.E true).chart.tip‖<ε^8
        then Hin z else Hout z) := by

  classical
  intro ell φ PU S Hin Hout

  have hwR :
      w∈closedBall (G.E true).chart.tip G.Q.R := by
    rw [mem_closedBall,dist_eq_norm,hw]
    exact hρR.le

  have hModel :
      ‖G.F true w‖<G.Q.C₁*ε^8 := by

    have he := C.forward_norm_le_dist_tip hwR
    rw [hw] at he

    exact he.trans_lt
      (mul_lt_mul_of_pos_right hUC hρ)

  have hFC :
      ContinuousAt (G.F true) w :=
    (C.forward w hwR).1.continuousAt

  have hNF :
      ∀ᶠ z in 𝓝 w,
        ‖G.F true z‖<G.Q.C₁*ε^8 :=
    hFC.norm.tendsto.eventually
      (Iio_mem_nhds hModel)

  have hNorm : Continuous
      (fun z : ℂ =>
        ‖z-(G.E true).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm

  have hNR :
      ∀ᶠ z in 𝓝 w,
        ‖z-(G.E true).chart.tip‖<G.Q.R :=
    hNorm.continuousAt.tendsto.eventually
      (Iio_mem_nhds (hw.symm ▸ hρR))

  -- Existing Part I geometric admission:
  -- own endpoint band and opposite disk clearance.

  have hBand :=
    d8ActualStoppedCircle_eventually_height_and_other_disk
      G.E G.Q true hRad hWidth
      hLower hUpper hSeparate hw

  have hc : 0<G.Q.C₁*ε^8 :=
    mul_pos (G.Q.U_pos.trans hUC) hρ

  filter_upwards [hNF,hNR,hBand]
    with z hzF hzR hzBand

  have hOther :
      (G.E false).ρ<
        ‖z-(G.E false).chart.tip‖ :=
    hzBand.2

  by_cases hIn :
      ‖z-(G.E true).chart.tip‖<ε^8

  · -- Inside the actual upper Airy disk.

    simp only [firstModeStoppedH,
      if_neg (not_lt_of_ge hOther.le),
      hRad true,if_pos hIn,if_true,
      Hin,S,PU,φ]

  · -- Outside both actual Airy disks.

    have hOutside (e : Bool) :
        (G.E e).ρ≤
          ‖z-(G.E e).chart.tip‖ := by

      cases e

      · exact hOther.le

      · rw [hRad true]
        exact le_of_not_gt hIn

    rw [firstModeStoppedH_outer
      G q p a b u h R lam d ε (ε^8)
      χ c ell hOutside]

    -- The outer lens profile is still in its
    -- exact collar regime near this circle.

    have hLabel :
        endpointTwoLipAngularRegion true
          (lensTurnAngleAtSq
            (ε^8) G.Q.c₁ G.Q.C₁)
          (G.F true z) =
        endpointCircleLensRegion true
          (G.F true z) := by

      rw [endpointTwoLipAngularRegion_profile_collar
        hc true hzF.le]

      simp [endpointTwoLipAngularRegion,
        endpointCircleLensRegion,endpointLensUpper]

    rw [d8ActualStoppedOuterLensLabel_endpoint
      G.E G.Q G.F (ε^8) χ true
      hOrder hzBand.1
      ⟨hzR,hzF.trans_le hClip⟩,hLabel]

    simp only [Hout,S,firstModeLipRawRow,
      if_neg hIn]

end
end Nuttall.DeficitII
