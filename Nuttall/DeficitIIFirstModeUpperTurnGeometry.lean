import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitIISameStationaryShift
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation

open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 1000000

/-- C68: the actual upper turning family.

    Exact native length sum from C59.
    Physical clearance from the original inverse
    chart and the vertical displacement of C65.

    No monotonicity of the turning angle or
    physical height is assumed. -/
theorem c68_native_upper_turn_geometry
    (stop : D10ActualStoppedContour)
    {e lam B dlo dhi E : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (right : Bool)

    {FU Fc₁ Fc₂ : ℂ → ℂ}

    (U : PhysicalEndpointInverseCertificate
      (stop.E true).chart.tip FU
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q
      (stop.E true).chart.tip
      (stop.F true) Fc₁ Fc₂
      U.Z U.Z₁ 1)

    (hB : 0 < B)
    (he : 0 < e)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)

    (hRadius :
      (stop.E true).ρ = e^8)

    (hTip :
      (stop.E true).chart.tip =
        cartPoint S.a S.b)

    (hρadm :
      e^8 ∈ Ioc 0 stop.Q.ρmax)

    (hSmall :
      2*stop.Q.c₁ ≤ stop.Q.C₁)

    -- The SAME retained turning parent.
    (hLiteral :
      (stop.R right (.inl (true,false))
        ).StoppedRadialLiteral
          U (endpointLensUpper true right)
          false (stop.E true).ρ
          stop.Q.c₁ stop.Q.C₁ E)

    -- C65, at the same actual stationary root.
    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    -- The same scalar comparison as C65.
    (hScale :
      2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :

    let R := stop.R right (.inl (true,false))
    let w := c18W S.a S.b z
    let V := d8LensTurnSpeedCap dlo
    let δ := (B^2/4)*e^2

    let A (i : Fin R.cells.count) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,.inl (true,false)),i⟩

    -- Exact total native arclength.
    (∑ i : Fin R.cells.count,
      (volume : Measure ℝ).real (A i).support)
        = R.parentLength ∧

    0 ≤ R.parentLength ∧

    R.parentLength ≤ V*stop.Q.C₁*e^8 ∧

    -- Includes the closure of every native cell.
    (∀ i v, v ∈ (A i).closedSource →
      δ ≤ ‖v-w‖) ∧

    -- The actual local C56 exclusion.
    (∀ i, w ∉ (A i).closedSource) := by

  classical
  intro R w V δ A

  let ρ := e^8
  let d := stop.Q.C₁*ρ
  let j := endpointLensUpper true right

  let ψ (t : ℝ) :=
    U.Z (lensTransition ρ
      stop.Q.c₁ stop.Q.C₁ j t)

  let u := d8PhysicalLensTurnD
    U.Z₁ ρ stop.Q.c₁ stop.Q.C₁ j

  let L := cauchyCurveArclength u d (2*d)

  let P := cauchyCurveArclengthParam
    ψ u d (d/2) stop.Q.S

  let ν := cauchyCurveArclengthTangent
    u d (d/2) stop.Q.S

  let κ := d8LensSubdivisionCurvature
    dlo dhi stop.Q.K ρ stop.Q.C₁

  have hρ : 0 < ρ := hρadm.1

  have hC : 0 < stop.Q.C₁ := by
    linarith only [stop.Q.c₁_pos,hSmall]

  have hd : 0 < d := mul_pos hC hρ

  have hδ : 0 < δ := by
    unfold δ
    positivity

  -- Original chart room, from the actual
  -- admissible eighth-order radius.
  have hCap : 2*d < stop.Q.S := by

    have H :
        2*d ≤ stop.Q.lower :=
      stop.Q.transition_radius hρadm

    have H' : stop.Q.lower < stop.Q.S := by

      unfold Scales.lower

      linarith only [stop.Q.t₀_pos,
        stop.Q.t₀_lt_t₁,stop.Q.t₁_lt_S]

    exact H.trans_lt H'

  -- Retain the literal turn parametrization.
  have hLit : R.LiteralParent P ν κ L := by

    rw [hRadius] at hLiteral

    exact hLiteral

  have HR :=
    U.regular_lensTurn j
      hρ stop.Q.c₁_pos hC hSmall
      hdlo hdhi hCap

  have hL : 0 ≤ L :=
    HR.arclengthParam.toFiniteArcData.length_nonneg

  have hLength : L ≤ V*d := by

    calc
      _ ≤ V*(2*d-d) := HR.length_bounds.2
      _ = _ := by ring

  -- C59: no estimate through cell count.
  have hSum :
      (∑ _ : Fin R.cells.count, R.length) =
        R.parentLength := by

    rw [hLit.parentLength]

    exact c59_literal_parent_length_sum
      R hLit

  have hMeasure :
      (∑ i : Fin R.cells.count,
        (volume : Measure ℝ).real (A i).support)
        = R.parentLength := by

    calc
      _ = ∑ _ : Fin R.cells.count, R.length := by

        apply Finset.sum_congr rfl
        intro i _

        change
          (volume : Measure ℝ).real
            (R.cells.source i).support =
              R.length

        rw [(R.chart i).support,
          Real.volume_real_Icc_of_le
            (R.chart i).shortData.length_nonneg,
          sub_zero]

      _ = _ := hSum

  -- Exact physical parent carrier.
  have hParentImage :
      (stop.N right (.inl (true,false))
        ).closedSource =
          ψ '' Icc d (2*d) := by

    rw [← R.parentCarrier,
      hLit.point,hLit.parentLength]

    exact HR.arclengthParam_image

  -- The complete model turn has radius
  -- between d and 2*d.
  have hSpos : 0 < stop.Q.S :=
    (show 0 < 2*d by positivity).trans hCap

  have hDrift (t : ℝ)
      (ht : t ∈ Icc d (2*d)) :

      ‖ψ t-(stop.E true).chart.tip‖
        ≤ stop.Q.V*(2*d) := by

    have ht₀ : 0 ≤ t := hd.le.trans ht.1

    have hModel :
        ‖lensTransition ρ stop.Q.c₁
          stop.Q.C₁ j t‖ = t :=
      lensPoint_norm t j _ ht₀

    have hDisk :
        lensTransition ρ stop.Q.c₁
          stop.Q.C₁ j t ∈
            closedBall (0:ℂ) stop.Q.S := by

      rw [mem_closedBall,dist_zero_right,
        hModel]

      exact ht.2.trans hCap.le

    have H :=
      C.distortion 0
        (mem_closedBall_self hSpos.le)
        _ hDisk

    rw [C.zero,sub_zero,hModel] at H

    change
      ‖ψ t-(stop.E true).chart.tip‖ ≤
        stop.Q.V*t at H

    exact H.trans
      (mul_le_mul_of_nonneg_left
        ht.2 stop.Q.V_pos.le)

  -- Eighth-order chart drift is absorbed
  -- by the quadratic vertical saddle room.
  have hDriftSmall :
      stop.Q.V*(2*d) ≤ δ := by

    calc
      _ = (2*stop.Q.V*stop.Q.C₁*e^6)*e^2 :=
        by dsimp [d,ρ]; ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hScale (sq_nonneg e)

  have hVertical' :
      (B^2/2)*e^2 ≤ w.im-S.b :=
    hVertical

  have hGap (i : Fin R.cells.count)
      (v : ℂ) (hv : v ∈ (A i).closedSource) :

      δ ≤ ‖v-w‖ := by

    have hp :
        v ∈ (stop.N right (.inl (true,false))
          ).closedSource :=

      R.cells.source_subset_parent i hv

    rw [hParentImage] at hp

    obtain ⟨t,ht,rfl⟩ := hp

    have H :=
      (Complex.im_le_norm
        (ψ t-(stop.E true).chart.tip)).trans
          (hDrift t ht)

    rw [Complex.sub_im,hTip,cartPoint_im] at H

    have H' :=
      Complex.im_le_norm (w-ψ t)

    rw [Complex.sub_im,
      norm_sub_rev w (ψ t)] at H'

    dsimp [δ] at hDriftSmall ⊢

    nlinarith only
      [hVertical',H,H',hDriftSmall]

  have hOff (i : Fin R.cells.count) :
      w ∉ (A i).closedSource := by

    intro H

    have J := hGap i w H

    rw [sub_self,norm_zero] at J

    exact (not_le_of_gt hδ) J

  refine ⟨hMeasure,?_,?_,hGap,hOff⟩

  · rw [hLit.parentLength]
    exact hL

  · rw [hLit.parentLength]

    calc
      _ ≤ V*d := hLength
      _ = _ := by dsimp [d,ρ]; ring

end
end Nuttall.DeficitII
