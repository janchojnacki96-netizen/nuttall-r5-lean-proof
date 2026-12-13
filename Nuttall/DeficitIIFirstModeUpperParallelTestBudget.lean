import Nuttall.DeficitIISameStationaryShift
import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation

open scoped Interval Topology

noncomputable section

set_option maxHeartbeats 1500000

/-- Quantitative vertical counterpart of A49.

    The same D9-sized stationary root is retained.
    No new root or saddle is selected. -/
theorem c65_uniform_vertical_displacement
    (A B : ℝ)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∃ εmax > 0,

    ∀ {e lam : ℝ}
      (S : TempoA16Saddle e lam)
      (z : ℂ),

      0 < e →
      e ≤ 1 →
      e < εmax →

      |S.a| ≤ A*e^3 →

      (7/16:ℝ)*‖z‖ ≤
        ‖((B*e:ℝ):ℂ)‖ →

      z*tempoSaddleH
        S.a S.b S.u S.h S.R e (z^2) =
          ((B*e:ℝ):ℂ) →

      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b := by

  obtain ⟨r,hr,N,hN,hLip⟩ :=
    d31_joint_multiplier_lipschitz

  let T := d25JointSize B A
  let r₀ := min r (1/(16*N))

  have hT : 0 < T := by
    unfold T d25JointSize
    exact
      (show 0 < 16*B/7 by positivity).trans_le
        (le_max_right _ _)

  have hr₀ : 0 < r₀ :=
    lt_min hr (by positivity)

  refine ⟨min r₀ 1/T,
    div_pos (lt_min hr₀ zero_lt_one) hT,?_⟩

  intro e lam S z he he1 hs ha hz hstat

  have hSize : d25JointSize B A*e < min r₀ 1 := by
    have H := (lt_div_iff₀ hT).mp hs
    simpa only [T,mul_comm] using H

  have hX :=
    (d25_physical_joint_ball
      (B:=B) (C:=A) (r:=r₀)
      S hB.le he.le he1 hA ha hz hSize).2

  let P := c18Params S.a S.b S.u S.h S.R e

  change (P,z^2) ∈ ball tempoJointBase r₀ at hX

  have hX' : (P,z^2) ∈ ball tempoJointBase r :=
    ball_subset_ball (min_le_left _ _) hX

  have hsqrt : Real.sqrt (2*(2:ℝ)) = 2 := by
    rw [show (2:ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hbase : tempoJointH tempoJointBase = 1 := by
    have H := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at H
    simpa [tempoJointBase,hsqrt] using H

  let H := tempoSaddleH S.a S.b S.u S.h S.R e

  have hH := hLip (P,z^2) hX'
    tempoJointBase (mem_ball_self hr)

  have hLiteral : tempoJointH (P,z^2) = H (z^2) :=
    tempoJointH_literal S.a S.b S.u S.h S.R e (z^2)

  rw [hLiteral,hbase] at hH

  have hDist :
      dist (P,z^2) tempoJointBase < 1/(16*N) :=
    (mem_ball.mp hX).trans_le (min_le_right _ _)

  have hNear : ‖H (z^2)-1‖ ≤ 1/16 := by
    apply hH.trans
    have J := (lt_div_iff₀
      (show 0 < 16*N by positivity)).mp hDist
    nlinarith only [J]

  have hzK : ‖z‖ ≤ (16/7)*(B*e) := by
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at hz
    linarith only [hz]

  have hstat' : z*H (z^2) = ((B*e:ℝ):ℂ) :=
    hstat

  have hError :
      ‖z-((B*e:ℝ):ℂ)‖ ≤ B*e/4 := by

    rw [show z-((B*e:ℝ):ℂ) =
        z*(1-H (z^2)) by rw [←hstat']; ring,
      norm_mul,norm_sub_rev (1:ℂ) (H (z^2))]

    calc
      _ ≤ ((16/7)*(B*e))*(1/16) :=
        mul_le_mul hzK hNear
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_pos hB he]

  have hRe :=
    (Complex.abs_re_le_norm
      (z-((B*e:ℝ):ℂ))).trans hError

  have hIm :=
    (Complex.abs_im_le_norm
      (z-((B*e:ℝ):ℂ))).trans hError

  rw [Complex.sub_re,Complex.ofReal_re] at hRe
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hIm

  have hReLo : (3/4)*(B*e) ≤ z.re := by
    linarith only [(abs_le.mp hRe).1]

  have hRe₂ :=
    pow_le_pow_left₀
      (show 0 ≤ (3/4)*(B*e) by positivity)
      hReLo 2

  have hIm₂ : z.im^2 ≤ (B*e/4)^2 := by
    obtain ⟨hlo,hhi⟩ := abs_le.mp hIm
    have hp := mul_nonneg
      (sub_nonneg.mpr hhi)
      (show 0 ≤ B*e/4+z.im by
        linarith only [hlo])
    nlinarith only [hp]

  change (B^2/2)*e^2 ≤
    (cartPoint S.a S.b+I*z^2).im-S.b

  have hzRe : (z ^ 2).re = z.re*z.re-z.im*z.im :=
    (congrArg Complex.re (pow_two z)).trans (Complex.mul_re z z)
  rw [Complex.add_im,cartPoint_im,Complex.I_mul_im,hzRe]

  nlinarith only [hRe₂,hIm₂]

/-- Upper parallel arm on the SAME stopped
    native geometry.

    The displacement is established at its
    actual initial model radius 2*C₁*ρ.

    Both banks are covered by the parameter
    `right`, separately, with the same bound. -/
theorem c65_native_upper_parallel_clearance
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

    (he : 0 < e)
    (hB : 0 < B)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)

    (hRadius : (stop.E true).ρ = e^8)

    (hTip : (stop.E true).chart.tip =
      cartPoint S.a S.b)

    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    (hStop : 2*(stop.Q.C₁*e^8) ≤ E)
    (hStopS : E < stop.Q.S)

    -- The original retained radial parent.
    (hLiteral :
      (stop.R right (.inl (true,true))
        ).StoppedRadialLiteral
          U (endpointLensUpper true right)
          true (stop.E true).ρ
          stop.Q.c₁ stop.Q.C₁ E)

    -- Output of the preceding producer.
    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    -- Pure scalar comparison of e^8 and e^2.
    (hScale :
      2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :

    let R := stop.R right (.inl (true,true))
    let w := c18W S.a S.b z
    let δ := (B^2/4)*e^2
    let V := d8LensTurnSpeedCap dlo

    let A (j : Fin R.cells.count) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,.inl (true,true)),j⟩

    0 ≤ R.parentLength ∧

    (∀ s ∈ Icc 0 R.parentLength,
      δ+(stop.Q.my/V)*s ≤
        ‖R.parentPoint s-w‖) ∧

    (∀ j, w ∉ (A j).closedSource ∧
      ∀ s ∈ (A j).support,
        δ+(stop.Q.my/V)*(R.start j+s) ≤
          ‖(A j).point s-w‖) ∧

    (∫ s in Icc 0 R.parentLength,
      1/‖R.parentPoint s-w‖^2) ≤
        4*V/(stop.Q.my*B^2*e^2) := by

  intro R w δ V A

  let ρ := e^8
  let j := endpointLensUpper true right
  let m := stop.Q.c₁*ρ
  let d := stop.Q.C₁*ρ

  let u := d8PhysicalLensTurnD
    U.Z₁ ρ stop.Q.c₁ stop.Q.C₁ j

  let P := cauchyCurveArclengthParam
    (fun r => U.Z
      (lensTransition ρ stop.Q.c₁ stop.Q.C₁ j r))
    u (2*d) (d/2) stop.Q.S

  let ν := cauchyCurveArclengthTangent
    u (2*d) (d/2) stop.Q.S

  let L := cauchyCurveArclength u (2*d) E

  let κ := d8LensSubdivisionCurvature
    dlo dhi stop.Q.K ρ stop.Q.C₁

  let k := stop.Q.my/V

  have hρ : 0 < ρ := by
    unfold ρ
    positivity

  have hC : 0 < stop.Q.C₁ := by
    linarith only [stop.Q.c₁_pos,hSmall]

  have hd : 0 < d := mul_pos hC hρ

  have hm : 0 < m :=
    mul_pos stop.Q.c₁_pos hρ

  have hm₂ : 2*m ≤ d := by
    dsimp [m,d]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hSmall hρ.le

  have hmLt : m < 2*d := by
    linarith only [hm,hm₂]

  have hV : 0 < V := by
    unfold V d8LensTurnSpeedCap
    positivity

  have hk : 0 < k :=
    div_pos stop.Q.my_pos hV

  have hδ : 0 < δ := by
    unfold δ
    positivity

  have hLit : R.LiteralParent P ν κ L := by
    rw [hRadius] at hLiteral
    exact hLiteral

  have HR :=
    U.regular_lensParallel j
      hρ stop.Q.c₁_pos hC hSmall
      hdlo hdhi hStop hStopS

  have hArc := HR.arclengthParam

  have hL : 0 ≤ L :=
    hArc.toFiniteArcData.length_nonneg

  have hParentLen : 0 ≤ R.parentLength := by
    rw [hLit.parentLength]
    exact hL

  -- Actual starting model point has
  -- norm exactly 2*C₁*ρ.
  have hModelNorm :
      ‖lensHorizontal m j (2*d)‖ = 2*d := by

    rw [←lensBeta_polar_eq_horizontal
      m (2*d) j hm.le hmLt]

    exact lensPoint_norm _ _ _
      (by positivity)

  have hSpos : 0 < stop.Q.S :=
    (show 0 < 2*d by positivity).trans_le
      (hStop.trans hStopS.le)

  have hDisk :
      lensHorizontal m j (2*d) ∈
        closedBall (0:ℂ) stop.Q.S := by

    rw [mem_closedBall,dist_zero_right,hModelNorm]

    exact hStop.trans hStopS.le

  have hDriftNorm :=
    C.distortion 0 (mem_closedBall_self hSpos.le)
      (lensHorizontal m j (2*d)) hDisk

  rw [C.zero,sub_zero,hModelNorm] at hDriftNorm

  have hStart :=
    (Complex.im_le_norm
      (U.Z (lensHorizontal m j (2*d)) -
        (stop.E true).chart.tip)).trans hDriftNorm

  have hTipIm := congrArg Complex.im hTip
  rw [cartPoint_im] at hTipIm
  rw [Complex.sub_im,hTipIm] at hStart

  have hDrift : stop.Q.V*(2*d) ≤ δ := by

    calc
      _ = (2*stop.Q.V*stop.Q.C₁*e^6)*e^2 := by
        dsimp [d,ρ]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hScale
          (sq_nonneg e)

  have hVertical' : (B^2/2)*e^2 ≤ w.im-S.b :=
    hVertical

  have hBase :
      δ ≤ w.im-(U.Z
        (lensHorizontal m j (2*d))).im := by

    dsimp [δ] at hDrift ⊢
    nlinarith only [hVertical',hStart,hDrift]

  -- Along the actual upper parallel arm
  -- the physical height decreases.
  have hGap (s : ℝ) (hs : s ∈ Icc 0 L) :
      δ+k*s ≤ ‖P s-w‖ := by

    let r := cauchyCurveArclengthInv
      u (2*d) (d/2) stop.Q.S s

    have hr : r ∈ Icc (2*d) E :=
      HR.inverse_mem hs

    have hLen : s ≤ V*(r-2*d) :=
      (HR.inverse_length_budgets hs).1

    have hInc :=
      d8PhysicalParallelLens_signedHeight_increment
        C j hm.le hmLt hStopS.le
        (show 2*d ∈ Icc (2*d) E from
          ⟨le_rfl,hStop⟩)
        hr hr.1

    simp only [neg_one_mul] at hInc

    have hPoint : P s =
        U.Z (lensHorizontal m j r) := by

      change U.Z
        (lensTransition ρ stop.Q.c₁
          stop.Q.C₁ j r) = _

      exact congrArg U.Z
        (lensTransition_right_value_D
          ρ stop.Q.c₁ stop.Q.C₁ r j
          hρ stop.Q.c₁_pos hC hSmall hr.1).1

    have hRate : k*s ≤ stop.Q.my*(r-2*d) := by

      calc
        _ ≤ k*(V*(r-2*d)) :=
          mul_le_mul_of_nonneg_left hLen hk.le
        _ = _ := by
          unfold k
          field_simp [hV.ne'] <;> ring

    have hNorm := Complex.im_le_norm (w-P s)

    rw [Complex.sub_im,
      norm_sub_rev w (P s),hPoint] at hNorm

    rw [hPoint]
    linarith only [hBase,hInc,hRate,hNorm]

  have hParentGap (s : ℝ)
      (hs : s ∈ Icc 0 R.parentLength) :
      δ+k*s ≤ ‖R.parentPoint s-w‖ := by

    rw [hLit.parentLength] at hs
    rw [hLit.point]
    exact hGap s hs

  -- Exact transfer to every original native cell.
  have hNative (i : Fin R.cells.count)
      (s : ℝ) (hs : s ∈ (A i).support) :
      δ+k*(R.start i+s) ≤
        ‖(A i).point s-w‖ := by

    change s ∈ (R.cells.source i).support at hs

    change δ+k*(R.start i+s) ≤
      ‖(R.cells.source i).point s-w‖

    rw [(R.chart i).point hs]

    exact hParentGap _
      ((R.chart i).parentParameter_mem s hs)

  have hOff (i : Fin R.cells.count) :
      w ∉ (A i).closedSource := by

    apply (A i).notMem_closedSource_of_lowerGap hδ

    intro s hs

    have h := hNative i s hs

    have ht :=
      (R.chart i).parentParameter_mem s hs

    have hn := mul_nonneg hk.le ht.1

    linarith only [h,hn]

  -- Integrate the affine inverse-square envelope
  -- once in the actual parent arclength.
  let F (s : ℝ) := 1/(δ+k*s)^2

  have hDen (s : ℝ)
      (hs : s ∈ Icc 0 R.parentLength) :
      0 < δ+k*s :=
    add_pos_of_pos_of_nonneg hδ
      (mul_nonneg hk.le hs.1)

  have hFc : ContinuousOn F
      (Icc 0 R.parentLength) := by

    unfold F
    apply continuousOn_const.div (by fun_prop)
    intro s hs
    exact pow_ne_zero 2 (hDen s hs).ne'

  have hPC : ContinuousOn R.parentPoint
      (Icc 0 R.parentLength) := by

    rw [hLit.point,hLit.parentLength]
    exact hArc.toFiniteArcData.continuousOn

  have hActualC : ContinuousOn
      (fun s => 1/‖R.parentPoint s-w‖^2)
      (Icc 0 R.parentLength) := by

    apply continuousOn_const.div
      ((hPC.sub continuousOn_const).norm.pow 2)

    intro s hs

    exact pow_ne_zero 2
      ((hDen s hs).trans_le
        (hParentGap s hs)).ne'

  have hMono :=
    intervalIntegral.integral_mono_on (μ := volume) hParentLen
      (hActualC.intervalIntegrable_of_Icc hParentLen)
      (hFc.intervalIntegrable_of_Icc hParentLen)
      (fun s hs => by
        unfold F
        exact div_le_div_of_nonneg_left
          (by norm_num)
          (pow_pos (hDen s hs) 2)
          (pow_le_pow_left₀
            (hDen s hs).le (hParentGap s hs) 2))

  have hDeriv (s : ℝ)
      (hs : s ∈ Icc 0 R.parentLength) :
      HasDerivAt
        (fun t => -(1/k)/(δ+k*t)) (F s) s := by

    have hLin :
        HasDerivAt (fun t => δ+k*t) k s := by

      have HH := (hasDerivAt_const s δ).add
        ((hasDerivAt_id' s).const_mul k)
      change HasDerivAt (fun t : ℝ => δ+k*t) (0+k*1) s at HH
      simpa only [mul_one,zero_add] using HH

    have H :=
      (hasDerivAt_const s (-(1/k))).div
        hLin (hDen s hs).ne'

    convert H using 1 <;>
      dsimp [F] <;>
      field_simp [hk.ne',(hDen s hs).ne'] <;> ring

  have hFTC :
      (∫ s in 0..R.parentLength, F s) =
        -(1/k)/(δ+k*R.parentLength) -
          (-(1/k)/(δ+k*0)) := by

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(1/k)/(δ+k*t)) (f' := F)

    · intro s hs
      exact hDeriv s
        (by simpa only [uIcc_of_le hParentLen]
          using hs)

    · exact hFc.intervalIntegrable_of_Icc hParentLen

  have hEnd : 0 < δ+k*R.parentLength :=
    hDen _ ⟨hParentLen,le_rfl⟩

  have hMass :
      (∫ s in 0..R.parentLength, F s) ≤
        1/(k*δ) := by

    rw [hFTC]

    calc
      _ = 1/(k*δ) -
          (1/k)/(δ+k*R.parentLength) := by
        field_simp [hk.ne',hδ.ne',hEnd.ne']
          <;> ring
      _ ≤ _ := sub_le_self _
        (by positivity)

  have hScaleExact :
      1/(k*δ) =
        4*V/(stop.Q.my*B^2*e^2) := by

    dsimp [k,δ]

    field_simp
      [stop.Q.my_pos.ne',hB.ne',he.ne',hV.ne']
      <;> ring

  refine ⟨hParentLen,hParentGap,
    fun i => ⟨hOff i,hNative i⟩,?_⟩

  calc
    _ ≤ ∫ s in 0..R.parentLength, F s := by

      simpa only [
        intervalIntegral.integral_of_le hParentLen,
        integral_Icc_eq_integral_Ioc] using hMono

    _ ≤ _ := hMass.trans_eq hScaleExact

end
end Nuttall.DeficitII
