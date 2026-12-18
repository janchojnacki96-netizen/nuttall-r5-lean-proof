import Nuttall.DeficitICauchyActualStoppedLipRefinements
import Nuttall.DeficitIISaddleStationaryIdentification
import Nuttall.DeficitIISameStationaryShift
import Nuttall.DeficitIIFirstModeLensForcing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles

open scoped BigOperators ENNReal Interval

noncomputable section

set_option maxHeartbeats 1500000

/-- Integrate the decreasing inverse-square envelope
    over the actual native subdivision, without
    multiplying by the number of cells. -/
private theorem c64_height_family_energy
    {P : CauchyAnalyticSource}
    (R : CauchyPhysicalNativeArcRefinement P)
    {g : ℝ → ℝ} {a b V : ℝ} {w : ℂ}
    (H : CauchyPhysicalGraphHeightBudget
      R.parentPoint g R.parentLength a b V)
    (hL : 0 ≤ R.parentLength)
    (hd : 0 < w.im-b) :

    (∀ j, w ∉ (R.cells.source j).closedSource) ∧

    (∑ j : Fin R.cells.count,
      ∫ s in (R.cells.source j).support,
        ‖(R.cells.source j).tangent s‖^2 /
          ‖(R.cells.source j).point s-w‖^2)
      ≤
        V*((w.im-b)⁻¹ -
          (w.im-b+R.parentLength/V)⁻¹) := by

  classical

  let L := R.parentLength
  let d := w.im-b

  let J (j : Fin R.cells.count) :=
    Icc (R.start j) (R.start j+R.length)

  let D (t : ℝ) := d+(L-t)/V
  let F (t : ℝ) := 1/(D t)^2

  have hV := H.speed_pos

  have hD (t : ℝ) (ht : t ∈ Icc 0 L) :
      0 < D t := by
    exact add_pos_of_pos_of_nonneg hd
      (div_nonneg (sub_nonneg.mpr ht.2) hV.le)

  -- The actual distance grows along the parent
  -- arclength away from its upper endpoint.
  have hGap (t : ℝ) (ht : t ∈ Icc 0 L) :
      D t ≤ ‖R.parentPoint t-w‖ := by

    have H₁ :=
      (div_le_iff₀ hV).2
        (by
          simpa only [mul_comm] using
            H.fromRight t ht)

    have H₂ :=
      Complex.im_le_norm (w-R.parentPoint t)

    rw [Complex.sub_im,
      norm_sub_rev w (R.parentPoint t)] at H₂

    dsimp [D,d]
    linarith only [H₁,H₂]

  have hNativeGap
      (j : Fin R.cells.count)
      (s : ℝ)
      (hs : s ∈ (R.cells.source j).support) :
      D (R.start j+s) ≤
        ‖(R.cells.source j).point s-w‖ := by

    rw [(R.chart j).point hs]

    exact hGap _
      ((R.chart j).parentParameter_mem s hs)

  have hOff (j : Fin R.cells.count) :
      w ∉ (R.cells.source j).closedSource := by

    apply
      (R.cells.source j
        ).notMem_closedSource_of_lowerGap hd

    intro s hs

    have H₁ := hNativeGap j s hs
    have H₂ := (R.chart j).parentParameter_mem s hs

    have H₃ : 0 ≤
        (L-(R.start j+s))/V :=
      div_nonneg
        (sub_nonneg.mpr H₂.2) hV.le

    dsimp [D] at H₁
    linarith only [H₁,H₃]

  have hSub (j : Fin R.cells.count) :
      J j ⊆ Icc 0 L := by

    intro t ht

    have H₁ := (R.chart j).boundedParameterInterval

    exact ⟨H₁.1.trans ht.1,
      ht.2.trans H₁.2⟩

  -- Injectivity of the actual parent follows
  -- from its quantitative physical height.
  have hInj :
      InjOn R.parentPoint (Icc 0 L) := by

    intro s hs t ht he

    rcases le_total s t with h|h

    · have H₁ := H.between s hs t ht h
      rw [he,sub_self,mul_zero] at H₁
      linarith only [H₁,h]

    · have H₁ := H.between t ht s hs h
      rw [he,sub_self,mul_zero] at H₁
      linarith only [H₁,h]

  have hImage
      (j : Fin R.cells.count)
      (t : ℝ) (ht : t ∈ J j) :
      R.parentPoint t ∈
        (R.cells.source j).closedSource := by

    have hs :
        t-R.start j ∈
          (R.cells.source j).support := by

      rw [(R.chart j).support]

      exact ⟨by linarith only [ht.1],
        by linarith only [ht.2]⟩

    apply subset_closure

    refine ⟨t-R.start j,hs,?_⟩

    rw [(R.chart j).point hs]

    congr 1 <;> ring

  -- No new equal-spacing assumption.
  -- Existing finite physical contacts imply
  -- a.e. disjointness in parent arclength.
  have hDisjoint :
      Pairwise
        (fun i j => AEDisjoint volume (J i) (J j)) := by

    intro i j hij

    change volume (J i ∩ J j) = 0

    have hFinite :
        (J i ∩ J j).Finite := by

      apply Set.Finite.of_injOn
        (f := R.parentPoint)
        (t := (R.cells.source i).closedSource ∩
          (R.cells.source j).closedSource)

      · intro t ht
        exact ⟨hImage i t ht.1,
          hImage j t ht.2⟩

      · exact hInj.mono
          (fun t ht => hSub i ht.1)

      · exact R.cells.finiteContacts i j hij

    exact hFinite.measure_zero volume

  have hFc : ContinuousOn F (Icc 0 L) := by

    unfold F

    apply continuousOn_const.div
      (by unfold D; fun_prop)

    intro t ht
    exact pow_ne_zero 2 (hD t ht).ne'

  have hFi : IntegrableOn F (Icc 0 L) :=
    hFc.integrableOn_Icc

  -- Each actual native tangent has unit norm.
  -- Retain the exact offset in the denominator.
  have hCell (j : Fin R.cells.count) :

      (∫ s in (R.cells.source j).support,
        ‖(R.cells.source j).tangent s‖^2 /
          ‖(R.cells.source j).point s-w‖^2)
        ≤ ∫ t in J j, F t := by

    let C := R.chart j

    let f (s : ℝ) :=
      1/‖R.parentPoint (R.start j+s)-w‖^2

    have hlen := C.shortData.length_nonneg

    have hParam (s : ℝ) (hs : s ∈ Icc 0 R.length) :
        R.start j+s ∈ Icc 0 L :=
      C.parentParameter_mem s
        (C.support.symm ▸ hs)

    have hfc :
        ContinuousOn f (Icc 0 R.length) := by

      apply continuousOn_const.div

      · exact
          (C.shortData.toFiniteArcData.continuousOn.sub
            continuousOn_const).norm.pow 2

      · intro s hs

        exact pow_ne_zero 2
          ((hD _ (hParam s hs)).trans_le
            (hGap _ (hParam s hs))).ne'

    have hGc :
        ContinuousOn
          (fun s => F (R.start j+s))
          (Icc 0 R.length) :=
      hFc.comp
        (continuous_const.add continuous_id).continuousOn
        hParam

    calc
      _ = ∫ s in Icc 0 R.length, f s := by

        rw [C.support]

        apply setIntegral_congr_fun measurableSet_Icc

        intro s hs

        have hs' :
            s ∈ (R.cells.source j).support :=
          C.support.symm ▸ hs

        have hu :
            ‖R.parentTangent (R.start j+s)‖ = 1 :=
          C.shortData.unit s hs

        dsimp only [f]
        rw [C.point hs',C.tangent hs',hu,one_pow]

      _ ≤ ∫ s in Icc 0 R.length,
          F (R.start j+s) := by

        apply setIntegral_mono_on
          hfc.integrableOn_Icc
          hGc.integrableOn_Icc measurableSet_Icc

        intro s hs

        unfold f F

        exact div_le_div_of_nonneg_left
          (by norm_num)
          (pow_pos (hD _ (hParam s hs)) 2)
          (pow_le_pow_left₀
            (hD _ (hParam s hs)).le
            (hGap _ (hParam s hs)) 2)

      _ = ∫ s in 0..R.length,
          F (R.start j+s) := by

        rw [intervalIntegral.integral_of_le hlen,
          integral_Icc_eq_integral_Ioc]

      _ = ∫ t in R.start j..R.start j+R.length,
          F t := by

        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left
            (a := 0) (b := R.length) F (R.start j))

      _ = ∫ t in J j, F t := by

        rw [intervalIntegral.integral_of_le
          (by linarith only [hlen])]

        simp only [J,integral_Icc_eq_integral_Ioc]

  have hUnion :
      (⋃ j, J j) ⊆ Icc 0 L := by

    intro t ht

    obtain ⟨j,hj⟩ := mem_iUnion.mp ht

    exact hSub j hj

  have hSum :
      (∫ t in ⋃ j, J j, F t) =
        ∑ j, ∫ t in J j, F t := by

    rw [integral_iUnion_ae
      (fun _ => measurableSet_Icc.nullMeasurableSet)
      hDisjoint (hFi.mono_set hUnion),
      tsum_fintype]

  -- Exact finite inverse-square integral.
  have hDeriv (t : ℝ) (ht : t ∈ Icc 0 L) :
      HasDerivAt (fun t => V/D t) (F t) t := by

    have hD' : HasDerivAt D (-1/V) t := by

      have HH := (hasDerivAt_const t d).add
        (((hasDerivAt_const t L).sub
          (hasDerivAt_id' t)).div_const V)
      change HasDerivAt D (0 + (0 - 1) / V) t at HH
      simpa only [zero_sub,zero_add] using HH

    have H₁ :=
      (hasDerivAt_const t V).div
        hD' (hD t ht).ne'

    convert H₁ using 1 <;>
      dsimp [F] <;>
      field_simp [hV.ne',(hD t ht).ne'] <;> ring

  have hEval :
      (∫ t in Icc 0 L, F t) =
        V*(d⁻¹-(d+L/V)⁻¹) := by

    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL]

    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht =>
        hDeriv t (uIcc_of_le hL ▸ ht))
      (hFc.intervalIntegrable_of_Icc hL)]

    simp only [D,sub_self,zero_div,
      add_zero,sub_zero,div_eq_mul_inv]

    ring

  refine ⟨hOff,?_⟩

  calc
    _ ≤ ∑ j, ∫ t in J j, F t :=
      Finset.sum_le_sum (fun j _ => hCell j)

    _ = ∫ t in ⋃ j, J j, F t :=
      hSum.symm

    _ ≤ ∫ t in Icc 0 L, F t :=
      setIntegral_mono_set hFi
        (ae_of_all _ (fun t => by
          unfold F
          positivity))
        (ae_of_all _ (fun t ht => hUnion ht))

    _ = _ := hEval

def c64CentralLo (stop : D10ActualStoppedContour) : ℝ :=
  ((stop.E false).chart.Z
    (-(stop.Q.t₀ : ℂ))).im +
      4*d8AxisFixedWidth stop.Q

def c64CentralHi (stop : D10ActualStoppedContour) : ℝ :=
  ((stop.E true).chart.Z
    (-(stop.Q.t₀ : ℂ))).im -
      4*d8AxisFixedWidth stop.Q

/-- C64: the literal central family of the SAME stop.

    All geometric inputs are existing construction
    receipts. The saddle is the actual C18/D32 point.

    No clearance hypothesis for any other family. -/
theorem c64_native_central_test_budget
    (stop : D10ActualStoppedContour)
    {e lam V : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (χ : ℝ → ℝ)
    (right : Bool)

    -- D32, at the same actual stationary root.
    (hSaddle : S.b < (c18W S.a S.b z).im)

    -- Actual upper negative-axis anchor.
    (hUpper :
      ((stop.E true).chart.Z
        (-(stop.Q.t₀ : ℂ))).im ≤ S.b)

    -- Existing fixed-window height ordering.
    (hOrder :
      c64CentralLo stop ≤ c64CentralHi stop)

    -- Exact central parent carrier.
    (hCarrier :
      (stop.N right (.inr none)).closedSource =
        graphPoint
          (fun y => χ y+sideSign right*e^8) ''
          Icc (c64CentralLo stop)
            (c64CentralHi stop))

    -- Retained Part I native arclength receipt.
    (hBudget :
      CauchyPhysicalGraphHeightBudget
        (stop.R right (.inr none)).parentPoint
        (fun y => χ y+sideSign right*e^8)
        (stop.R right (.inr none)).parentLength
        (c64CentralLo stop)
        (c64CentralHi stop) V) :

    let R := stop.R right (.inr none)
    let w := c18W S.a S.b z
    let d := w.im-c64CentralHi stop

    let A (j : Fin R.cells.count) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,.inr none),j⟩

    0 < d ∧
    4*d8AxisFixedWidth stop.Q ≤ d ∧

    (∀ j, w ∉ (A j).closedSource) ∧

    (∑ j : Fin R.cells.count,
      ∫ s in (A j).support,
        ‖(A j).tangent s‖^2 /
          ‖(A j).point s-w‖^2)
      ≤ V*(d⁻¹-(d+R.parentLength/V)⁻¹) := by

  intro R w d A

  have hWidth :=
    (d8AxisFixedWidth_admissible stop.Q).1

  have hFloor :
      4*d8AxisFixedWidth stop.Q ≤ d := by

    dsimp [d,c64CentralHi,w]
    linarith only [hSaddle,hUpper]

  have hd : 0 < d :=
    (by positivity :
      0 < 4*d8AxisFixedWidth stop.Q).trans_le hFloor

  -- Recover nonnegative parent length from
  -- its actual nonempty physical carrier.
  have hL : 0 ≤ R.parentLength := by

    have H :
        graphPoint
          (fun y => χ y+sideSign right*e^8)
          (c64CentralLo stop) ∈
            (stop.N right (.inr none)).closedSource := by

      rw [hCarrier]

      exact ⟨c64CentralLo stop,
        ⟨le_rfl,hOrder⟩,rfl⟩

    rw [← R.parentCarrier] at H

    obtain ⟨t,ht,_⟩ := H

    exact ht.1.trans ht.2

  obtain ⟨hOff,hEnergy⟩ :=
    c64_height_family_energy R hBudget hL hd

  exact ⟨hd,hFloor,hOff,hEnergy⟩

end
end Nuttall.DeficitII
