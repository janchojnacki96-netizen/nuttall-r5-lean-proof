import Nuttall.DeficitICauchyActualRadialNativeCellProjections
import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitIISameStationaryShift
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensPhysicalOrientation

open scoped BigOperators ENNReal Interval

noncomputable section

set_option maxHeartbeats 1500000

/-- Exact native energy transport.

    The original offsets, supports and unit
    tangents are retained. Finite physical
    contacts become null parameter contacts.

    No equal-spacing assumption is needed. -/
private theorem c66_native_energy_eq_parent
    {P : CauchyAnalyticSource}
    (R : CauchyPhysicalNativeArcRefinement P)
    (w : ℂ)
    (hCont : ContinuousOn R.parentPoint
      (Icc 0 R.parentLength))
    (hInj : InjOn R.parentPoint
      (Icc 0 R.parentLength))
    (hI : IntegrableOn
      (fun s => 1/‖R.parentPoint s-w‖^2)
      (Icc 0 R.parentLength)) :

    (∑ i : Fin R.cells.count,
      ∫ s in (R.cells.source i).support,
        ‖(R.cells.source i).tangent s‖^2 /
          ‖(R.cells.source i).point s-w‖^2)
      =
    ∫ s in Icc 0 R.parentLength,
      1/‖R.parentPoint s-w‖^2 := by

  classical

  let f (s : ℝ) :=
    1/‖R.parentPoint s-w‖^2

  let J (i : Fin R.cells.count) :=
    Icc (R.start i) (R.start i+R.length)

  have hSub (i : Fin R.cells.count) :
      J i ⊆ Icc 0 R.parentLength := by

    intro s hs

    have H := (R.chart i).boundedParameterInterval

    exact ⟨H.1.trans hs.1,hs.2.trans H.2⟩

  -- Exact closed image of every native cell.
  have hImage (i : Fin R.cells.count) :
      (R.cells.source i).closedSource =
        R.parentPoint '' J i := by

    let C := R.chart i

    have hImg :
        (R.cells.source i).point ''
          (R.cells.source i).support =
        R.parentPoint '' J i := by

      ext v
      constructor

      · rintro ⟨s,hs,rfl⟩

        have hs' : s ∈ Icc 0 R.length :=
          C.support ▸ hs

        refine ⟨R.start i+s,?_,?_⟩

        · exact ⟨
            by linarith only [hs'.1],
            by linarith only [hs'.2]⟩

        · exact (C.point hs).symm

      · rintro ⟨t,ht,rfl⟩

        have hs :
            t-R.start i ∈
              (R.cells.source i).support := by

          rw [C.support]

          exact ⟨
            by linarith only [ht.1],
            by linarith only [ht.2]⟩

        refine ⟨t-R.start i,hs,?_⟩

        rw [C.point hs]
        congr 1 <;> ring

    unfold CauchyAnalyticSource.closedSource

    rw [hImg]

    exact
      (isCompact_Icc.image_of_continuousOn
        (hCont.mono (hSub i))).isClosed.closure_eq

  -- Exact coverage in the original parameter.
  have hCover :
      (⋃ i, J i) = Icc 0 R.parentLength := by

    ext s
    constructor

    · intro hs

      obtain ⟨i,hi⟩ := mem_iUnion.mp hs

      exact hSub i hi

    · intro hs

      have hp : R.parentPoint s ∈ P.closedSource := by

        rw [← R.parentCarrier]

        exact ⟨s,hs,rfl⟩

      rw [← R.cells.carrier] at hp

      obtain ⟨i,hi⟩ := mem_iUnion.mp hp

      rw [hImage i] at hi

      obtain ⟨t,ht,he⟩ := hi

      have ht' : t=s :=
        hInj (hSub i ht) hs he

      exact mem_iUnion_of_mem i (ht' ▸ ht)

  -- Finite contacts have zero Lebesgue measure.
  have hDisjoint :
      Pairwise
        (fun i j => AEDisjoint volume (J i) (J j)) := by

    intro i j hij

    change (volume : Measure ℝ) (J i ∩ J j) = 0

    have hFin : (J i ∩ J j).Finite := by

      apply Set.Finite.of_injOn
        (f := R.parentPoint)
        (t := (R.cells.source i).closedSource ∩
          (R.cells.source j).closedSource)

      · intro t ht

        refine ⟨?_,?_⟩

        · rw [hImage i]
          exact ⟨t,ht.1,rfl⟩

        · rw [hImage j]
          exact ⟨t,ht.2,rfl⟩

      · exact hInj.mono
          (fun t ht => hSub i ht.1)

      · exact R.cells.finiteContacts i j hij

    exact hFin.measure_zero volume

  -- Exact translation of one native integral.
  have hCell (i : Fin R.cells.count) :

      (∫ s in (R.cells.source i).support,
        ‖(R.cells.source i).tangent s‖^2 /
          ‖(R.cells.source i).point s-w‖^2)
        =
      ∫ t in J i, f t := by

    let C := R.chart i

    have hlen := C.shortData.length_nonneg

    calc
      _ = ∫ s in Icc 0 R.length,
          f (R.start i+s) := by

        rw [C.support]

        apply setIntegral_congr_fun measurableSet_Icc

        intro s hs

        have hs' :
            s ∈ (R.cells.source i).support :=
          C.support.symm ▸ hs

        have hu :
            ‖R.parentTangent (R.start i+s)‖ = 1 :=
          C.shortData.unit s hs

        simp only [f,C.point hs',
          C.tangent hs',hu,one_pow]

      _ = ∫ s in 0..R.length,
          f (R.start i+s) := by

        rw [intervalIntegral.integral_of_le hlen,
          integral_Icc_eq_integral_Ioc]

      _ = ∫ t in R.start i..R.start i+R.length,
          f t := by

        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left
            (a := 0) (b := R.length) f (R.start i))

      _ = ∫ t in J i, f t := by

        rw [intervalIntegral.integral_of_le
          (show R.start i ≤ R.start i+R.length
            by linarith only [hlen])]

        simp only [J,integral_Icc_eq_integral_Ioc]

  have hUnionI : IntegrableOn f (⋃ i, J i) := by

    rw [hCover]

    exact hI

  have hSum :
      (∫ t in ⋃ i, J i, f t) =
        ∑ i, ∫ t in J i, f t := by

    rw [integral_iUnion_ae
      (fun i =>
        (show MeasurableSet (J i) from
          measurableSet_Icc).nullMeasurableSet)
      hDisjoint hUnionI,tsum_fintype]

  calc
    _ = ∑ i, ∫ t in J i, f t :=
      Finset.sum_congr rfl
        (fun i _ => hCell i)

    _ = ∫ t in ⋃ i, J i, f t := hSum.symm

    _ = _ := by rw [hCover]

/-- C66: original upper parallel family.

    The C65 parent clearance and parent integral
    are consumed as exact receipts.

    D8 supplies strict physical height monotonicity,
    hence injectivity of the SAME arclength parent. -/
theorem c66_native_upper_parallel_energy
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
      (stop.F true) Fc₁ Fc₂ U.Z U.Z₁ 1)

    (he : 0 < e)
    (hB : 0 < B)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)

    (hRadius : (stop.E true).ρ = e^8)
    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    (hStop : 2*(stop.Q.C₁*e^8) ≤ E)
    (hStopS : E < stop.Q.S)

    (hLiteral :
      (stop.R right (.inl (true,true))
        ).StoppedRadialLiteral
          U (endpointLensUpper true right)
          true (stop.E true).ρ
          stop.Q.c₁ stop.Q.C₁ E) :

    let R := stop.R right (.inl (true,true))
    let w := c18W S.a S.b z
    let δ := (B^2/4)*e^2
    let V := d8LensTurnSpeedCap dlo

    let A (i : Fin R.cells.count) :=
      d10StoppedSource stop.E stop.N stop.R
        ⟨.inr (right,.inl (true,true)),i⟩

    -- Exact C65 outputs.
    (∀ s ∈ Icc 0 R.parentLength,
      δ+(stop.Q.my/V)*s ≤
        ‖R.parentPoint s-w‖) →

    (∫ s in Icc 0 R.parentLength,
      1/‖R.parentPoint s-w‖^2) ≤
        4*V/(stop.Q.my*B^2*e^2) →

    -- Exact native energy, then its bound.
    ((∑ i : Fin R.cells.count,
      ∫ s in (A i).support,
        ‖(A i).tangent s‖^2 /
          ‖(A i).point s-w‖^2)
      =
      ∫ s in Icc 0 R.parentLength,
        1/‖R.parentPoint s-w‖^2) ∧

    (∑ i : Fin R.cells.count,
      ∫ s in (A i).support,
        ‖(A i).tangent s‖^2 /
          ‖(A i).point s-w‖^2)
      ≤ 4*V/(stop.Q.my*B^2*e^2) := by

  intro R w δ V A hGap hParentBudget

  let ρ := e^8
  let j := endpointLensUpper true right
  let m := stop.Q.c₁*ρ
  let d := stop.Q.C₁*ρ

  let u := d8PhysicalLensTurnD
    U.Z₁ ρ stop.Q.c₁ stop.Q.C₁ j

  let P := cauchyCurveArclengthParam
    (fun t => U.Z
      (lensTransition ρ stop.Q.c₁ stop.Q.C₁ j t))
    u (2*d) (d/2) stop.Q.S

  let ν := cauchyCurveArclengthTangent
    u (2*d) (d/2) stop.Q.S

  let L := cauchyCurveArclength u (2*d) E

  let κ := d8LensSubdivisionCurvature
    dlo dhi stop.Q.K ρ stop.Q.C₁

  let r := cauchyCurveArclengthInv
    u (2*d) (d/2) stop.Q.S

  have hρ : 0 < ρ := by
    unfold ρ
    positivity

  have hC : 0 < stop.Q.C₁ := by
    linarith only [stop.Q.c₁_pos,hSmall]

  have hm : 0 < m :=
    mul_pos stop.Q.c₁_pos hρ

  have hm₂ : 2*m ≤ d := by
    dsimp [m,d]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hSmall hρ.le

  have hmLt : m < 2*d := by
    linarith only [hm,hm₂]

  have hLit : R.LiteralParent P ν κ L := by

    rw [hRadius] at hLiteral

    exact hLiteral

  have HR :=
    U.regular_lensParallel j
      hρ stop.Q.c₁_pos hC hSmall
      hdlo hdhi hStop hStopS

  have hArc := HR.arclengthParam

  have hr (s : ℝ) (hs : s ∈ Icc 0 L) :
      r s ∈ Icc (2*d) E :=
    HR.inverse_mem hs

  have hPoint (s : ℝ) (hs : s ∈ Icc 0 L) :
      P s = U.Z (lensHorizontal m j (r s)) := by

    change U.Z
      (lensTransition ρ stop.Q.c₁
        stop.Q.C₁ j (r s)) = _

    exact congrArg U.Z
      (lensTransition_right_value_D
        ρ stop.Q.c₁ stop.Q.C₁ (r s) j
        hρ stop.Q.c₁_pos hC hSmall
        (hr s hs).1).1

  -- D8: the upper inward parent has strictly
  -- decreasing original physical height.
  have hAnti :
      StrictAntiOn (fun s => (P s).im)
        (Icc 0 L) := by

    intro s hs t ht hst

    have hrt : r s < r t :=
      HR.inverse_strictMonoOn hs ht hst

    have H :=
      d8PhysicalParallelLens_signedHeight_increment
        C j hm.le hmLt hStopS.le
        (hr s hs) (hr t ht) hrt.le

    simp only [neg_one_mul] at H

    have hp := mul_pos stop.Q.my_pos
      (sub_pos.mpr hrt)

    change (P t).im < (P s).im
    rw [hPoint s hs,hPoint t ht]

    linarith only [H,hp]

  have hInj :
      InjOn R.parentPoint (Icc 0 R.parentLength) := by

    rw [hLit.point,hLit.parentLength]

    intro s hs t ht hEq

    exact hAnti.injOn hs ht
      (congrArg Complex.im hEq)

  have hCont :
      ContinuousOn R.parentPoint
        (Icc 0 R.parentLength) := by

    rw [hLit.point,hLit.parentLength]

    exact hArc.toFiniteArcData.continuousOn

  have hδ : 0 < δ := by
    unfold δ
    positivity

  have hV : 0 < V := by
    unfold V d8LensTurnSpeedCap
    positivity

  -- C65 excludes every denominator zero
  -- on this one actual parent.
  have hPos (s : ℝ)
      (hs : s ∈ Icc 0 R.parentLength) :
      0 < ‖R.parentPoint s-w‖ :=

    (add_pos_of_pos_of_nonneg hδ
      (mul_nonneg
        (div_nonneg stop.Q.my_pos.le hV.le)
        hs.1)).trans_le (hGap s hs)

  have hI :
      IntegrableOn
        (fun s => 1/‖R.parentPoint s-w‖^2)
        (Icc 0 R.parentLength) := by

    apply ContinuousOn.integrableOn_Icc

    apply continuousOn_const.div
      ((hCont.sub continuousOn_const).norm.pow 2)

    intro s hs

    exact pow_ne_zero 2 (hPos s hs).ne'

  have hExact :=
    c66_native_energy_eq_parent
      R w hCont hInj hI

  exact ⟨hExact,hExact.trans_le hParentBudget⟩

end
end Nuttall.DeficitII
