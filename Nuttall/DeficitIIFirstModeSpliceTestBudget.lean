import Nuttall.DeficitIIFirstModeCentralTestBudget
import Nuttall.DeficitIIFirstModeUpperShortTestBudget
import Nuttall.DeficitICauchyActualMiddleSameParentNativeBlocks
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap

open scoped BigOperators ENNReal

noncomputable section

set_option maxHeartbeats 1000000

/-- Literal physical height endpoints of
    the two fixed-window splices. -/
def c73SpliceLo
    (stop : D10ActualStoppedContour)
    (tip : Bool) : ℝ :=
  if tip then c64CentralHi stop
  else
    ((stop.E false).chart.Z
      (-(stop.Q.t₀ : ℂ))).im +
        d8AxisFixedWidth stop.Q

def c73SpliceHi
    (stop : D10ActualStoppedContour)
    (tip : Bool) : ℝ :=
  if tip then
    ((stop.E true).chart.Z
      (-(stop.Q.t₀ : ℂ))).im -
        d8AxisFixedWidth stop.Q
  else c64CentralLo stop

/-- The actual native parameter intervals
    have disjoint interiors. Their total
    measure cannot exceed the parent length. -/
private theorem c73_native_length_le_parent
    {P : CauchyAnalyticSource}
    (R : CauchyPhysicalNativeArcRefinement P)
    {g : ℝ → ℝ} {a b V : ℝ}
    (H : CauchyPhysicalGraphHeightBudget
      R.parentPoint g R.parentLength a b V)
    (hL : 0 ≤ R.parentLength) :

    (∑ _ : Fin R.cells.count, R.length)
      ≤ R.parentLength := by

  classical

  let J (i : Fin R.cells.count) :=
    Ioc (R.start i) (R.start i+R.length)

  have hInj :
      InjOn R.parentPoint
        (Icc 0 R.parentLength) := by

    intro s hs t ht he

    rcases le_total s t with h|h

    · have H' := H.between s hs t ht h
      rw [he,sub_self,mul_zero] at H'
      linarith only [H',h]

    · have H' := H.between t ht s hs h
      rw [he,sub_self,mul_zero] at H'
      linarith only [H',h]

  have hDis :
      Pairwise
        (fun i j => Disjoint (J i) (J j)) := by

    intro i j hij

    apply Set.disjoint_left.2

    intro x hxi hxj

    rcases R.ordered_of_finiteCellContacts
        hInj hij with H'|H'

    · exact
        (not_lt_of_ge (hxi.2.trans H')) hxj.1

    · exact
        (not_lt_of_ge (hxj.2.trans H')) hxi.1

  have hSub :
      (⋃ i, J i) ⊆ Icc 0 R.parentLength := by

    intro s hs

    obtain ⟨i,hi⟩ := mem_iUnion.mp hs

    have H' := (R.chart i).boundedParameterInterval

    exact ⟨H'.1.trans hi.1.le,hi.2.trans H'.2⟩

  have hVol (i : Fin R.cells.count) :
      (volume : Measure ℝ).real (J i) =
        R.length := by

    unfold J

    rw [Real.volume_real_Ioc_of_le
      (le_add_of_nonneg_right
        (R.chart i).shortData.length_nonneg)]

    ring

  have hSum :
      (volume : Measure ℝ).real (⋃ i, J i) =
        ∑ i, (volume : Measure ℝ).real (J i) :=

    measureReal_iUnion_fintype hDis
      (fun _ => measurableSet_Ioc)
      (fun i => by
        unfold J
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)

  calc
    _ = ∑ i, (volume : Measure ℝ).real (J i) := by
      simp only [hVol]

    _ = (volume : Measure ℝ).real (⋃ i, J i) :=
      hSum.symm

    _ ≤ (volume : Measure ℝ).real
          (Icc 0 R.parentLength) :=
      measureReal_mono hSub (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top)

    _ = _ := by
      rw [Real.volume_real_Icc_of_le hL,sub_zero]

/-- Exactly four actual splice parents:
    two banks, two endpoint labels. -/
abbrev C73SpliceIndex
    (stop : D10ActualStoppedContour) :=
  Σ p : Bool × Bool,
    Fin (stop.R p.1 (.inr (some p.2))).cells.count

def c73SpliceNativeIndex
    (stop : D10ActualStoppedContour)
    (i : C73SpliceIndex stop) :
    D8StoppedArcIndex stop.E stop.N stop.R :=
  ⟨.inr (i.1.1,.inr (some i.1.2)),i.2⟩

/-- C73: all four original fixed-window splices.

    The graph and height budget belong to the
    SAME retained native parent of stop.

    No new chart, graph, saddle, or refinement. -/
theorem c73_native_splice_test_budget
    (stop : D10ActualStoppedContour)
    {e lam V : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (circle : Bool → ℝ)
    (g : Bool → Bool → ℝ → ℝ)

    -- C65/C71: the actual upper saddle.
    (hSaddle : S.b ≤ (c18W S.a S.b z).im)

    -- Original upper negative-axis anchor.
    (hUpper :
      ((stop.E true).chart.Z
        (-(stop.Q.t₀ : ℂ))).im ≤ S.b)

    -- Existing Part I strict middle ordering.
    (hOrder :
      c64CentralLo stop < c64CentralHi stop)

    -- Literal retained splice carriers.
    (hCarrier : ∀ right tip,
      (stop.N right (.inr (some tip))).closedSource =
        graphPoint (g right tip) ''
          Icc (c73SpliceLo stop tip)
            (c73SpliceHi stop tip))

    -- Same-native height receipts from Part I.
    (hBudget : ∀ right tip,
      CauchyPhysicalGraphHeightBudget
        (stop.R right (.inr (some tip))).parentPoint
        (g right tip)
        (stop.R right (.inr (some tip))).parentLength
        (c73SpliceLo stop tip)
        (c73SpliceHi stop tip) V) :

    let w := c18W S.a S.b z
    let ω := d8AxisFixedWidth stop.Q

    let L := ∑ p : Bool × Bool,
      (stop.R p.1 (.inr (some p.2))).parentLength

    let A (i : C73SpliceIndex stop) :=
      d10StoppedSource stop.E stop.N stop.R
        (c73SpliceNativeIndex stop i)

    let σ (i : C73SpliceIndex stop) : ℂ :=
      (d10StoppedOrientation
        (E := stop.E)
        (N := stop.N)
        (R := stop.R)
        circle (fun _ => d8StoppedLipParent_direction)
        (c73SpliceNativeIndex stop i) : ℝ)

    (∑ i, (volume : Measure ℝ).real
      (A i).support) ≤ L ∧

    L ≤ 12*V*ω ∧

    (∀ i v, v ∈ (A i).closedSource →
      ω ≤ ‖v-w‖) ∧

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      ‖c56ContourTest A σ w hw‖^2 ≤
        L/(4*Real.pi^2*ω^2) ∧

      ‖c56ContourTest A σ w hw‖^2 ≤
        3*V/(Real.pi^2*ω) := by

  classical

  intro w ω L A σ

  have hω : 0 < ω :=
    (d8AxisFixedWidth_admissible stop.Q).1

  have hV : 0 < V :=
    (hBudget false false).speed_pos

  have hWidth (tip : Bool) :
      c73SpliceHi stop tip -
        c73SpliceLo stop tip = 3*ω := by

    cases tip <;>
      simp [c73SpliceHi,c73SpliceLo,
        c64CentralHi,c64CentralLo,ω] <;> ring

  have hOrd (tip : Bool) :
      c73SpliceLo stop tip ≤
        c73SpliceHi stop tip := by

    have H := hWidth tip

    linarith only [H,hω]

  -- Nonnegative actual parent arclength,
  -- recovered from its nonempty carrier.
  have hLen₀ (right tip : Bool) :
      0 ≤
        (stop.R right
          (.inr (some tip))).parentLength := by

    let R := stop.R right (.inr (some tip))

    have H :
        graphPoint (g right tip)
          (c73SpliceLo stop tip) ∈
            (stop.N right
              (.inr (some tip))).closedSource := by

      rw [hCarrier right tip]

      exact ⟨c73SpliceLo stop tip,
        ⟨le_rfl,hOrd tip⟩,rfl⟩

    rw [← R.parentCarrier] at H

    obtain ⟨s,hs,_⟩ := H

    exact hs.1.trans hs.2

  have hParLen (right tip : Bool) :
      (stop.R right
        (.inr (some tip))).parentLength
        ≤ V*(3*ω) := by

    let R := stop.R right (.inr (some tip))

    let H := hBudget right tip

    have hs : R.parentLength ∈
        Icc 0 R.parentLength :=
      ⟨hLen₀ right tip,le_rfl⟩

    calc
      _ ≤ V*((R.parentPoint R.parentLength).im -
          c73SpliceLo stop tip) :=
        H.fromLeft _ hs

      _ ≤ V*(c73SpliceHi stop tip -
          c73SpliceLo stop tip) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_right (H.band _ hs).2 _)
          hV.le

      _ = _ := by rw [hWidth tip]

  have hLength :
      L ≤ 12*V*ω := by

    calc
      L ≤ ∑ _ : Bool × Bool, V*(3*ω) :=
        Finset.sum_le_sum
          (fun p _ => hParLen p.1 p.2)

      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        ring

  -- Native measure bounded by actual
  -- macroscopic parent lengths.
  have hCellVol (p : Bool × Bool) :
      let R := stop.R p.1 (.inr (some p.2))
      (∑ k : Fin R.cells.count,
        (volume : Measure ℝ).real
          (A ⟨p,k⟩).support)
        ≤ R.parentLength := by

    intro R

    calc
      _ = ∑ _ : Fin R.cells.count, R.length := by

        apply Finset.sum_congr rfl

        intro k _

        exact
          (c59_lip_support_receipt stop
            ⟨.inr (p.1,.inr (some p.2)),k⟩
            ).2.2.1

      _ ≤ _ :=
        c73_native_length_le_parent
          R (hBudget p.1 p.2)
          (hLen₀ p.1 p.2)

  have hSum :
      (∑ i, (volume : Measure ℝ).real
        (A i).support) ≤ L := by

    rw [Fintype.sum_sigma]

    exact Finset.sum_le_sum
      (fun p _ => hCellVol p)

  -- Upper splice stops one fixed width
  -- below the upper physical axis anchor.
  -- Lower splice ends below the central seam.
  have hHi (tip : Bool) :
      c73SpliceHi stop tip ≤ S.b-ω := by

    cases tip

    · change c64CentralLo stop ≤ S.b-ω

      have H :
          c64CentralHi stop ≤ S.b-ω := by

        unfold c64CentralHi

        linarith only [hUpper,hω]

      exact hOrder.le.trans H

    · unfold c73SpliceHi

      simp only [if_true]

      linarith only [hUpper]

  -- The closed native source belongs
  -- to the literal parent carrier.
  have hGap (i : C73SpliceIndex stop)
      (v : ℂ) (hv : v ∈ (A i).closedSource) :
      ω ≤ ‖v-w‖ := by

    rcases i with ⟨⟨right,tip⟩,k⟩

    let R := stop.R right (.inr (some tip))

    change v ∈ (R.cells.source k).closedSource at hv

    have hp := R.cells.source_subset_parent k hv

    rw [← R.parentCarrier] at hp

    obtain ⟨s,hs,rfl⟩ := hp

    have hHeight :=
      ((hBudget right tip).band s hs).2.trans
        (hHi tip)

    have H := Complex.im_le_norm (w-R.parentPoint s)

    rw [Complex.sub_im,
      norm_sub_rev w (R.parentPoint s)] at H

    have hTop : S.b ≤ w.im := hSaddle

    linarith only [H,hHeight,hTop]

  have hFinite (i : C73SpliceIndex stop) :
      volume (A i).support ≠ ∞ := by

    rcases i with ⟨⟨right,tip⟩,k⟩

    exact (c59_lip_support_receipt stop
      ⟨.inr (right,.inr (some tip)),k⟩).2.1

  have hUnit (i : C73SpliceIndex stop)
      (s : ℝ) (hs : s ∈ (A i).support) :
      ‖(A i).tangent s‖ = 1 := by

    rcases i with ⟨⟨right,tip⟩,k⟩

    let R := stop.R right (.inr (some tip))

    change s ∈ (R.cells.source k).support at hs
    change ‖(R.cells.source k).tangent s‖ = 1

    rw [(R.chart k).tangent hs]

    exact (R.chart k).shortData.unit s
      ((R.chart k).support ▸ hs)

  -- All four splice labels have the
  -- original increasing-height orientation.
  have hσ (i : C73SpliceIndex stop) :
      ‖σ i‖ = 1 := by

    rcases i with ⟨⟨right,tip⟩,k⟩

    have H :
        σ ⟨⟨right,tip⟩,k⟩ =
          ((1:ℝ):ℂ) := rfl

    rw [H,Complex.norm_real,Real.norm_eq_abs]

    norm_num

  -- Verified C70, using actual lengths.
  obtain ⟨hw,hNorm⟩ :=
    c70_test_budget_of_length
      A σ w hω hσ hFinite hUnit hGap hSum

  have hActual :
      ‖c56ContourTest A σ w hw‖^2 ≤
        L/(4*Real.pi^2*ω^2) := by

    refine hNorm.trans_eq ?_

    field_simp [Real.pi_ne_zero,hω.ne']
      <;> ring

  refine ⟨hSum,hLength,hGap,hw,hActual,?_⟩

  calc
    _ ≤ L/(4*Real.pi^2*ω^2) := hActual

    _ ≤ (12*V*ω)/(4*Real.pi^2*ω^2) :=
      div_le_div_of_nonneg_right
        hLength (by positivity)

    _ = _ := by
      field_simp [Real.pi_ne_zero,hω.ne']
        <;> ring

end
end Nuttall.DeficitII
