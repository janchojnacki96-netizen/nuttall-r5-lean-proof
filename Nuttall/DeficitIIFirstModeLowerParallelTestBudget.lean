import Nuttall.DeficitIIFirstModeLowerShortGeometry
import Nuttall.DeficitIIFirstModeUpperShortTestBudget
import Nuttall.DeficitICauchyActualStoppedLipRefinements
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

/-- Only the two actual lower parallel parents. -/
abbrev C72LowerParallelIndex
    (stop : D10ActualStoppedContour) :=
  Σ right : Bool,
    Fin (stop.R right (.inl (false,true))).cells.count

def c72LowerParallelNativeIndex
    (stop : D10ActualStoppedContour)
    (i : C72LowerParallelIndex stop) :
    D8StoppedArcIndex stop.E stop.N stop.R :=
  ⟨.inr (i.1,.inl (false,true)),i.2⟩

/-- Exact native lengths, constant physical clearance
    and normalized C56 test budget.

    The saddle remains the actual UPPER saddle.
    The original lower parallel stops are retained. -/
theorem c72_native_lower_parallel_test_budget
    (stop : D10ActualStoppedContour)
    {e lam dlo dhi : ℝ}
    (S : TempoA16Saddle e lam) (z : ℂ)
    (cut : Bool → ℝ)
    (circle : Bool → ℝ)
    {FL Fc₁ Fc₂ : ℂ → ℂ}

    (D : PhysicalEndpointInverseCertificate
      (stop.E false).chart.tip FL
      stop.Q.R stop.Q.S dlo dhi stop.Q.K)

    (C : Chart stop.Q (stop.E false).chart.tip
      (stop.F false) Fc₁ Fc₂ D.Z D.Z₁ (-1))

    (he : 0 < e)
    (hdlo : 0 < dlo)
    (hdhi : 0 < dhi)

    (hRadius : (stop.E false).ρ = e^8)
    (hTip : (stop.E false).chart.tip =
      cartPoint S.a (-S.b))

    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    -- Existing Part I construction guard.
    (hDepth : stop.Q.V*stop.Q.S ≤ S.b)

    (hCut : ∀ right,
      cut right ∈ Icc
        (2*(stop.Q.C₁*e^8)) stop.Q.upper)

    (hLiteral : ∀ right,
      (stop.R right (.inl (false,true))
        ).StoppedRadialLiteral
          D (endpointLensUpper false right)
          true (stop.E false).ρ
          stop.Q.c₁ stop.Q.C₁ (cut right))

    -- First two outputs of C71.
    (hRoom : (3/2:ℝ) ≤ S.b ∧
      S.b ≤ (c18W S.a S.b z).im) :

    let w := c18W S.a S.b z
    let d := stop.Q.C₁*e^8
    let V := d8LensTurnSpeedCap dlo

    let L := ∑ right : Bool,
      (stop.R right (.inl (false,true))).parentLength

    let A (i : C72LowerParallelIndex stop) :=
      d10StoppedSource stop.E stop.N stop.R
        (c72LowerParallelNativeIndex stop i)

    let σ (i : C72LowerParallelIndex stop) : ℂ :=
      (d10StoppedOrientation
        (E := stop.E) (N := stop.N) (R := stop.R)
        circle (fun _ => d8StoppedLipParent_direction)
        (c72LowerParallelNativeIndex stop i) : ℝ)

    ((∑ i, (volume : Measure ℝ).real
      (A i).support) = L) ∧

    L ≤ V*(cut false+cut true-4*d) ∧

    (∀ i v, v ∈ (A i).closedSource →
      S.b ≤ ‖v-w‖) ∧

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      ‖c56ContourTest A σ w hw‖^2 ≤
        L/(4*Real.pi^2*S.b^2) ∧

      ‖c56ContourTest A σ w hw‖^2 ≤
        2*V*stop.Q.upper/(9*Real.pi^2) := by

  classical
  intro w d V L A σ

  have hρ : 0 < e^8 := pow_pos he 8

  have hC : 0 < stop.Q.C₁ := by
    linarith only [stop.Q.c₁_pos,hSmall]

  have hd : 0 < d := mul_pos hC hρ

  have hV : 0 < V := by
    unfold V d8LensTurnSpeedCap
    positivity

  have hUpper : stop.Q.upper < stop.Q.S := by
    unfold Scales.upper
    linarith only [stop.Q.t₁_lt_S]

  have hS : 0 < stop.Q.S :=
    stop.Q.t₀_pos.trans
      (stop.Q.t₀_lt_t₁.trans stop.Q.t₁_lt_S)

  have hUpper₀ : 0 ≤ stop.Q.upper :=
    (show 0 ≤ 2*d by positivity).trans
      ((hCut false).1.trans (hCut false).2)

  have hLit (right : Bool) :
      (stop.R right (.inl (false,true))
        ).StoppedRadialLiteral
          D (endpointLensUpper false right)
          true (e^8) stop.Q.c₁ stop.Q.C₁
          (cut right) := by
    simpa only [hRadius] using hLiteral right

  -- Actual parallel arclength, not cell count.
  have hPar (right : Bool) :
      let R := stop.R right (.inl (false,true))
      (∑ _ : Fin R.cells.count, R.length)
        = R.parentLength ∧
      R.parentLength ≤ V*(cut right-2*d) := by

    intro R

    let j := endpointLensUpper false right
    let ψ := fun t => D.Z
      (lensTransition (e^8) stop.Q.c₁ stop.Q.C₁ j t)
    let u := d8PhysicalLensTurnD
      D.Z₁ (e^8) stop.Q.c₁ stop.Q.C₁ j
    let ℓ := cauchyCurveArclength u (2*d) (cut right)

    have HL : R.LiteralParent
        (cauchyCurveArclengthParam
          ψ u (2*d) (d/2) stop.Q.S)
        (cauchyCurveArclengthTangent
          u (2*d) (d/2) stop.Q.S)
        (d8LensSubdivisionCurvature
          dlo dhi stop.Q.K (e^8) stop.Q.C₁)
        ℓ :=
      hLit right

    have HR := D.regular_lensParallel j
      hρ stop.Q.c₁_pos hC hSmall hdlo hdhi
      (hCut right).1
      ((hCut right).2.trans_lt hUpper)

    rw [HL.parentLength]

    exact ⟨c59_literal_parent_length_sum R HL,
      HR.length_bounds.2⟩

  have hVol (right : Bool) :
      let R := stop.R right (.inl (false,true))
      (∑ k : Fin R.cells.count,
        (volume : Measure ℝ).real
          (A ⟨right,k⟩).support)
        = R.parentLength := by

    intro R

    calc
      _ = ∑ _ : Fin R.cells.count, R.length := by
        apply Finset.sum_congr rfl
        intro k _
        exact (c59_lip_support_receipt stop
          ⟨.inr (right,.inl (false,true)),k⟩
          ).2.2.1
      _ = _ := (hPar right).1

  have hSum :
      (∑ i, (volume : Measure ℝ).real
        (A i).support) = L := by

    rw [Fintype.sum_sigma]

    exact Finset.sum_congr rfl
      (fun right _ => hVol right)

  have hLength :
      L ≤ V*(cut false+cut true-4*d) := by

    calc
      L ≤ ∑ right : Bool, V*(cut right-2*d) :=
        Finset.sum_le_sum
          (fun right _ => (hPar right).2)
      _ = _ := by rw [Fintype.sum_bool]; ring

  have hLengthUniform :
      L ≤ 2*V*stop.Q.upper := by

    calc
      _ ≤ V*(cut false+cut true-4*d) := hLength
      _ ≤ V*(2*stop.Q.upper) :=
        mul_le_mul_of_nonneg_left
          (by linarith only [
            (hCut false).2,(hCut true).2,hd])
          hV.le
      _ = _ := by ring

  -- Identify each actual lower parallel cell
  -- in its own literal inverse-chart interval.
  have hGap (i : C72LowerParallelIndex stop)
      (v : ℂ) (hv : v ∈ (A i).closedSource) :
      S.b ≤ ‖v-w‖ := by

    rcases i with ⟨right,k⟩

    change v ∈
      ((stop.R right (.inl (false,true))
        ).cells.source k).closedSource at hv

    obtain ⟨t,ht,htv⟩ :=
      (hLit right).source_subset_ownLiteralInterval
        (q := stop.Q) k hρ hC hdlo hdhi
        hSmall (hCut right) hv

    let p := lensTransition (e^8)
      stop.Q.c₁ stop.Q.C₁
      (endpointLensUpper false right) t

    have ht' : t ∈ Icc (2*d) (cut right) := ht

    have ht₀ : 0 ≤ t :=
      (show 0 ≤ 2*d by positivity).trans ht'.1

    have hp : ‖p‖ = t :=
      lensPoint_norm _ _ _ ht₀

    have htS : t ≤ stop.Q.S :=
      ht'.2.trans ((hCut right).2.trans hUpper.le)

    have hDisk : p ∈ closedBall (0:ℂ) stop.Q.S := by
      rw [mem_closedBall,dist_zero_right,hp]
      exact htS

    have hpv : D.Z p = v := htv

    have H := C.distortion 0
      (mem_closedBall_self hS.le) p hDisk

    rw [C.zero,sub_zero,hpv,hp] at H

    have hReach :
        ‖v-(stop.E false).chart.tip‖ ≤ S.b :=
      H.trans
        ((mul_le_mul_of_nonneg_left
          htS stop.Q.V_pos.le).trans hDepth)

    -- Lower source height ≤ 0.
    have H₁ :=
      (Complex.im_le_norm
        (v-(stop.E false).chart.tip)).trans hReach

    rw [Complex.sub_im,hTip,cartPoint_im] at H₁

    have H₂ := Complex.im_le_norm (w-v)

    rw [Complex.sub_im,norm_sub_rev w v] at H₂

    have hTop : S.b ≤ w.im := hRoom.2

    linarith only [H₁,H₂,hTop]

  have hFinite (i : C72LowerParallelIndex stop) :
      volume (A i).support ≠ ∞ := by
    rcases i with ⟨right,k⟩
    exact (c59_lip_support_receipt stop
      ⟨.inr (right,.inl (false,true)),k⟩).2.1

  have hUnit (i : C72LowerParallelIndex stop)
      (s : ℝ) (hs : s ∈ (A i).support) :
      ‖(A i).tangent s‖ = 1 := by

    rcases i with ⟨right,k⟩

    let R := stop.R right (.inl (false,true))

    change s ∈ (R.cells.source k).support at hs
    change ‖(R.cells.source k).tangent s‖ = 1

    rw [(R.chart k).tangent hs]

    exact (R.chart k).shortData.unit s
      ((R.chart k).support ▸ hs)

  -- Literal lower radial orientation: +1.
  have hσ (i : C72LowerParallelIndex stop) :
      ‖σ i‖ = 1 := by

    rcases i with ⟨right,k⟩

    have H : σ ⟨right,k⟩ = ((1:ℝ):ℂ) := rfl
    rw [H,Complex.norm_real,Real.norm_eq_abs]
    norm_num

  -- Verified C70, with the actual total length.
  obtain ⟨hw,hNorm⟩ :=
    c70_test_budget_of_length
      A σ w S.b_pos hσ hFinite hUnit hGap hSum.le

  have hActual :
      ‖c56ContourTest A σ w hw‖^2 ≤
        L/(4*Real.pi^2*S.b^2) := by

    refine hNorm.trans_eq ?_

    field_simp [Real.pi_ne_zero,S.b_pos.ne']
      <;> ring

  have hDen :
      9*Real.pi^2 ≤ 4*Real.pi^2*S.b^2 := by

    calc
      _ = (4*Real.pi^2)*(3/2:ℝ)^2 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (by norm_num : 0 ≤ (3/2:ℝ))
            hRoom.1 2)
          (by positivity)

  refine ⟨hSum,hLength,hGap,hw,hActual,?_⟩

  calc
    _ ≤ L/(4*Real.pi^2*S.b^2) := hActual
    _ ≤ (2*V*stop.Q.upper)/
          (4*Real.pi^2*S.b^2) :=
      div_le_div_of_nonneg_right
        hLengthUniform (by positivity)
    _ ≤ _ :=
      div_le_div_of_nonneg_left
        (by positivity)
        (by positivity)
        hDen

end
end Nuttall.DeficitII
