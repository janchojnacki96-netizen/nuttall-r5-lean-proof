import Nuttall.DeficitICauchyActualUpperHeightJets
import Nuttall.DeficitICauchyPhysicalHeightPairFromJets

/-! The actual upper window in original physical height. Both
physical lip edges have increasing height; the source coefficient
is +1 on each edge. The two choices of horizontal target side
are independent of this orientation. -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ENNReal
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Both physical upper cross-bank operators, with exact original
height support, actual speed densities, and upward source sign. The
cap is identical to the same-chart inward reference cap. -/
theorem d8ActualUpper_arclengthCrossPair
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let χr := fun u => χ (-u)
    let xP := fun u => d8ActualOldHorizontalBank q Z true true ρ (-u)
    let xM := fun u => d8ActualOldHorizontalBank q Z true false ρ (-u)
    let Pr := joinedPhysical l r a w ρ true χr xP
    let Mr := joinedPhysical l r a w ρ false χr xM
    let P := fun y => Pr (-y)
    let M := fun y => Mr (-y)
    let μ := (volume : Measure ℝ).restrict (Icc (-r) (-l))
    let νP := cauchyHeightGraphArclengthMeasure μ (fun t => deriv P (d8HeightClamp (-r) (-l) t))
    let νM := cauchyHeightGraphArclengthMeasure μ (fun t => deriv M (d8HeightClamp (-r) (-l) t))
    let c₀ := (2*α)/(1+BP^2)
    let AP := (2*β)*(2+(2*(BP*(2*β))^2+1)/(c₀^2))
    let cap := Real.sqrt (BP+1) *
      (AP*‖(1 : ℂ)‖+‖cauchyArcCauchyScale 1‖*(KP+(BP+1)*KP/2)*(r-l))
    ∃ TMP : Lp ℂ 2 νM →L[ℂ] Lp ℂ 2 νP,
      ∃ TPM : Lp ℂ 2 νP →L[ℂ] Lp ℂ 2 νM,
        ‖TMP‖ ≤ cap ∧ ‖TPM‖ ≤ cap ∧
        (∀ f : Lp ℂ 2 νM, (TMP f : ℝ → ℂ) =ᵐ[νP]
          fun s => ∫ t, cauchyPhysicalHeightUnitKernel M P 1 s t*f t ∂νM) ∧
        (∀ f : Lp ℂ 2 νP, (TPM f : ℝ → ℂ) =ᵐ[νM]
          fun s => ∫ t, cauchyPhysicalHeightUnitKernel P M 1 s t*f t ∂νP) := by
  intro Zr w y₀ l a r α β B K BP KP χr xP xM Pr Mr P M μ νP νM c₀ AP cap
  have H := d8ActualUpperReference_tamePair_of_chart D hχ hρ hR
  have hlr : l ≤ r := by
    have h₁ : 0 < w := H.1
    have h₂ : l < a := H.2.1
    have h₃ : a+w < r := H.2.2.1
    linarith only [h₁,h₂,h₃]
  have hPhys : -r ≤ -l := neg_le_neg hlr
  have hLmem : l ∈ Icc l r := ⟨le_rfl,hlr⟩
  have hLcap := H.2.2.2.2 l hLmem
  have hBP : 0 ≤ BP := (abs_nonneg (deriv Pr l)).trans hLcap.2.2.1
  have hKP : 0 ≤ KP := (abs_nonneg (deriv (deriv Pr) l)).trans hLcap.2.2.2.2.1
  have hc : 0 < 2*α := mul_pos (by norm_num) H.2.2.2.1
  have hC : 0 ≤ 2*β := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))
  have hP := d8ReflectHeight_hasDerivAt_pair_on (G := Pr)
    (d8ActualUpperReference_windowHasDerivAt D hχ hρ true)
  have hM := d8ReflectHeight_hasDerivAt_pair_on (G := Mr)
    (d8ActualUpperReference_windowHasDerivAt D hχ hρ false)
  have hIn (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : -y ∈ Icc l r :=
    ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have hG (y : ℝ) (hy : y ∈ Icc (-r) (-l)) :
      (2*α)*ρ ≤ P y-M y ∧ P y-M y ≤ (2*β)*ρ :=
    ⟨(H.2.2.2.2 (-y) (hIn y hy)).1,(H.2.2.2.2 (-y) (hIn y hy)).2.1⟩
  have hSlopeP (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : |deriv P y| ≤ BP := by
    rw [(hP y hy).2.2.1]
    exact (H.2.2.2.2 (-y) (hIn y hy)).2.2.1
  have hSlopeM (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : |deriv M y| ≤ BP := by
    rw [(hM y hy).2.2.1]
    exact (H.2.2.2.2 (-y) (hIn y hy)).2.2.2.1
  have hKp (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : |deriv (deriv P) y| ≤ KP := by
    rw [(hP y hy).2.2.2]
    exact (H.2.2.2.2 (-y) (hIn y hy)).2.2.2.2.1
  have hKm (y : ℝ) (hy : y ∈ Icc (-r) (-l)) : |deriv (deriv M) y| ≤ KP := by
    rw [(hM y hy).2.2.2]
    exact (H.2.2.2.2 (-y) (hIn y hy)).2.2.2.2.2
  obtain ⟨TMP,hMP,hMPRow⟩ := cauchyPhysicalHeightPair_of_jets
    (g := M) (k := P) (ε := 1) hPhys hρ.1 hc hC hBP hKP (Or.inl rfl) 1
    (fun s hs => (hM s hs).1) (fun s hs => (hM s hs).2.1) (fun s hs => (hP s hs).1)
    (fun s hs => ⟨hSlopeM s hs,hSlopeP s hs⟩) hKm
    (fun s hs => by simpa only [one_mul] using hG s hs)
  obtain ⟨TPM,hPM,hPMRow⟩ := cauchyPhysicalHeightPair_of_jets
    (g := P) (k := M) (ε := -1) hPhys hρ.1 hc hC hBP hKP (Or.inr rfl) 1
    (fun s hs => (hP s hs).1) (fun s hs => (hP s hs).2.1) (fun s hs => (hM s hs).1)
    (fun s hs => ⟨hSlopeP s hs,hSlopeM s hs⟩) hKp
    (fun s hs => by simpa only [neg_one_mul,neg_sub] using hG s hs)
  have hLength : (-l)-(-r) = r-l := by ring
  exact ⟨TMP,TPM,by simpa only [hLength] using hMP,by simpa only [hLength] using hPM,hMPRow,hPMRow⟩

end Nuttall.DeficitI
