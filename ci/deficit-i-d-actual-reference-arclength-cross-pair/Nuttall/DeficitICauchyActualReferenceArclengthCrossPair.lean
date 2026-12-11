import Nuttall.DeficitICauchyPhysicalHeightPairFromJets
import Nuttall.DeficitICauchyActualReferenceJoinedDerivatives

/-! Both cross-bank physical operators on one actual fixed reference
window. The chart selects the two joined graphs and the separation
and slope/curvature caps before either operator is formed. -/

noncomputable section

open Complex MeasureTheory Set Filter
open scoped ENNReal
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- A rho-uniform cap for both row orders on the literal physical
lower reference window. Source orientation factors stay attached
to their own source graph; the target side changes independently. -/
theorem d8ActualReference_arclengthCrossPair
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R)
    (σP σM : ℂ) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let B := q.U/q.m
    let K := q.K*(1+B^2)/q.m
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let xP := d8ActualOldHorizontalBank q Z false true ρ
    let xM := d8ActualOldHorizontalBank q Z false false ρ
    let P := joinedPhysical l r a w ρ true χ xP
    let M := joinedPhysical l r a w ρ false χ xM
    let μ := (volume : Measure ℝ).restrict (Icc l r)
    let νP := cauchyHeightGraphArclengthMeasure μ (fun t => deriv P (d8HeightClamp l r t))
    let νM := cauchyHeightGraphArclengthMeasure μ (fun t => deriv M (d8HeightClamp l r t))
    let c₀ := (2*α)/(1+BP^2)
    let AP := (2*β)*(2+(2*(BP*(2*β))^2+1)/(c₀^2))
    let cap (σ : ℂ) := Real.sqrt (BP+1) *
      (AP*‖σ‖+‖cauchyArcCauchyScale σ‖*(KP+(BP+1)*KP/2)*(r-l))
    ∃ TMP : Lp ℂ 2 νM →L[ℂ] Lp ℂ 2 νP,
      ∃ TPM : Lp ℂ 2 νP →L[ℂ] Lp ℂ 2 νM,
        ‖TMP‖ ≤ cap σM ∧ ‖TPM‖ ≤ cap σP ∧
        (∀ f : Lp ℂ 2 νM, (TMP f : ℝ → ℂ) =ᵐ[νP]
          fun s => ∫ t, cauchyPhysicalHeightUnitKernel M P σM s t*f t ∂νM) ∧
        (∀ f : Lp ℂ 2 νP, (TPM f : ℝ → ℂ) =ᵐ[νM]
          fun s => ∫ t, cauchyPhysicalHeightUnitKernel P M σP s t*f t ∂νP) := by
  intro w y₀ l a r α β B K BP KP xP xM P M μ νP νM c₀ AP cap
  have H := d8ActualJoinedReference_tamePair_of_chart D hχ hρ hR
  have hL : l ≤ r := by
    have h1 : 0 < w := H.1
    have h2 : l < a := H.2.1
    have h3 : a+w < r := H.2.2.1
    linarith only [h1,h2,h3]
  have hLmem : l ∈ Icc l r := ⟨le_rfl,hL⟩
  have hLcap := H.2.2.2.2 l hLmem
  have hBP : 0 ≤ BP := (abs_nonneg (deriv P l)).trans hLcap.2.2.1
  have hKP : 0 ≤ KP := (abs_nonneg (deriv (deriv P) l)).trans hLcap.2.2.2.2.1
  have hc : 0 < 2*α := mul_pos (by norm_num) H.2.2.2.1
  have hC : 0 ≤ 2*β := mul_nonneg (by norm_num) (zero_le_one.trans (le_max_right _ _))
  have hP := d8ActualReference_windowHasDerivAt D hχ hρ true
  have hM := d8ActualReference_windowHasDerivAt D hχ hρ false
  have hGapP : ∀ s ∈ Icc l r, (2*α)*ρ ≤ (1 : ℝ)*(P s-M s) ∧
      (1 : ℝ)*(P s-M s) ≤ (2*β)*ρ := by
    intro s hs
    simp only [one_mul]
    exact ⟨(H.2.2.2.2 s hs).1,(H.2.2.2.2 s hs).2.1⟩
  have hGapM : ∀ s ∈ Icc l r, (2*α)*ρ ≤ (-1 : ℝ)*(M s-P s) ∧
      (-1 : ℝ)*(M s-P s) ≤ (2*β)*ρ := by
    intro s hs
    simp only [neg_one_mul,neg_sub]
    exact ⟨(H.2.2.2.2 s hs).1,(H.2.2.2.2 s hs).2.1⟩
  obtain ⟨TMP,hMP,hMPRow⟩ := cauchyPhysicalHeightPair_of_jets
    (g := M) (k := P) (ε := 1) hL hρ.1 hc hC hBP hKP (Or.inl rfl) σM
    (fun s hs => (hM s hs).1) (fun s hs => (hM s hs).2) (fun s hs => (hP s hs).1)
    (fun s hs => ⟨(H.2.2.2.2 s hs).2.2.2.1,(H.2.2.2.2 s hs).2.2.1⟩)
    (fun s hs => (H.2.2.2.2 s hs).2.2.2.2.2)
    hGapP
  obtain ⟨TPM,hPM,hPMRow⟩ := cauchyPhysicalHeightPair_of_jets
    (g := P) (k := M) (ε := -1) hL hρ.1 hc hC hBP hKP (Or.inr rfl) σP
    (fun s hs => (hP s hs).1) (fun s hs => (hP s hs).2) (fun s hs => (hM s hs).1)
    (fun s hs => ⟨(H.2.2.2.2 s hs).2.2.1,(H.2.2.2.2 s hs).2.2.2.1⟩)
    (fun s hs => (H.2.2.2.2 s hs).2.2.2.2.1)
    hGapM
  exact ⟨TMP,TPM,hMP,hPM,hMPRow,hPMRow⟩

end Nuttall.DeficitI
