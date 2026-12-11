import Nuttall.DeficitICauchyPhysicalNativeRefinement
import Mathlib.Data.Fintype.BigOperators

/-! Counting the dependent native cells of the actual two-frame,
two-bank stopped contour. Each original frame contributes 27, while
each bank contributes its actual lengths/counts; no dummy equal-size
bank type is added. The bound retains an explicit fixed-turn cap and
one-over-radius bounds for the three scaled parent types. -/

noncomputable section

open scoped BigOperators

namespace Nuttall.DeficitI

theorem d8StoppedContour_nativeCellCount
    {P : D8StoppedContourIndex ((Bool × Bool) ⊕ Option Bool) → CauchyAnalyticSource}
    (R : ∀ p, CauchyPhysicalNativeCells (P p))
    (hFrame : ∀ (tip : Bool) (k : CauchyLensEndpointPiece), (R (.inl (tip,k))).count = 1) :
    Fintype.card (CauchyPhysicalNativeCells.Index R) =
      54 + ∑ bank : Bool, ∑ k : (Bool × Bool) ⊕ Option Bool, (R (.inr (bank,k))).count := by
  classical
  have h27 : Fintype.card CauchyLensEndpointPiece = 27 := by
    change Fintype.card (Fin 24 ⊕ Option Bool) = 27
    simp [Fintype.card_sum,Fintype.card_bool]
  change Fintype.card (Sigma fun p => Fin (R p).count) = _
  simp only [Fintype.card_sigma,Fintype.card_fin,D8StoppedContourIndex,Fintype.sum_sum_type,
    Fintype.sum_prod_type,hFrame]
  have hSum : (∑ _tip : Bool, ∑ _k : CauchyLensEndpointPiece, (1 : ℕ)) = 54 := by
    simp [Finset.sum_const,h27,Fintype.card_bool]
  have hSum' : (∑ _tip : Bool, ((∑ _k : Fin 24, (1 : ℕ)) + ∑ _k : Option Bool, (1 : ℕ))) = 54 := by
    simpa only [Fintype.sum_sum_type] using hSum
  rw [hSum']

theorem d8StoppedContour_nativeCellCount_scaled
    {P : D8StoppedContourIndex ((Bool × Bool) ⊕ Option Bool) → CauchyAnalyticSource}
    (R : ∀ p, CauchyPhysicalNativeCells (P p))
    (hFrame : ∀ (tip : Bool) (k : CauchyLensEndpointPiece), (R (.inl (tip,k))).count = 1)
    {ρ R₀ T Q S J : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R₀) (hT : 0 ≤ T)
    (hRad : ∀ bank tip : Bool,
      ((R (.inr (bank,.inl (tip,false)))).count : ℝ) ≤ T ∧
      ((R (.inr (bank,.inl (tip,true)))).count : ℝ) ≤ Q/ρ)
    (hSplice : ∀ bank tip : Bool, ((R (.inr (bank,.inr (some tip)))).count : ℝ) ≤ S/ρ)
    (hCenter : ∀ bank : Bool, ((R (.inr (bank,.inr none))).count : ℝ) ≤ J/ρ) :
    (Fintype.card (CauchyPhysicalNativeCells.Index R) : ℝ) ≤
      ((54+4*T)*R₀+4*Q+4*S+2*J)/ρ := by
  classical
  have hBank (bank : Bool) :
      (∑ k : (Bool × Bool) ⊕ Option Bool, ((R (.inr (bank,k))).count : ℝ)) ≤
        2*T+2*(Q/ρ)+2*(S/ρ)+J/ρ := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_option]
    linarith only [(hRad bank true).1,(hRad bank true).2,(hRad bank false).1,(hRad bank false).2,
      hSplice bank true,hSplice bank false,hCenter bank]
  have hSum :
      (∑ bank : Bool, ∑ k : (Bool × Bool) ⊕ Option Bool, ((R (.inr (bank,k))).count : ℝ)) ≤
        2*(2*T+2*(Q/ρ)+2*(S/ρ)+J/ρ) := by
    rw [Fintype.sum_bool]
    linarith only [hBank true,hBank false]
  have hRatio : 1 ≤ R₀/ρ := (le_div_iff₀ hρ).2 (by simpa only [one_mul] using hR)
  have hFront : (54+4*T) ≤ (54+4*T)*(R₀/ρ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (by positivity : 0 ≤ 54+4*T)
  calc
    _ = 54+∑ bank : Bool, ∑ k : (Bool × Bool) ⊕ Option Bool, ((R (.inr (bank,k))).count : ℝ) := by
        exact_mod_cast d8StoppedContour_nativeCellCount R hFrame
    _ ≤ 54+2*(2*T+2*(Q/ρ)+2*(S/ρ)+J/ρ) := by linarith only [hSum]
    _ = (54+4*T)+(4*Q+4*S+2*J)/ρ := by ring
    _ ≤ (54+4*T)*(R₀/ρ)+(4*Q+4*S+2*J)/ρ := by linarith only [hFront]
    _ = ((54+4*T)*R₀+4*Q+4*S+2*J)/ρ := by ring

end Nuttall.DeficitI
