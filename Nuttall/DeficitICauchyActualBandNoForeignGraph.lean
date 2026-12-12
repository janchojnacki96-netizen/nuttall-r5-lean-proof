import Nuttall.DeficitICauchyOrderedHeightFiberFaces
import Nuttall.DeficitICauchySameParentGapDisjoint

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section

/-- For the SAME actual stopped parents E/M and auxiliary K, no
two active pieces have the same abscissa in a strict band.
Different parents use the proved finite contact heights; pieces
of the SAME parent use its original injective parameter and the
actual adjacent parameter gaps, not a second contact assumption. -/
theorem d8_actual_band_fragments_no_foreign_graph
    {ι J : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) {b : ℝ} {χ : ℝ→ℝ}
    {Heights : Set ℝ} {a₀ b₀ : ℝ}
    (hGap : Disjoint (Ioo a₀ b₀) Heights)
    (hContacts : ∀ i j, i≠j → ∀ z ∈ d8StoppedParentWithAuxCut E M b χ i ∩
      d8StoppedParentWithAuxCut E M b χ j, z.im∈Heights)
    (parent : J→Option (D8StoppedContourIndex ι))
    (γ : Option (D8StoppedContourIndex ι)→ℝ→ℂ)
    (Dom Events : Option (D8StoppedContourIndex ι)→Set ℝ)
    (l r : J→ℝ) (inv x : J→ℝ→ℝ)
    (hLabel : Function.Injective (fun j => (parent j,(l j,r j))))
    (hInj : ∀ p, InjOn (γ p) (Dom p))
    (hDom : ∀ j, Ioo (l j) (r j) ⊆ Dom (parent j))
    (hL : ∀ j, l j∈Events (parent j)) (hR : ∀ j, r j∈Events (parent j))
    (hCut : ∀ j, Disjoint (Ioo (l j) (r j)) (Events (parent j)))
    (hParam : ∀ j y, y∈Ioo a₀ b₀ → inv j y∈Ioo (l j) (r j))
    (hGraph : ∀ j y, y∈Ioo a₀ b₀ → γ (parent j) (inv j y)=cartPoint (x j y) y)
    (hOn : ∀ j y, y∈Ioo a₀ b₀ →
      cartPoint (x j y) y∈d8StoppedParentWithAuxCut E M b χ (parent j)) :
    ∀ i j, i≠j → ∀ y∈Ioo a₀ b₀, x i y≠x j y := by
  intro i j hij y hy he
  have hGraphEq : cartPoint (x i y) y=cartPoint (x j y) y :=
    congrArg (fun u => cartPoint u y) he
  by_cases hPar : parent i=parent j
  · have hPair : (l i,r i)≠(l j,r j) := fun h => hij (hLabel (Prod.ext hPar h))
    have hLj : l j∈Events (parent i) := hPar.symm ▸ hL j
    have hRj : r j∈Events (parent i) := hPar.symm ▸ hR j
    have hGj : Disjoint (Ioo (l j) (r j)) (Events (parent i)) := hPar.symm ▸ hCut j
    have hDisj := physical_adjacent_parameter_gaps_disjoint
      (hL i) (hR i) hLj hRj (hCut i) hGj hPair
    have hIm := (hGraph i y hy).trans (hGraphEq.trans (hGraph j y hy).symm)
    have hDeq : inv i y=inv j y := by
      apply hInj (parent i) (hDom i (hParam i y hy))
      · exact hPar.symm ▸ hDom j (hParam j y hy)
      · rw [← hPar] at hIm
        exact hIm
    exact (Set.disjoint_left.mp hDisj (hParam i y hy)) (hDeq.symm ▸ hParam j y hy)
  · have hw := hContacts (parent i) (parent j) hPar (cartPoint (x i y) y)
      ⟨hOn i y hy,hGraphEq.symm ▸ hOn j y hy⟩
    exact (Set.disjoint_left.mp hGap hy) (by simpa only [cartPoint_im] using hw)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_band_fragments_no_foreign_graph
