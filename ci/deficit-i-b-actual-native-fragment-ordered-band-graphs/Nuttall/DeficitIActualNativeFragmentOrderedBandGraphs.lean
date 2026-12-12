import Nuttall.DeficitICauchyActualBandNoForeignGraph
import Nuttall.DeficitICauchyPhysicalMonotoneHeightGraph

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
open scoped Interval
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Realize and order the active sections of a true stopped-contour
regular band. The section index is not the parent index: a folded
native source may contribute several distinct parameter gaps.
The order is carried by one permutation throughout the band. -/
theorem d8_actual_native_fragments_make_ordered_band_graphs
    {ι J : Type*} [Fintype J] (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) {b : ℝ} {χ : ℝ→ℝ}
    {Heights : Set ℝ} {lo hi anchor : ℝ}
    (hAnchor : anchor∈Ioo lo hi)
    (hGap : Disjoint (Ioo lo hi) Heights)
    (hContacts : ∀ i j, i≠j → ∀ z ∈ d8StoppedParentWithAuxCut E M b χ i ∩
      d8StoppedParentWithAuxCut E M b χ j, z.im∈Heights)
    (parent : J→Option (D8StoppedContourIndex ι))
    (γ : Option (D8StoppedContourIndex ι)→ℝ→ℂ)
    (Dom Events : Option (D8StoppedContourIndex ι)→Set ℝ)
    (l r : J→ℝ)
    (hLabel : Function.Injective (fun j => (parent j,(l j,r j))))
    (hInj : ∀ p, InjOn (γ p) (Dom p))
    (hDom : ∀ j, Ioo (l j) (r j) ⊆ Dom (parent j))
    (hL : ∀ j, l j∈Events (parent j)) (hR : ∀ j, r j∈Events (parent j))
    (hCut : ∀ j, Disjoint (Ioo (l j) (r j)) (Events (parent j)))
    (hOrd : ∀ j, l j < r j)
    (hγ : ∀ j, ContinuousOn (γ (parent j)) (Icc (l j) (r j)))
    (hMono : ∀ j, StrictMonoOn (fun t => (γ (parent j) t).im) (Icc (l j) (r j)) ∨
      StrictAntiOn (fun t => (γ (parent j) t).im) (Icc (l j) (r j)))
    (hActive : ∀ j, Ioo lo hi ⊆ Ioo (min (γ (parent j) (l j)).im (γ (parent j) (r j)).im)
      (max (γ (parent j) (l j)).im (γ (parent j) (r j)).im))
    (hOn : ∀ j, γ (parent j) '' Ioo (l j) (r j) ⊆
      d8StoppedParentWithAuxCut E M b χ (parent j)) :
    ∃ m : ℕ, ∃ order : Fin m ≃ J, ∃ inv : J→ℝ→ℝ,
      let x := fun j y => (γ (parent j) (inv j y)).re
      (∀ j, ContinuousOn (x j) (Ioo lo hi)) ∧
      (∀ j y, y∈Ioo lo hi → inv j y∈Ioo (l j) (r j) ∧
        γ (parent j) (inv j y)=cartPoint (x j y) y) ∧
      (∀ j t, t∈Icc (l j) (r j) → inv j (γ (parent j) t).im=t) ∧
      (∀ y∈Ioo lo hi, StrictMono (fun i => x (order i) y)) := by
  classical
  have hChoose (j : J) := physical_monotone_height_piece_graph (hOrd j).le (hγ j) (hMono j)
  choose inv hInvC hInvRight hInvLeft hImage using hChoose
  let x := fun j y => (γ (parent j) (inv j y)).re
  have hInv (j : J) (y : ℝ) (hy : y∈Ioo lo hi) :
      inv j y∈Ioo (l j) (r j) ∧ (γ (parent j) (inv j y)).im=y := by
    have hY := hActive j hy
    have hT : y∈uIcc (γ (parent j) (l j)).im (γ (parent j) (r j)).im :=
      Ioo_subset_Icc_self hY
    obtain ⟨hParam,hEq⟩ := hInvRight j y hT
    have hnL : inv j y≠l j := by
      intro he
      have hYeq := hEq
      rw [he] at hYeq
      rw [← hYeq] at hY
      rcases le_total (γ (parent j) (l j)).im (γ (parent j) (r j)).im with h|h
      · exact (lt_irrefl _ (by simpa only [min_eq_left h] using hY.1))
      · exact (lt_irrefl _ (by simpa only [max_eq_left h] using hY.2))
    have hnR : inv j y≠r j := by
      intro he
      have hYeq := hEq
      rw [he] at hYeq
      rw [← hYeq] at hY
      rcases le_total (γ (parent j) (l j)).im (γ (parent j) (r j)).im with h|h
      · exact (lt_irrefl _ (by simpa only [max_eq_right h] using hY.2))
      · exact (lt_irrefl _ (by simpa only [min_eq_right h] using hY.1))
    exact ⟨⟨lt_of_le_of_ne hParam.1 hnL.symm,lt_of_le_of_ne hParam.2 hnR⟩,hEq⟩
  have hGraph (j : J) (y : ℝ) (hy : y∈Ioo lo hi) :
      γ (parent j) (inv j y)=cartPoint (x j y) y := by
    apply Complex.ext
    · exact (cartPoint_re _ _).symm
    · exact (hInv j y hy).2.trans (cartPoint_im _ _).symm
  have hC (j : J) : ContinuousOn (x j) (Ioo lo hi) := by
    have hMap : MapsTo (inv j) (Ioo lo hi) (Icc (l j) (r j)) :=
      fun y hy => Ioo_subset_Icc_self (hInv j y hy).1
    have hInvOn : ContinuousOn (inv j) (Ioo lo hi) :=
      (hInvC j).mono (fun y hy => Ioo_subset_Icc_self (hActive j hy))
    exact Complex.continuous_re.comp_continuousOn ((hγ j).comp hInvOn hMap)
  have hNo := d8_actual_band_fragments_no_foreign_graph E M hGap hContacts
    parent γ Dom Events l r inv x hLabel hInj hDom hL hR hCut
    (fun j y hy => (hInv j y hy).1) hGraph
    (fun j y hy => (hGraph j y hy) ▸ hOn j (mem_image_of_mem _ (hInv j y hy).1))
  obtain ⟨m,ord,ho⟩ := finite_height_graph_anchors_ordered_on_band hAnchor hC hNo
  exact ⟨m,ord,inv,hC,fun j y hy => ⟨(hInv j y hy).1,hGraph j y hy⟩,
    fun j t ht => (hInvLeft j t ht).2,ho⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_native_fragments_make_ordered_band_graphs
