import Nuttall.DeficitICauchyActualOldHorizontalBankJets
import Nuttall.DeficitILensGlobalBlend

namespace Nuttall.DeficitI
open Complex Set
open LensCommonCollar LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation LensGlobalBlend
noncomputable section

/-- The literal original horizontal bank, on the same C44 chart,
lies a strictly positive signed distance from K, not merely a
positive distance from the opposite bank. -/
theorem d8_actual_old_horizontal_signed_offset_from_K
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tipUpper : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper)) {χ : ℝ→ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im = Z (-(t:ℂ)))
    {ρ y : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hy : y∈axisHeights q Z) (right : Bool) :
    q.c₁*ρ/q.M ≤ sideSign right*(d8ActualOldHorizontalBank q Z tipUpper right ρ y-χ y) := by
  obtain ⟨t,ht,rfl⟩ := hy
  let w₀ := Z (-(t:ℂ))
  let x := d8ActualOldHorizontalBank q Z tipUpper right ρ
  have HM := D.unique_level_matches_endpoint χ hχ ht hρ right
  obtain ⟨d,hd,_⟩ := HM.1
  have hImg := (d8ActualOldHorizontalBank_graphJet D hχ hρ ht right).1
  have hPoint : graphPoint x w₀.im ∈
      {w : ℂ | w∈horizontalImage q Z tipUpper right ρ ∧ w.im=w₀.im} := by
    refine ⟨hImg,?_⟩
    simp [graphPoint,Complex.mul_im]
  rw [HM.2.2 d hd] at hPoint
  have hX : x w₀.im=χ w₀.im+d := by
    have h1 := congrArg Complex.re (Set.mem_singleton_iff.mp hPoint)
    have h2 := congrArg Complex.re (hχ t ht)
    simp only [graphPoint,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at h1 h2
    linarith only [h1,h2]
  have hdH : horizontalHeight F χ w₀.im d =
      (-sideSign tipUpper)*(sideSign right*(q.c₁*ρ)) := by
    unfold horizontalHeight shiftedPoint
    rw [show graphPoint χ w₀.im=w₀ from hχ t ht]
    exact hd.2
  have hBound := (horizontal_offset_existsUnique (D.horizontalStrip_of_axis χ hχ)
    ⟨t,ht,rfl⟩ hρ.1 q.c₁_pos (q.width_of_rho hρ).le right).2 d hd.1 hdH
  change q.c₁*ρ/q.M ≤ sideSign right*(x w₀.im-χ w₀.im)
  rw [hX,add_sub_cancel_left]
  exact hBound.1

/-- A single true joined bank preserves its signed displacement
through the guarded splice; this is stronger than separation of
the two banks as a pair. -/
theorem d8_joined_physical_signed_offset_from_K
    {l r a w ρ τ y : ℝ} {χ x : ℝ→ℝ} (right : Bool) (hw : 0<w)
    (hOld : y<r ∨ y≤l → τ≤sideSign right*(x y-χ y)) :
    min τ ρ ≤ sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y) := by
  by_cases hl : y≤l
  · simpa only [joinedPhysical,hl,ite_true] using
      (min_le_left τ ρ).trans (hOld (.inr hl))
  · by_cases hr : r≤y
    · cases right <;> simp [joinedPhysical,hl,hr,sideSign,min_le_right]
    · have hb := (horizontalBlend_bounds a w ρ τ (sideSign right*(x y-χ y)) right
          (fun z => x z-χ z) y hw (hOld (.inl (lt_of_not_ge hr))) le_rfl).1
      simpa only [joinedPhysical,hl,hr,ite_false,physicalBlend,add_sub_cancel_left] using hb

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_old_horizontal_signed_offset_from_K
#print axioms Nuttall.DeficitI.d8_joined_physical_signed_offset_from_K
