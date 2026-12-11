import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICurvedRoot

namespace Nuttall.DeficitI
open Complex Set Metric CurvedRoot
open LensEndpointAngles LensPhysicalOrientation LensActualEndpointSupport LensHorizontalOverlap
noncomputable section

/-- An exact radial model-support point does not meet K under the
green same-chart full-slit physical guard. Unlike a margin in physical
height this remains valid through the genuine angular turn. -/
theorem d8_actual_radial_support_disjoint_K_of_full_slit
    {ρ c₁ C₁ start stop S b : ℝ} {χ : ℝ→ℝ} (Z : ℂ→ℂ) (side : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hs : 2*c₁≤C₁)
    (hStart₀ : 0<start) (hStart : start≤C₁*ρ) (hStop : 2*(C₁*ρ)≤stop) (hRoom : stop≤S)
    (hSlit : ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane → Z l∉curvedCut b χ) :
    Disjoint (Z '' modelSupport ρ c₁ C₁ start stop side) (curvedCut b χ) := by
  have hGuard :=
    (modelSupport_connected_disk_guards side hρ hc hC hs hStart₀ hStart hStop hRoom).1
  apply Set.disjoint_left.mpr
  rintro w ⟨l,hl,rfl⟩
  exact hSlit l (hGuard hl).1 (hGuard hl).2

/-- All seven CONTINUATION parents of one actual D8 bank avoid the
auxiliary K. Turn and parallel come from the true chart/model
support. The three middle pieces use their individual signed
height offsets rather than just distance to the other lip. -/
theorem d8_actual_continuation_bank_disjoint_K
    (M : D8StoppedLipParent→CauchyAnalyticSource)
    {ZL ZU : ℂ→ℂ} {ρ c₁ C₁ stopL stopU S b : ℝ} {jL jU : Bool}
    {gL c gU χ : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (hLabel : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU lL rL u₀ u₁)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hSmall : 2*c₁≤C₁)
    (hStopL : 2*(C₁*ρ)≤stopL) (hStopU : 2*(C₁*ρ)≤stopU)
    (hRoomL : stopL≤S) (hRoomU : stopU≤S)
    (hSlitL : ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane → ZL l∉curvedCut b χ)
    (hSlitU : ∀ l∈closedBall (0:ℂ) S, l∈Complex.slitPlane → ZU l∉curvedCut b χ)
    (hGL : ∀ y∈Icc lL rL, gL y≠χ y)
    (hGC : ∀ y∈Icc rL u₀, c y≠χ y)
    (hGU : ∀ y∈Icc u₀ u₁, gU y≠χ y) :
    ∀ j : D8StoppedLipParent, Disjoint (M j).closedSource (curvedCut b χ) := by
  have hd : 0<C₁*ρ := mul_pos hC hρ
  have hL := d8_actual_radial_support_disjoint_K_of_full_slit ZL jL hρ hc hC hSmall hd le_rfl
    hStopL hRoomL hSlitL
  have hU := d8_actual_radial_support_disjoint_K_of_full_slit ZU jU hρ hc hC hSmall hd le_rfl
    hStopU hRoomU hSlitU
  have hGraph {l r : ℝ} {v : ℝ→ℝ} (hv : ∀ y∈Icc l r, v y≠χ y) :
      Disjoint (graphPoint v '' Icc l r) (curvedCut b χ) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨y,hy,rfl⟩ hK
    have H := hK.2
    simp only [graphPoint,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,sub_zero,add_zero,mul_one,zero_add] at H
    exact hv y hy H
  intro j
  rcases j with ⟨tip,par⟩|mid
  · cases tip <;> cases par
    · rw [hLabel.lowerTurn]
      apply hL.mono_left
      rintro z ⟨l,hl,rfl⟩
      exact ⟨l,Or.inl (Or.inr hl),rfl⟩
    · rw [hLabel.lowerParallel]
      apply hL.mono_left
      rintro z ⟨l,hl,rfl⟩
      exact ⟨l,Or.inr hl,rfl⟩
    · rw [hLabel.upperTurn]
      apply hU.mono_left
      rintro z ⟨l,hl,rfl⟩
      exact ⟨l,Or.inl (Or.inr hl),rfl⟩
    · rw [hLabel.upperParallel]
      apply hU.mono_left
      rintro z ⟨l,hl,rfl⟩
      exact ⟨l,Or.inr hl,rfl⟩
  · cases mid with
    | none => rw [hLabel.centralMiddle]; exact hGraph hGC
    | some tip =>
      cases tip
      · rw [hLabel.lowerMiddle]; exact hGraph hGL
      · rw [hLabel.upperMiddle]; exact hGraph hGU

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_actual_radial_support_disjoint_K_of_full_slit
#print axioms Nuttall.DeficitI.d8_actual_continuation_bank_disjoint_K
