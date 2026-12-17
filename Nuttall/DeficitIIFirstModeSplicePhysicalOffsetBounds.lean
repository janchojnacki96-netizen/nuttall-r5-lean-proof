import Nuttall.DeficitICauchyActualFixedWindowOffsetsFromK

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI LensCommonCollar LensHorizontalOverlap
open LensEndpointAngles LensPhysicalOrientation LensGlobalBlend
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Each physical splice lies on its own side of K and within the
already certified width of the pair. This avoids assuming a separate
one-sided upper cutoff. The upper splice uses reflected height. -/
theorem firstMode_fixed_splice_signed_offset_bounds
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    {χ : ℝ → ℝ}
    (hχL : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (W (-(t : ℂ))).im = W (-(t : ℂ)))
    (hχU : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let gL := fun right => joinedPhysical (yL+w) (yL+4*w) (yL+2*w) w ρ right χ
      (d8ActualOldHorizontalBank q W false right ρ)
    let gU := fun right y => joinedPhysical (yU+w) (yU+4*w) (yU+2*w) w ρ right
      (fun u => χ (-u)) (fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)) (-y)
    let δ := min (q.c₁*ρ/q.M) ρ
    let M := (2*max (q.c₁/q.m) 1)*ρ
    0 < δ ∧
    (∀ right y, y∈Icc (yL+w) (yL+4*w) →
      δ ≤ sideSign right*(gL right y-χ y) ∧ sideSign right*(gL right y-χ y) ≤ M) ∧
    (∀ right y, y∈Icc (-(yU+4*w)) (-(yU+w)) →
      δ ≤ sideSign right*(gU right y-χ y) ∧ sideSign right*(gU right y-χ y) ≤ M) := by
  intro w yL yU gL gU δ M
  have hM₀ : 0 < q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  have hd : 0 < δ := lt_min (div_pos (mul_pos q.c₁_pos hρ.1) hM₀) hρ.1
  have hl := d8ActualJoinedReference_tamePair_of_chart DL hχL hρ hR
  have hu := d8ActualUpperReference_tamePair_of_chart DU hχU hρ hR
  refine ⟨hd,?_,?_⟩
  · intro right y hy
    have hF : δ ≤ sideSign false*(gL false y-χ y) :=
      d8_actual_lower_joined_fixed_window_offset_K DL hχL hρ false y hy
    have hT : δ ≤ sideSign true*(gL true y-χ y) :=
      d8_actual_lower_joined_fixed_window_offset_K DL hχL hρ true y hy
    have hw : gL true y-gL false y ≤ M := (hl.2.2.2.2 y hy).2.1
    cases right
    · refine ⟨hF,?_⟩
      simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at hF ⊢
      simp only [sideSign,if_true,one_mul] at hT
      linarith only [hw,hT,hd]
    · refine ⟨hT,?_⟩
      simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at hF
      simp only [sideSign,if_true,one_mul] at hT ⊢
      linarith only [hw,hF,hd]
  · intro right y hy
    have hF : δ ≤ sideSign false*(gU false y-χ y) :=
      d8_actual_upper_joined_fixed_window_offset_K DU hχU hρ false y hy
    have hT : δ ≤ sideSign true*(gU true y-χ y) :=
      d8_actual_upper_joined_fixed_window_offset_K DU hχU hρ true y hy
    have hy' : -y ∈ Icc (yU+w) (yU+4*w) :=
      ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have hw : gU true y-gU false y ≤ M := (hu.2.2.2.2 (-y) hy').2.1
    cases right
    · refine ⟨hF,?_⟩
      simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at hF ⊢
      simp only [sideSign,if_true,one_mul] at hT
      linarith only [hw,hT,hd]
    · refine ⟨hT,?_⟩
      simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul] at hF
      simp only [sideSign,if_true,one_mul] at hT ⊢
      linarith only [hw,hF,hd]

end
end Nuttall.DeficitII
