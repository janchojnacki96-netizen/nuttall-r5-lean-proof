import Nuttall.DeficitIRightStripGlobalGraphRegular
import Nuttall.DeficitIPhysicalCutHeightReflection
import Nuttall.DeficitIPhysicalChartInwardCollar

/-! Same-anchor regularity, the uniform real-axis clearance, and
the actual outward slope from the chosen inward chart. These
receipts do not depend on a later coefficient or a square height. -/

namespace Nuttall.DeficitI

open Complex Set RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open RightStripGlobalGraphRegular PhaseGraphSlope

noncomputable section

set_option autoImplicit false

/-- The graph and both literal derivatives use the actual globally
completed zero coordinate; s is chosen before the saddle. -/
theorem exists_same_anchor_closedZero_preparation {C E X : ℝ}
    (hE : 0 ≤ E) (hX : RightAnchor C E X) :
    ∃ s > 0, ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
      let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
      let b := p 1
      ContinuousOn χ (Icc (-b) b) ∧
      (χ (-b) = p 0 ∧ χ b = p 0) ∧
      (∀ y ∈ Ioo (-b) b, p 0 < χ y) ∧
      (∀ y ∈ Icc (-b) b, χ (-y) = χ y) ∧
      (∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y) ∧
      ContinuousOn (deriv χ) (Ioo (-b) b) ∧
      (∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (deriv (deriv χ) y) y) ∧
      s ≤ χ 0-p 0 := by
  obtain ⟨s,hs,hSep⟩ :=
    centralGraph_uniform_separation (δ := (1/2:ℝ)) (by norm_num) hE hX
  refine ⟨s,hs,?_⟩
  intro p hp χ b
  obtain ⟨DP,hA,_,_⟩ := saddleParamDomain_inputs hE hp
  have hAX : p 0 < X := by linarith only [hA,hX.1,endpointRMax_pos C]
  have hPos := hX.2 p hp
  have hL : χ (-b) = p 0 := by
    simpa only [χ,b,neg_one_mul] using
      (closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X (-1)
        (Or.inr rfl))
  have hR : χ b = p 0 := by
    simpa only [χ,b,one_mul] using
      (closedZeroCoordinate_tip (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X 1
        (Or.inl rfl))
  have hRight (y : ℝ) (hy : y ∈ Ioo (-b) b) : p 0 < χ y := by
    have h := (zeroCoordinate_spec DP hAX hy (hPos y ⟨hy.1.le,hy.2.le⟩)).1.1
    change p 0 < closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X y
    rw [closedZeroCoordinate_eq_interior hy]
    exact h
  have H (y : ℝ) (hy : y ∈ Ioo (-b) b) : AnalyticAt ℝ χ y :=
    closedZeroCoordinate_analyticAt DP hAX hPos hy
  refine ⟨closedZeroCoordinate_continuousOn hE hX hp,⟨hL,hR⟩,hRight,
    (fun y hy => closedZeroCoordinate_height_reflection DP hAX hPos hy),
    (fun y hy => (H y hy).differentiableAt.hasDerivAt),
    (fun y hy => (H y hy).deriv.continuousAt.continuousWithinAt),
    (fun y hy => (H y hy).deriv.differentiableAt.hasDerivAt),?_⟩
  let j : GraphParameter := (p,0)
  have hj : j ∈ centralParameterDomain C E (1/2:ℝ) := by
    refine ⟨hp,?_⟩
    change (0:ℝ) ∈ Icc (-(1-(1/2:ℝ))) (1-(1/2:ℝ))
    norm_num
  have hj' : j ∈ interiorParameterDomain C E :=
    centralParameterDomain_subset (show (0:ℝ)<1/2 by norm_num) hj
  have he : χ 0 = centralGraphCoordinate X j := by
    have he₀ : setHeight j = 0 := by simp [j,setHeight]
    have he₁ := closedZeroCoordinate_eq_normalized (X:=X) hE hj'
    rw [he₀] at he₁
    exact he₁
  rw [he]
  exact (hSep j hj).1

/-- A limit-independent radius for the stronger outward-axis
inequality used by the actual split-disk selector. -/
def actualStoppedOutwardAxisRadius (mx V K : ℝ) : ℝ := (mx/V/V)/(2*(K+1))

theorem actualStoppedOutwardAxisRadius_pos
    {mx V K : ℝ} (hmx : 0 < mx) (hV : 0 < V) (hK : 0 ≤ K) :
    0 < actualStoppedOutwardAxisRadius mx V K := by
  unfold actualStoppedOutwardAxisRadius
  exact div_pos (div_pos (div_pos hmx hV) hV) (mul_pos (by norm_num) (by linarith only [hK]))

theorem actual_stopped_outward_axis_from_inward_velocity
    {Z Z₁ Z₂ : ℂ → ℂ} {A : ℂ} {σ T mx my V Acc ρ K : ℝ}
    (Ray : PhysicalInwardRayData (fun t : ℝ => Z (-(t:ℂ))) (fun t : ℝ => -Z₁ (-(t:ℂ)))
      (fun t : ℝ => Z₂ (-(t:ℂ))) A σ T mx my V Acc)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hSmall : ρ < actualStoppedOutwardAxisRadius mx V K) :
    let μ := mx/V
    0 < μ ∧ μ*‖Z₁ 0‖ ≤ (-Z₁ 0).re ∧ K*(2*ρ) < μ/V := by
  intro μ
  have hp : 0 < μ := div_pos Ray.x_pos Ray.speed_pos
  have ht : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr Ray.radius_pos,Ray.radius_pos⟩
  have hv : ‖Z₁ 0‖ ≤ V := by
    simpa only [Complex.ofReal_zero,neg_zero,norm_neg] using Ray.speed 0 ht
  have hx : mx ≤ (-Z₁ 0).re := by
    simpa only [Complex.ofReal_zero,neg_zero] using Ray.horizontal 0 ht
  have hμV : μ*V = mx := by
    dsimp only [μ]
    exact div_mul_cancel₀ _ Ray.speed_pos.ne'
  have hDen : 0 < 2*(K+1) := mul_pos (by norm_num : (0:ℝ)<2) (by linarith only [hK])
  have hSmall' : ρ < (μ/V)/(2*(K+1)) := hSmall
  have h := (lt_div_iff₀ hDen).mp hSmall'
  refine ⟨hp,?_,?_⟩
  · calc
      μ*‖Z₁ 0‖ ≤ μ*V := mul_le_mul_of_nonneg_left hv hp.le
      _ = mx := hμV
      _ ≤ (-Z₁ 0).re := hx
  · calc
      K*(2*ρ) ≤ (K+1)*(2*ρ) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) hρ)
      _ = ρ*(2*(K+1)) := by ring
      _ < μ/V := h

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_same_anchor_closedZero_preparation
#print axioms Nuttall.DeficitI.actualStoppedOutwardAxisRadius_pos
#print axioms Nuttall.DeficitI.actual_stopped_outward_axis_from_inward_velocity
