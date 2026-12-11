import Nuttall.DeficitIPhysicalTipAngularDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Uniform local angular monotonicity in actual inverse coordinates.
The base may move along the genuine vertical, so this controls a full
polar box once the vertical point at each radius has been identified. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem physical_upper_angle_strictAnti_near
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ ball (0:ℂ) s)
    (hGrow : 0 < (D.Z₁ l₀*l₀).im) :
    ∃ (B : Set ℂ), B ∈ 𝓝 l₀ ∧ ∃ (δ : ℝ), 0 < δ ∧
      (∀ (l : ℂ), l ∈ B →
        StrictAntiOn (fun θ : ℝ => (D.Z (l*Complex.exp ((θ:ℂ)*I))).re) (Ioo (-δ) δ)) := by
  let rot (l : ℂ) (θ : ℝ) := l*Complex.exp ((θ:ℂ)*I)
  have hc₁ : ContinuousAt D.Z₁ l₀ :=
    (D.second l₀ (ball_subset_closedBall hl₀)).1.continuousAt
  have hX : ContinuousAt (fun l : ℂ => (D.Z₁ l*l).im) l₀ :=
    Complex.continuous_im.continuousAt.comp (hc₁.mul continuousAt_id)
  have hPos : {l : ℂ | 0 < (D.Z₁ l*l).im} ∈ 𝓝 l₀ := by
    have hT : Tendsto (fun l : ℂ => (D.Z₁ l*l).im) (𝓝 l₀) (𝓝 ((D.Z₁ l₀*l₀).im)) := hX
    exact hT.eventually (Ioi_mem_nhds hGrow)
  have hRotC : Continuous (fun p : ℂ × ℝ => rot p.1 p.2) := by unfold rot; fun_prop
  have hRotZ : rot l₀ 0 = l₀ := by simp [rot]
  have hRotT : Tendsto (fun p : ℂ × ℝ => rot p.1 p.2) (𝓝 (l₀,(0:ℝ))) (𝓝 l₀) := by
    have Hc : ContinuousAt (fun p : ℂ × ℝ => rot p.1 p.2) (l₀,(0:ℝ)) :=
      hRotC.continuousAt
    change Tendsto (fun p : ℂ × ℝ => rot p.1 p.2) (𝓝 (l₀,(0:ℝ))) (𝓝 (rot l₀ 0)) at Hc
    simpa only [hRotZ] using Hc
  have hNear : {p : ℂ × ℝ | rot p.1 p.2 ∈ ball (0:ℂ) s ∧
       0 < (D.Z₁ (rot p.1 p.2)*rot p.1 p.2).im} ∈ 𝓝 (l₀,(0:ℝ)) :=
    hRotT.eventually (Filter.Eventually.and (isOpen_ball.mem_nhds hl₀) hPos)
  obtain ⟨B,hB,J,hJ,hBJ⟩ := mem_nhds_prod_iff.mp hNear
  obtain ⟨δ,hδ,hδJ⟩ := Metric.mem_nhds_iff.mp hJ
  refine ⟨B,hB,δ,hδ,?_⟩
  intro l hl
  let f : ℝ → ℝ := fun θ => (D.Z (rot l θ)).re
  have hd (θ : ℝ) (hθ : θ ∈ Ioo (-δ) δ) :
      HasDerivAt f (-(D.Z₁ (rot l θ)*rot l θ).im) θ ∧
        0 < (D.Z₁ (rot l θ)*rot l θ).im := by
    have hθJ : θ ∈ J := hδJ (by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact abs_lt.mpr hθ)
    have H : rot l θ ∈ ball (0:ℂ) s ∧ 0 < (D.Z₁ (rot l θ)*rot l θ).im :=
      hBJ (show (l,θ) ∈ B ×ˢ J from ⟨hl,hθJ⟩)
    let F : ℝ → ℝ := fun t => (D.Z (rot (rot l θ) t)).re
    have hF : HasDerivAt F (-(D.Z₁ (rot l θ)*rot l θ).im) 0 :=
      physicalTip_inverse_angular_deriv D (ball_subset_closedBall H.1)
    have hS : HasDerivAt (fun x : ℝ => x-θ) 1 θ :=
      (hasDerivAt_id θ).sub_const θ
    have hF' : HasDerivAt F (-(D.Z₁ (rot l θ)*rot l θ).im) ((fun x : ℝ => x-θ) θ) := by
      simpa only [sub_self] using hF
    have hEq : F ∘ (fun x : ℝ => x-θ) = f := by
      funext x
      have hrot : rot (rot l θ) (x-θ) = rot l x := by
        unfold rot
        rw [mul_assoc,← Complex.exp_add]
        rw [show ((θ:ℂ)*I)+(((x-θ:ℝ):ℂ)*I) = (x:ℂ)*I by push_cast; ring]
      exact congrArg (fun z => (D.Z z).re) hrot
    have hD := HasDerivAt.comp (h := fun x : ℝ => x-θ) θ hF' hS
    rw [hEq,mul_one] at hD
    exact ⟨hD,H.2⟩
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · exact fun θ hθ => (hd θ hθ).1.continuousAt.continuousWithinAt
  · intro θ hθ
    have H := hd θ (interior_subset hθ)
    rw [H.1.deriv]
    exact neg_lt_zero.mpr H.2

/-- At each genuine vertical point inside the same polar box, positive
increment toward the auxiliary ray is equivalent to physical west. -/
theorem physical_upper_local_wedge_iff_west
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ ball (0:ℂ) s)
    (hGrow : 0 < (D.Z₁ l₀*l₀).im) :
    ∃ (B : Set ℂ), B ∈ 𝓝 l₀ ∧ ∃ (δ : ℝ), 0 < δ ∧
      (∀ (l : ℂ), l ∈ B → ∀ (a : ℝ), (D.Z l).re = a →
        ∀ (θ : ℝ), θ ∈ Ioo (-δ) δ →
        (0 < θ ↔ (D.Z (l*Complex.exp ((θ:ℂ)*I))).re < a)) := by
  obtain ⟨B,hB,δ,hδ,hAnt⟩ := physical_upper_angle_strictAnti_near D hl₀ hGrow
  refine ⟨B,hB,δ,hδ,?_⟩
  intro l hl a ha θ hθ
  let f : ℝ → ℝ := fun θ => (D.Z (l*Complex.exp ((θ:ℂ)*I))).re
  have h0 : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hf0 : f 0 = a := by simpa [f] using ha
  change 0 < θ ↔ f θ < a
  rw [← hf0]
  refine ⟨fun H => hAnt l hl h0 hθ H,?_⟩
  intro H
  by_contra! hθ₀
  by_cases E : θ=0
  · rw [E] at H
    exact lt_irrefl _ H
  · have hNeg : θ < 0 := lt_of_le_of_ne hθ₀ E
    exact (not_lt_of_gt (hAnt l hl hθ h0 hNeg)) H

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_angle_strictAnti_near
#print axioms Nuttall.DeficitI.physical_upper_local_wedge_iff_west
