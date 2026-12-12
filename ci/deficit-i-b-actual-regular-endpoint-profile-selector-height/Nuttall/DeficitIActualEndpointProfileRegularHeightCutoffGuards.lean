import Nuttall.DeficitIActualEndpointAngularEqualityNativeLip

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensPhysicalOrientation
open scoped Topology
noncomputable section

/-- The three exact radial formulas of a true native endpoint lip,
with collar indexed by none and continuations by the actual Bool
turn/parallel tag. -/
def actualEndpointProfileModelPoint (ρ c₁ C₁ : ℝ) (side : Bool)
    (piece : Option Bool) (t : ℝ) : ℂ :=
  match piece with
  | none => lensRay side t
  | some false => lensTransition ρ c₁ C₁ side t
  | some true => lensHorizontal (c₁*ρ) side t

/-- Strict regular physical heights exclude the two radial profile
cutoffs on the actual stopped endpoint parent. A representation of
the actual source point in its true closed radial interval suffices;
the endpoint heights themselves, not all neighboring heights, are
among the finite deleted marks. -/
theorem actual_endpoint_profile_cutoffs_avoid_at_regular_height
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    {ρ c₁ C₁ start stop : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hStart : 0 ≤ start)
    (side : Bool) (piece : Option Bool) (marks : Set ℝ)
    {z : ℂ} (hY : z.im∉marks) :
    let lo := match piece with
      | none => start
      | some false => C₁*ρ
      | some true => 2*(C₁*ρ)
    let hi := match piece with
      | none => C₁*ρ
      | some false => 2*(C₁*ρ)
      | some true => stop
    let γ := actualEndpointProfileModelPoint ρ c₁ C₁ side piece
    hi ≤ S →
    (D.Z (γ lo)).im∈marks →
    (D.Z (γ hi)).im∈marks →
    z∈D.Z '' (γ '' Icc lo hi) →
    ∃ t : ℝ, t∈Ioo lo hi ∧ L (z-A)=γ t ∧ ‖L (z-A)‖=t ∧
      ‖L (z-A)‖≠C₁*ρ ∧ ‖L (z-A)‖≠2*(C₁*ρ) ∧
      ‖L (z-A)‖<S ∧ D.Z (L (z-A))=z := by
  intro lo hi γ hHi hLoMark hHiMark hZ
  obtain ⟨u,⟨t,ht,rfl⟩,hz⟩ := hZ
  have htI : t∈Ioo lo hi := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro he
      apply hY
      rw [←hz,←he]
      exact hLoMark
    · refine lt_of_le_of_ne ht.2 ?_
      intro he
      apply hY
      rw [←hz,he]
      exact hHiMark
  have hq : 0 < C₁*ρ := mul_pos hC hρ
  have htn : 0 ≤ t := by
    cases piece with
    | none => exact hStart.trans ht.1
    | some j =>
      cases j
      · exact hq.le.trans ht.1
      · exact (by positivity : 0 ≤ 2*(C₁*ρ)).trans ht.1
  have hNorm : ‖γ t‖ = t := by
    cases piece with
    | none =>
      change ‖lensRay side t‖=t
      have h : lensRay side t=lensPoint t side (Real.pi/3) := by
        simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
      rw [h,lensPoint_norm _ _ _ htn]
    | some j =>
      cases j
      · exact lensPoint_norm t side (lensAlpha ρ c₁ C₁ t) htn
      · change ‖lensHorizontal (c₁*ρ) side t‖=t
        have hcr : c₁*ρ < t := by
          have ht2 : 2*(C₁*ρ)<t := htI.1
          nlinarith only [ht2,mul_le_mul_of_nonneg_right hSmall hρ.le,hq]
        rw [← lensBeta_polar_eq_horizontal _ _ side (mul_nonneg hc.le hρ.le) hcr]
        exact lensPoint_norm _ _ _ htn
  have hp : γ t∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,hNorm]
    exact ht.2.trans hHi
  have hBack : L (z-A)=γ t := by rw [←hz]; exact (D.right _ hp).2
  have hRadS : ‖L (z-A)‖<S := by
    rw [hBack,hNorm]
    exact htI.2.trans_le hHi
  have hLeft : D.Z (L (z-A))=z := by rw [hBack,hz]
  refine ⟨t,htI,hBack,(congrArg norm hBack).trans hNorm,?_,?_,hRadS,hLeft⟩
  · rw [hBack,hNorm]
    cases piece with
    | none => exact htI.2.ne
    | some j =>
      cases j
      · exact htI.1.ne'
      · exact (lt_trans (by linarith only [hq] : C₁*ρ < 2*(C₁*ρ)) htI.1).ne'
  · rw [hBack,hNorm]
    cases piece with
    | none => exact (lt_trans htI.2 (by linarith only [hq] : C₁*ρ < 2*(C₁*ρ))).ne
    | some j =>
      cases j
      · exact htI.2.ne
      · exact htI.1.ne'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_profile_cutoffs_avoid_at_regular_height
