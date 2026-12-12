import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitIRightStripGlobalGraph

/-! One normalized height margin, chosen from the fixed Q and the
uniform physical upper tip height, works for the actual stopped
middle carrier. Label projection does not alter any physical point. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open LensCommonCollar LensHorizontalOverlap
open RightStripBoundary RightStripGlobalGraph

set_option autoImplicit false

/-- This number is independent of the point, both banks, q,p,t, and
the actual saddle's position in the box. -/
def d8MiddleNormalizedHeightMargin (C : ℝ) (Q : Scales) : ℝ :=
  Q.my*Q.t₀/endpointRMax C

theorem d8MiddleNormalizedHeightMargin_pos (C : ℝ) (Q : Scales) :
    0 < d8MiddleNormalizedHeightMargin C Q := by
  exact div_pos (mul_pos Q.my_pos Q.t₀_pos) (endpointRMax_pos C)

theorem d8ActualMiddleHeight_in_centralParameterDomain
    {C E : ℝ} (Q : Scales) (hE : 0≤E)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E) {y : ℝ}
    (hy : y∈Icc (-(p 1)+Q.my*Q.t₀) (p 1-Q.my*Q.t₀)) :
    let j : GraphParameter := (p,y/(p 1))
    j∈centralParameterDomain C E (d8MiddleNormalizedHeightMargin C Q) ∧
      setHeight j=y := by
  intro j
  let δc := d8MiddleNormalizedHeightMargin C Q
  have hP := saddleParamDomain_inputs hE hp
  have hb : 0<p 1 := hP.1.b_pos
  have hB : p 1≤endpointRMax C := hP.2.2.1
  have hδ : 0<δc := d8MiddleNormalizedHeightMargin_pos C Q
  have hδb : δc*(p 1) ≤ Q.my*Q.t₀ := by
    calc
      δc*(p 1) ≤ δc*endpointRMax C := mul_le_mul_of_nonneg_left hB hδ.le
      _ = Q.my*Q.t₀ := by
        dsimp [δc,d8MiddleNormalizedHeightMargin]
        field_simp [(endpointRMax_pos C).ne'] <;> ring
  constructor
  · refine ⟨hp,?_⟩
    change -(1-δc) ≤ y/(p 1) ∧ y/(p 1) ≤ 1-δc
    refine ⟨(le_div_iff₀ hb).mpr ?_,(div_le_iff₀ hb).mpr ?_⟩
    · nlinarith only [hy.1,hδb]
    · nlinarith only [hy.2,hδb]
  · change (p 1)*(y/(p 1))=y
    field_simp [hb.ne'] <;> ring

/-- Each of the three actual original-height labels is a subset of the
same physical joined graph, with height in the one full window. -/
theorem d8ActualMiddleLabel_closedSource_subset_joined
    {M : D8StoppedLipParent → CauchyAnalyticSource}
    {ZL ZU : ℂ → ℂ} {ρ c₁ C₁ stopL stopU : ℝ} {jL jU : Bool}
    {gL c gU : ℝ → ℝ} {l r u v : ℝ}
    (J : D8LipMiddleData gL c gU l r u v)
    (H : D8StoppedLipLabelCarriers M ZL ZU ρ c₁ C₁ stopL stopU jL jU gL c gU l r u v)
    (j : Option Bool) :
    (M (.inr j)).closedSource ⊆
      graphPoint (d8LipMiddleAbscissa r u gL c gU) '' Icc l v := by
  rcases j with _|(_|_)
  · rw [H.centralMiddle]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨y,⟨J.lower_order.trans hy.1,hy.2.trans J.upper_order⟩,?_⟩
    simp only [graphPoint,J.restrictions.2.1 hy]
  · rw [H.lowerMiddle]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨y,⟨hy.1,hy.2.trans (J.middle_order.le.trans J.upper_order)⟩,?_⟩
    simp only [graphPoint,J.restrictions.1 hy]
  · rw [H.upperMiddle]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hz
    refine ⟨y,⟨(J.lower_order.trans J.middle_order.le).trans hy.1,hy.2⟩,?_⟩
    simp only [graphPoint,J.restrictions.2.2 hy]

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8MiddleNormalizedHeightMargin_pos
#print axioms Nuttall.DeficitI.d8ActualMiddleHeight_in_centralParameterDomain
#print axioms Nuttall.DeficitI.d8ActualMiddleLabel_closedSource_subset_joined
