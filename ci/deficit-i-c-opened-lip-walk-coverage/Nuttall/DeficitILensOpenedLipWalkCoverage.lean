import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensActualRadialStop

/-! Exact set coverage of the physical opened lip. The same chart
walk handles the ray, turn and parallel; the global path is the
lower walk, actual central graph and reverse upper walk. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensActualEndpointSupport
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

set_option autoImplicit false

/-- The three exact C44 model pieces are the image of *one*
profile on its precisely clipped radial interval. -/
theorem lensTransition_image_eq_modelSupport
    {ρ c₁ C₁ start stop : ℝ} (upper : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hSmall : 2*c₁≤C₁)
    (hStart : start≤C₁*ρ) (hStop : 2*(C₁*ρ)≤stop) :
    (lensTransition ρ c₁ C₁ upper '' Icc start stop)=
      modelSupport ρ c₁ C₁ start stop upper := by
  have hC : 0<C₁ := by linarith only [hc,hSmall]
  have hCρ : 0<C₁*ρ := mul_pos hC hρ
  ext w
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases le_or_gt t (C₁*ρ) with hL|hL
    · exact Or.inl (Or.inl ⟨t,⟨ht.1,hL⟩,(lensTransition_left_join _ _ _ _ _ hCρ hL).1.symm⟩)
    · rcases le_or_gt t (2*(C₁*ρ)) with hM|hM
      · exact Or.inl (Or.inr ⟨t,⟨hL.le,hM⟩,rfl⟩)
      · exact Or.inr ⟨t,⟨hM.le,ht.2⟩,
          (lensTransition_right_value_D _ _ _ _ _ hρ hc hC hSmall hM.le).1.symm⟩
  · rintro ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)
    · have h : t≤stop := by linarith only [ht.2,hCρ,hStop]
      exact ⟨t,⟨ht.1,h⟩,(lensTransition_left_join _ _ _ _ _ hCρ ht.2).1⟩
    · exact ⟨t,⟨hStart.trans ht.1,ht.2.trans hStop⟩,rfl⟩
    · have h : start≤t := by linarith only [hStart,ht.1,hCρ]
      exact ⟨t,⟨h,ht.2⟩,(lensTransition_right_value_D _ _ _ _ _ hρ hc hC hSmall ht.1).1⟩

/-- A parameter for the lower-to-upper oriented joined lip. The
upper endpoint chart runs backwards (inward depth decreases).
No generic claim about a continuous curve's circle crossings. -/
def openedLipWalk (lower middle upper : ℝ→ℂ)
    (aL bL yL yU aU bU t : ℝ) : ℂ :=
  if t≤bL-aL then lower (aL+t)
  else if t≤(bL-aL)+(yU-yL) then middle (yL+(t-(bL-aL)))
  else upper (bU-(t-((bL-aL)+(yU-yL))))

/-- Every portion of the finite joined lip is covered, including
both seam values. The only seam obligations are equalities of
the literal physical points, not a cover postulate. -/
theorem openedLipWalk_image (lower middle upper : ℝ→ℂ)
    {aL bL yL yU aU bU : ℝ}
    (hL : aL≤bL) (hM : yL<yU) (hU : aU≤bU)
    (hJoinL : lower bL=middle yL) (hJoinU : upper bU=middle yU) :
    openedLipWalk lower middle upper aL bL yL yU aU bU ''
      Icc 0 ((bL-aL)+(yU-yL)+(bU-aU)) =
      (lower '' Icc aL bL) ∪ (middle '' Icc yL yU) ∪ (upper '' Icc aU bU) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases hLt : t≤bL-aL
    · exact Or.inl (Or.inl ⟨aL+t,⟨by linarith only [ht.1],by linarith only [hLt]⟩,
        by simp [openedLipWalk,hLt]⟩)
    · by_cases hMt : t≤(bL-aL)+(yU-yL)
      · exact Or.inl (Or.inr ⟨yL+(t-(bL-aL)),
          ⟨by linarith only [lt_of_not_ge hLt],by linarith only [hMt]⟩,
          by simp [openedLipWalk,hLt,hMt]⟩)
      · exact Or.inr ⟨bU-(t-((bL-aL)+(yU-yL))),
          ⟨by linarith only [ht.2],by linarith only [lt_of_not_ge hMt]⟩,
          by simp [openedLipWalk,hLt,hMt]⟩
  · rintro ((⟨t,ht,rfl⟩|⟨y,hy,rfl⟩)|⟨t,ht,rfl⟩)
    · have hLt : t-aL≤bL-aL := by linarith only [ht.2]
      refine ⟨t-aL,⟨by linarith only [ht.1],by linarith only [hLt,hM,hU]⟩,?_⟩
      simp [openedLipWalk,hLt,show aL+(t-aL)=t by ring]
    · by_cases hyL : y=yL
      · subst y
        refine ⟨bL-aL,⟨by linarith only [hL],by linarith only [hM,hU]⟩,?_⟩
        simpa [openedLipWalk,show aL+(bL-aL)=bL by ring] using hJoinL
      · have hyL' : yL<y := lt_of_le_of_ne hy.1 (Ne.symm hyL)
        let t := (bL-aL)+(y-yL)
        have hLt : ¬ t≤bL-aL := by dsimp [t]; linarith only [hyL']
        have hMt : t≤(bL-aL)+(yU-yL) := by dsimp [t]; linarith only [hy.2]
        refine ⟨t,⟨by dsimp [t]; linarith only [hL,hy.1],by linarith only [hMt,hU]⟩,?_⟩
        simp [openedLipWalk,hLt,hMt,show yL+(t-(bL-aL))=y by dsimp [t]; ring]
    · by_cases htU : t=bU
      · subst t
        let w := (bL-aL)+(yU-yL)
        have hLt : ¬ w≤bL-aL := by dsimp [w]; linarith only [hM]
        refine ⟨w,⟨by dsimp [w]; linarith only [hL,hM],
          by dsimp [w]; linarith only [hU]⟩,?_⟩
        simpa [openedLipWalk,hLt,show w≤(bL-aL)+(yU-yL) from le_rfl,
          show yL+(w-(bL-aL))=yU by dsimp [w]; ring] using hJoinU.symm
      · have htU' : t<bU := lt_of_le_of_ne ht.2 htU
        let w := (bL-aL)+(yU-yL)+(bU-t)
        have hLt : ¬ w≤bL-aL := by dsimp [w]; linarith only [hM,htU']
        have hMt : ¬ w≤(bL-aL)+(yU-yL) := by dsimp [w]; linarith only [htU']
        refine ⟨w,⟨by dsimp [w]; linarith only [hL,hM,htU'],
          by dsimp [w]; linarith only [ht.1]⟩,?_⟩
        simp [openedLipWalk,hLt,hMt,show bU-(w-((bL-aL)+(yU-yL)))=t by dsimp [w]; ring]

/-- Parameterizing the physical lip by its two exact C44 radial
walks and its actual joined graph gives precisely the same
literal union used for the finite-circle-angle theorem. The
two equalities at the attained physical seams are sufficient. -/
theorem actual_opened_lip_walk_image
    {ρ c₁ C₁ aL bL yL yU aU bU : ℝ} (right : Bool)
    (ZL ZU : ℂ→ℂ) (joined : ℝ→ℝ)
    (hρ : 0<ρ) (hc : 0<c₁) (hSmall : 2*c₁≤C₁)
    (hStartL : aL≤C₁*ρ) (hStopL : 2*(C₁*ρ)≤bL)
    (hStartU : aU≤C₁*ρ) (hStopU : 2*(C₁*ρ)≤bU)
    (hY : yL<yU)
    (hJoinL : ZL (lensHorizontal (c₁*ρ) (endpointLensUpper false right) bL) =
      graphPoint joined yL)
    (hJoinU : ZU (lensHorizontal (c₁*ρ) (endpointLensUpper true right) bU) =
      graphPoint joined yU) :
    let lower := ZL ∘ lensTransition ρ c₁ C₁ (endpointLensUpper false right)
    let upper := ZU ∘ lensTransition ρ c₁ C₁ (endpointLensUpper true right)
    openedLipWalk lower (graphPoint joined) upper aL bL yL yU aU bU ''
      Icc 0 ((bL-aL)+(yU-yL)+(bU-aU)) =
      (ZL '' modelSupport ρ c₁ C₁ aL bL (endpointLensUpper false right)) ∪
      (graphPoint joined '' Icc yL yU) ∪
      (ZU '' modelSupport ρ c₁ C₁ aU bU (endpointLensUpper true right)) := by
  intro lower upper
  have hC : 0<C₁ := by linarith only [hc,hSmall]
  have hCρ : 0<C₁*ρ := mul_pos hC hρ
  have hL : aL≤bL := by linarith only [hStartL,hStopL,hCρ]
  have hU : aU≤bU := by linarith only [hStartU,hStopU,hCρ]
  have hJL : lower bL=graphPoint joined yL := by
    change ZL (lensTransition ρ c₁ C₁ (endpointLensUpper false right) bL)=_
    rw [(lensTransition_right_value_D _ _ _ _ _ hρ hc hC hSmall hStopL).1]
    exact hJoinL
  have hJU : upper bU=graphPoint joined yU := by
    change ZU (lensTransition ρ c₁ C₁ (endpointLensUpper true right) bU)=_
    rw [(lensTransition_right_value_D _ _ _ _ _ hρ hc hC hSmall hStopU).1]
    exact hJoinU
  have hLImage : lower '' Icc aL bL =
      ZL '' modelSupport ρ c₁ C₁ aL bL (endpointLensUpper false right) := by
    change (ZL ∘ lensTransition ρ c₁ C₁ (endpointLensUpper false right)) '' Icc aL bL=_
    rw [Set.image_comp ZL (lensTransition ρ c₁ C₁ (endpointLensUpper false right)) (Icc aL bL),
      lensTransition_image_eq_modelSupport _ hρ hc hSmall hStartL hStopL]
  have hUImage : upper '' Icc aU bU =
      ZU '' modelSupport ρ c₁ C₁ aU bU (endpointLensUpper true right) := by
    change (ZU ∘ lensTransition ρ c₁ C₁ (endpointLensUpper true right)) '' Icc aU bU=_
    rw [Set.image_comp ZU (lensTransition ρ c₁ C₁ (endpointLensUpper true right)) (Icc aU bU),
      lensTransition_image_eq_modelSupport _ hρ hc hSmall hStartU hStopU]
  rw [openedLipWalk_image lower (graphPoint joined) upper hL hY hU hJL hJU,hLImage,hUImage]

end

#print axioms Nuttall.DeficitI.lensTransition_image_eq_modelSupport
#print axioms Nuttall.DeficitI.openedLipWalk_image
#print axioms Nuttall.DeficitI.actual_opened_lip_walk_image

end Nuttall.DeficitI
