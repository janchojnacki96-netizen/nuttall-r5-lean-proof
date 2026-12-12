import Nuttall.DeficitILensEndpointActualExit
import Nuttall.DeficitIActualEndpointProfileRegularHeightCutoffGuards
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier
import Nuttall.DeficitICauchyPhysicalNativeRefinement

namespace Nuttall.DeficitI
open Complex Set LensCommonCollar LensEndpointAngles LensPhysicalOrientation
noncomputable section

/-- The exact parent label of a true radial endpoint piece. -/
def actualEndpointProfileParent (tip right : Bool) (piece : Option Bool) :
    D8StoppedContourIndex D8StoppedLipParent :=
  match piece with
  | none => Sum.inl (tip, Sum.inr (some (endpointLensUpper tip right)))
  | some k => Sum.inr (right, Sum.inl (tip,k))

/-- The actual stopped radial endpoints: own first circle exit, the
two angular profile junctions, and the literal stopped parallel radius. -/
def actualEndpointProfileBounds (E : Bool→CauchyLensEndpointAssemblyData)
    (C₁ ρ : ℝ) (stop : Bool→Bool→ℝ) (tip right : Bool) (piece : Option Bool) : ℝ×ℝ :=
  match piece with
  | none => (((E tip).collar (endpointLensUpper tip right)).start,C₁*ρ)
  | some false => (C₁*ρ,2*(C₁*ρ))
  | some true => (2*(C₁*ρ),stop tip right)

/-- Include the literal model-endpoint heights in the finite extra
event set. Coincident heights do not collapse source labels. -/
def actualEndpointProfileEndpointHeights (E : Bool→CauchyLensEndpointAssemblyData)
    (C₁ ρ c₁ : ℝ) (stop : Bool→Bool→ℝ) : Set ℝ :=
  range (fun t : Bool×Bool×Option Bool×Bool =>
    let i := t.1
    let j := t.2.1
    let k := t.2.2.1
    let R := actualEndpointProfileBounds E C₁ ρ stop i j k
    ((E i).chart.Z (actualEndpointProfileModelPoint ρ c₁ C₁ (endpointLensUpper i j)
      k (if t.2.2.2 then R.2 else R.1))).im)

theorem actualEndpointProfileEndpointHeights_finite (E : Bool→CauchyLensEndpointAssemblyData)
    (C₁ ρ c₁ : ℝ) (stop : Bool→Bool→ℝ) :
    (actualEndpointProfileEndpointHeights E C₁ ρ c₁ stop).Finite := Set.finite_range _

theorem actualEndpointProfileEndpointHeights_mem (E : Bool→CauchyLensEndpointAssemblyData)
    (C₁ ρ c₁ : ℝ) (stop : Bool→Bool→ℝ)
    (tip right : Bool) (piece : Option Bool) :
    let R := actualEndpointProfileBounds E C₁ ρ stop tip right piece
    let γ := actualEndpointProfileModelPoint ρ c₁ C₁ (endpointLensUpper tip right) piece
    ((E tip).chart.Z (γ R.1)).im ∈ actualEndpointProfileEndpointHeights E C₁ ρ c₁ stop ∧
    ((E tip).chart.Z (γ R.2)).im ∈ actualEndpointProfileEndpointHeights E C₁ ρ c₁ stop := by
  intro R γ
  exact ⟨⟨(tip,right,piece,false),rfl⟩,⟨(tip,right,piece,true),rfl⟩⟩

/-- Every point of the actual refined endpoint parent stays in the
literal closed radial model interval of the matching chart. The
closed label carrier is transported from the exact parent; this is
not a projection or replacement of physical arclength. -/
theorem actual_refined_endpoint_profile_closed_model_image
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (ρ c₁ C₁ : ℝ) (stop : Bool→Bool→ℝ)
    (tip right : Bool) (piece : Option Bool)
    {gL c gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ c₁ C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL c gU lL rL u₀ u₁)
    (hCollarStop : ((E tip).collar (endpointLensUpper tip right)).stop = C₁*ρ)
    (j : D8StoppedArcIndex E M R)
    (hParent : j.1=actualEndpointProfileParent tip right piece) {z : ℂ} :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let B := actualEndpointProfileBounds E C₁ ρ stop tip right piece
    let γ := actualEndpointProfileModelPoint ρ c₁ C₁ (endpointLensUpper tip right) piece
    z∈A.closedSource → z∈(E tip).chart.Z '' (γ '' Icc B.1 B.2) := by
  intro A B γ hz
  have hPar : z∈(d8StoppedContourSource E M j.1).closedSource :=
    (d8StoppedArcParents E M R j.1).source_subset_parent j.2 hz
  rw [hParent] at hPar
  cases piece with
  | none =>
    change z∈((E tip).analyticSource (Sum.inr (some (endpointLensUpper tip right)))).closedSource at hPar
    rw [(E tip).collar_closedSource,hCollarStop] at hPar
    obtain ⟨t,ht,he⟩ := hPar
    have hPt : (E tip).chart.point (endpointLensUpper tip right) t = (E tip).chart.Z (γ t) := by
      change (E tip).chart.Z (cauchyAiryLensDirection (endpointLensUpper tip right)*(t:ℂ)) =
        (E tip).chart.Z (lensRay (endpointLensUpper tip right) t)
      rw [LensEndpointActualExit.airyDirection_mul_eq_lensRay]
    exact ⟨γ t,⟨t,ht,rfl⟩,hPt.symm.trans he⟩
  | some k =>
    change z∈(M right (Sum.inl (tip,k))).closedSource at hPar
    cases tip <;> cases k
    · rw [N.lowerTurn] at hPar
      exact hPar
    · rw [N.lowerParallel] at hPar
      exact hPar
    · rw [N.upperTurn] at hPar
      exact hPar
    · rw [N.upperParallel] at hPar
      exact hPar

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualEndpointProfileEndpointHeights_finite
#print axioms Nuttall.DeficitI.actualEndpointProfileEndpointHeights_mem
#print axioms Nuttall.DeficitI.actual_refined_endpoint_profile_closed_model_image
