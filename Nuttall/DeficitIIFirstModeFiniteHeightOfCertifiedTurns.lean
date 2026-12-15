import Nuttall.DeficitIIFirstModeFiniteHeightOfCertifiedAtlas

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar EndpointPositivity
open scoped Topology
noncomputable section

/-- The oblique arcs and folded turns use the same physical charts.
The literal radial inverse transfers the turns' finite event sets
without requiring injectivity of height. -/
theorem firstMode_stopped_native_finite_height_of_certified_turns
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hER : ∀ tip, 0 < (E tip).chart.R)
    (hTip : (E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    (hStop : ∀ tip k, ((E tip).collar k).stop < (E tip).chart.R)
    (Q : Scales) {ρ : ℝ} {a : Bool → ℂ}
    {F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (a tip) (F tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (a tip) (fun z => F tip (z-a tip)) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hSame : ∀ tip, (E tip).chart.Z = (D tip).Z)
    (hU : (D true).Z = U.Z) (hL : (D false).Z = L.Z)
    (side : Bool → Bool → Bool)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hdlo : ∀ tip, 0 < dlo tip) (hdhi : ∀ tip, 0 < dhi tip)
    (hCap : 2*(Q.C₁*ρ) < Q.S)
    (hRadial : ∀ bank tip, (R bank (Sum.inl (tip,false))).StoppedRadialLiteral
      (D tip) (side bank tip) false ρ Q.c₁ Q.C₁ (2*(Q.C₁*ρ)))
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let FinHit := fun j => ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun p : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M p).closedSource, z.re=x z.im
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    ∀ j, FinHit j := by
  intro RR A FinHit ParentGraph hParallel hMiddle
  have hTurn (bank tip : Bool) (i : Fin ((R bank (Sum.inl (tip,false))).cells.count)) :
      FinHit ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩ :=
    actual_native_turn_cell_finite_height_pullback (D tip) (C tip) (side bank tip)
      hρ hSmall (hdlo tip) (hdhi tip) hCap E M R bank tip i (hRadial bank tip) hLevels
  exact firstMode_stopped_native_finite_height_of_certified_atlas S E M R U L
    he heSmall hbudget hER hTip hsu hsl hrl ((hSame true).trans hU) ((hSame false).trans hL)
    hOut hStop hLevels hTurn hParallel hMiddle

end
end Nuttall.DeficitII
