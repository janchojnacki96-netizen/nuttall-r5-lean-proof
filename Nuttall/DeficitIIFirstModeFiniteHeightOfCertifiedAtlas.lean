import Nuttall.DeficitIIFirstModeObliqueAnchorsOfCertifiedAtlas
import Nuttall.DeficitIIFirstModeSignedNativeHeight

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar EndpointPositivity
open scoped Topology
noncomputable section

/-- On the exact stopped atlas, provide all finite-height pullbacks
with no independent nonhorizontal seed assumption. The turn charts,
parallel rails and middle graph still give their own literal receipts. -/
theorem firstMode_stopped_native_finite_height_of_certified_atlas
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
    (hU : (E true).chart.Z = U.Z)
    (hL : (E false).chart.Z = L.Z)
    (hOut : ∀ tip : Bool, (E tip).o = if tip then I else -I)
    (hStop : ∀ tip k, ((E tip).collar k).stop < (E tip).chart.R)
    {Levels : Set ℝ} (hLevels : Levels.Finite) :
    let RR := d8StoppedArcParents E M R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let FinHit := fun j => ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' Levels).Finite
    let ParentGraph := fun p : D8StoppedContourIndex D8StoppedLipParent =>
      ∃ x : ℝ→ℝ, ∀ z∈(d8StoppedContourSource E M p).closedSource, z.re=x z.im
    (∀ bank tip i,
      FinHit ⟨Sum.inr (bank,(Sum.inl (tip,false):D8StoppedLipParent)),i⟩) →
    (∀ bank tip, ParentGraph (Sum.inr (bank,(Sum.inl (tip,true):D8StoppedLipParent)))) →
    (∀ bank k, ParentGraph (Sum.inr (bank,(Sum.inr k:D8StoppedLipParent)))) →
    ∀ j, FinHit j := by
  have hU' : (E true).chart.Z =ᶠ[𝓝 (0:ℂ)] U.Z := by rw [hU]
  have hL' : (E false).chart.Z =ᶠ[𝓝 (0:ℂ)] L.Z := by rw [hL]
  have hSeed := firstMode_signed_oblique_anchors_of_certified_atlas S E U L
    he heSmall hbudget hER hTip hsu hsl hrl hU' hL'
  exact firstMode_stopped_native_finite_height_of_signed_anchors E M R hOut hSeed hStop hLevels

end
end Nuttall.DeficitII
