import Nuttall.DeficitIIFirstModeActualSignedNativeHeightFibres
import Nuttall.DeficitIIFirstModeActualLipsInsideLargeSquare

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar EndpointPositivity TruncatedDeformation
open RightStripBoundary LensEndpointActualLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- A single growing square supplies strict wall clearance for all
literal lip parameters. Its exact marked-height pullback remains finite
even after the two current square wall heights are included. -/
theorem firstMode_signed_saddle_fixed_calendar_lip_inputs
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hDepth : Q.V*Q.S ≤ p 1) (marks₀ : Finset ℝ) :
    let G := J.contour
    ∀ᶠ T : ℝ in atTop, ∀ (right : Bool) (k : D8StoppedLipParent)
      (i : Fin (G.R right k).cells.count),
      let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,k),i⟩
      let A := d10StoppedSource G.E G.N G.R j
      let marks := insert (-T) (insert T marks₀)
      (A.support ∩ (fun s => (A.point s).im) ⁻¹' (marks : Set ℝ)).Finite ∧
        ∀ s ∈ A.support, (A.point s).im ∈ Ioo (-T) T ∧ (A.point s).re ∈ Ioo (-T) T := by
  intro G
  filter_upwards [firstMode_actual_native_lips_eventually_inside_square J hρ hSmall hDepth] with T hT
  intro right k i j A marks
  have hFin : (marks : Set ℝ).Finite := marks.finite_toSet
  refine ⟨firstMode_actual_native_finite_height_of_signed_saddle
    S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hSmall hdlo hdhi hFin j,?_⟩
  intro t ht
  apply hT right k i
  exact subset_closure ⟨t,ht,rfl⟩

end
end Nuttall.DeficitII
