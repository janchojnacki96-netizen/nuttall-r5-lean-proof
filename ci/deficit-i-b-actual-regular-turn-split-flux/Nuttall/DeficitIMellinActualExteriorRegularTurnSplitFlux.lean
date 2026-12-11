import Nuttall.DeficitIMellinActualExteriorTurnPointLocalExcision
import Nuttall.DeficitIMellinActualRegularEventComplementFlux

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 1300000 in
/-- Literal fixed-label exterior residual flux at an isolated turn: the left
and right persistent pieces have ordinary limits all the way to the turn
height, and the selected shrinking middle piece contributes zero. The
schedule of the three pieces, not their analytic limiting identities, is
an input. Apply on each height side with a degenerate middle piece on a
side without a cap, using the same persistent labels and endpoints. -/
theorem actual_mellin_exterior_regular_turn_split_flux_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0≤ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w z₀ : ℂ) (rL rR : Option Bool) (σ : ι→ℂ→Option Bool)
    (hw : z₀≠w) (hOff : z₀∉range (physicalMomentPoint a b χ))
    (hUpper : z₀∉closedBall (cartPoint a b) ρ)
    (hLower : z₀∉closedBall (cartPoint a (-b)) ρ)
    {xL cL cR xR y : ι→ℝ} {L₀ R₀ : ℝ} {Q : Set ℂ}
    (hComp : IsCompact Q) (hQw : w∉Q)
    (hQoff : ∀ z∈Q, z∉range (physicalMomentPoint a b χ))
    (hL : Tendsto xL l (𝓝 L₀)) (hcL : Tendsto cL l (𝓝 z₀.re))
    (hcR : Tendsto cR l (𝓝 z₀.re)) (hR : Tendsto xR l (𝓝 R₀))
    (hy : Tendsto y l (𝓝 z₀.im))
    (hPL : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (xL i:ℂ)+(t:ℂ)*((cL i:ℂ)-(xL i:ℂ))+(y i:ℂ)*I∈Q)
    (hPR : ∀ᶠ i in l, ∀ t∈Icc (0:ℝ) 1,
      (cR i:ℂ)+(t:ℂ)*((xR i:ℂ)-(cR i:ℂ))+(y i:ℂ)*I∈Q)
    (hPL₀ : ∀ t∈Icc (0:ℝ) 1,
      (L₀:ℂ)+(t:ℂ)*((z₀.re:ℂ)-(L₀:ℂ))+(z₀.im:ℂ)*I∈Q)
    (hPR₀ : ∀ t∈Icc (0:ℝ) 1,
      (z₀.re:ℂ)+(t:ℂ)*((R₀:ℂ)-(z₀.re:ℂ))+(z₀.im:ℂ)*I∈Q) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    dTube=d → 128≤d*a → 128<d*z₀.re → (∀ z∈Q, 128≤d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2,
      Tendsto (fun i =>
        (graphHorizontal (fun z => H rL z j/(z-w)) (y i) (xL i) (cL i) +
         graphHorizontal (fun z => H (σ i z) z j/(z-w)) (y i) (cL i) (cR i)) +
         graphHorizontal (fun z => H rR z j/(z-w)) (y i) (cR i) (xR i))
        l (𝓝 (graphHorizontal (fun z => H rL z j/(z-w)) z₀.im L₀ z₀.re +
          graphHorizontal (fun z => H rR z j/(z-w)) z₀.im z₀.re R₀)) := by
  intro ε d H hdEq hClearA hClear hQclear hg j
  have hLeft := actual_mellin_fixed_label_moving_horizontal_regular_complement
    (R:=R) hq τ hX c hu hh hb hρ ha hb₂ hDegree HT HS ell w rL hComp hQw hQoff
    hL hcL hy hPL hPL₀ hdEq hClearA hQclear hg j
  have hRight := actual_mellin_fixed_label_moving_horizontal_regular_complement
    (R:=R) hq τ hX c hu hh hb hρ ha hb₂ hDegree HT HS ell w rR hComp hQw hQoff
    hcR hR hy hPR hPR₀ hdEq hClearA hQclear hg j
  have hCap := actual_mellin_exterior_turn_point_local_excision
    (R:=R) hq τ hX c hu hh hb hρ ha hb₂ hDegree HT HS ell w z₀ σ hw hOff hUpper hLower
    hcL hcR hy hdEq hClearA hClear hg j
  simpa only [add_zero] using (hLeft.add hCap).add hRight

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_exterior_regular_turn_split_flux_tendsto
