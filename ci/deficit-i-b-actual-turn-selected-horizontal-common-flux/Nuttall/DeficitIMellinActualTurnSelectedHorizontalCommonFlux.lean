import Nuttall.DeficitIMellinActualExteriorRegularTurnMatchesUnbrokenFlux
import Nuttall.DeficitIMellinActualTurnSelectedHorizontalIntegrable

namespace Nuttall.DeficitI
open Complex Filter Set MeasureTheory Metric HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensEndpointAngles
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Glue the exact chart-selected turn flux on the two-contact side to
the unbroken side at the same horizontal event. The shrinking piece retains
the literal physical selection; only the open outside intervals are replaced.
The stated geometric guards and labels concern this one exterior turn. -/
theorem actual_mellin_native_turn_selected_horizontal_matches_unbroken
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ι' : Type*} {l' : Filter ι'} [l'.IsCountablyGenerated]
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    {QS : LensCommonCollar.Scales} {Ac : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {sgn : ℝ}
    (CD : LensCommonCollar.Chart QS Ac F F₁ F₂ Z Z₁ sgn)
    (tipUpper right : Bool)
    (hsmall : 2*QS.c₁ ≤ QS.C₁)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (ell w z₀ : ℂ) (r : Option Bool)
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
    (hLz : L₀ ≤ z₀.re) (hzR : z₀.re ≤ R₀)
    (hLine : ∀ x∈Icc L₀ R₀, (x:ℂ)+(z₀.im:ℂ)*I∈Q)
    {xL' xR' y' : ι'→ℝ}
    (hL' : Tendsto xL' l' (𝓝 L₀)) (hR' : Tendsto xR' l' (𝓝 R₀))
    (hy' : Tendsto y' l' (𝓝 z₀.im))
    (hP' : ∀ᶠ i in l', ∀ t∈Icc (0:ℝ) 1,
      (xL' i:ℂ)+(t:ℂ)*((xR' i:ℂ)-(xL' i:ℂ))+(y' i:ℂ)*I∈Q) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := fun r z => physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
    let label := fun z => endpointTwoLipAngularRegion tipUpper (lensTurnAngleAtSq ρ QS.c₁ QS.C₁) (F z)
    let P := fun x h : ℝ => (x:ℂ)+(h:ℂ)*I
    dTube=d → 128 ≤ d*a → 128<d*z₀.re → (∀ z∈Q, 128 ≤ d*z.re) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ᶠ i in l,
      xL i ≤ cL i ∧ cL i ≤ cR i ∧ cR i ≤ xR i ∧
      (∀ x∈Icc (xL i) (xR i), P x (y i) ∈ closedBall Ac QS.R ∧
        F (P x (y i)) ∈ Complex.slitPlane ∧
        ‖F (P x (y i))‖ ∈ Icc (QS.C₁*ρ) (2*(QS.C₁*ρ))) ∧
      (∀ x∈Icc (xL i) (xR i), P x (y i) ∉ range (physicalMomentPoint a b χ) ∧
        P x (y i) ≠ w ∧ 128 ≤ d*(P x (y i)).re) ∧
      (∀ x∈Ioo (xL i) (cL i), label (P x (y i))=r) ∧
      (∀ x∈Ioo (cR i) (xR i), label (P x (y i))=r)) →
    (∀ᶠ i in l', ∀ x∈Ioo (xL' i) (xR' i), label (P x (y' i))=r) →
    (∀ᶠ i in l', xL' i ≤ xR' i) →
    ∀ j : Fin 2,
      let U := fun z => H r z j/(z-w)
      let V := fun z => H (label z) z j/(z-w)
      Tendsto (fun i => graphHorizontal V (y i) (xL i) (xR i))
        l (𝓝 (graphHorizontal U z₀.im L₀ R₀)) ∧
      Tendsto (fun i => graphHorizontal V (y' i) (xL' i) (xR' i))
        l' (𝓝 (graphHorizontal U z₀.im L₀ R₀)) := by
  intro ε d H label P hdEq hClearA hClear hQclear hg hClips hLabels' hOrd' j U V
  have hLimits := actual_mellin_exterior_regular_turn_matches_unbroken_flux
    (R:=R) hq τ hX c hu hh hb hρ.le ha hb₂ hDegree HT HS ell w z₀ r (fun _ => label)
    hw hOff hUpper hLower hComp hQw hQoff hL hcL hcR hR hy hPL hPR hLz hzR hLine
    hL' hR' hy' hP' hdEq hClearA hClear hQclear hg j
  have he : (fun i =>
      (graphHorizontal U (y i) (xL i) (cL i) + graphHorizontal V (y i) (cL i) (cR i)) +
        graphHorizontal U (y i) (cR i) (xR i)) =ᶠ[l]
      (fun i => graphHorizontal V (y i) (xL i) (xR i)) := by
    filter_upwards [hClips] with i hi
    obtain ⟨hLC,hCC,hCR,hChart,hGuard,hLabL,hLabR⟩ := hi
    have hInt : IntervalIntegrable (fun x => V (P x (y i))) volume (xL i) (xR i) :=
      actual_mellin_native_turn_selected_horizontal_intervalIntegrable
        (R:=R) (y:=y i) hq τ hX c CD tipUpper right hu hh hb hρ hsmall
        ha hb₂ hDegree (hLC.trans (hCC.trans hCR)) HT HS ell w
        hChart hGuard hdEq hClearA hg j
    exact (actual_mellin_native_turn_horizontal_flux_split_at_two_contacts
      tipUpper (lensTurnAngleAtSq ρ QS.c₁ QS.C₁) F q p a b u h R lam d ε χ c ell w j
      (y i) (xL i) (cL i) (cR i) (xR i) hLC hCC hCR r hInt hLabL hLabR).symm
  have he' : (fun i => graphHorizontal U (y' i) (xL' i) (xR' i)) =ᶠ[l']
      (fun i => graphHorizontal V (y' i) (xL' i) (xR' i)) := by
    filter_upwards [hLabels',hOrd'] with i hi hOrd
    apply intervalIntegral.integral_congr_Ioo_of_le hOrd
    intro x hx
    change H r (P x (y' i)) j/(P x (y' i)-w) =
      H (label (P x (y' i))) (P x (y' i)) j/(P x (y' i)-w)
    rw [hi x hx]
  exact ⟨hLimits.1.congr' he,hLimits.2.congr' he'⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_native_turn_selected_horizontal_matches_unbroken
