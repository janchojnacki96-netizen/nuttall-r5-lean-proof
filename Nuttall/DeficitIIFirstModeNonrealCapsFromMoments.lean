import Nuttall.DeficitIIFirstModeNonrealPhysicalCaps
import Nuttall.DeficitIIFirstModeSelectedTipHalfPower
import Nuttall.DeficitIIFirstModeRegularHorizontalCompactness

namespace Nuttall.DeficitII

open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot
open Complex Set Metric Filter MeasureTheory
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Interval

noncomputable section

set_option maxHeartbeats 4500000 in
/-- Nonreal horizontal limits on the selected contour. At the two tips
the majorants are now conclusions of the same homogeneous moments,
not independent assumptions. Ordinary ambient bounds and analyticity
on the exact open pieces remain inputs. -/
theorem firstMode_nonreal_caps_of_selected_geometry_and_moments
    (G : D10ActualStoppedContour)
    (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    {C₀ E₀ X : ℝ} (hE : 0≤E₀) (hX : RightAnchor C₀ E₀ X)
    {v : PhaseParameterVector} (hv : v∈saddleParamDomain C₀ E₀)
    {n p : ℕ} (hn : 0<n) (hp : 0<p) (c : Fin p→ℂ)
    {d ε : ℝ} (hd : 0<d) (ha : 0<v 0) (ell : ℂ)
    (hρ : 0<ε^8) (hρb : ε^8≤v 1)
    (hSizes : ∀ j, (G.E j).ρ=ε^8)
    (hBox : 0<G.Q.R) {Xr Ls η U S B₀ : ℝ} (hS : 0<S) (hL : 0≤Ls)
    (hOut : ∀ t : Bool, (G.E t).o=if t then I else -I)
    (hTip : ∀ tip : Bool, (G.E tip).chart.tip=cartPoint (v 0) (if tip then v 1 else -(v 1)))
    {L F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (G.E t).chart.tip (L t) G.Q.R G.Q.S (dlo t) (dhi t) G.Q.K)
    (C : ∀ t : Bool, Chart G.Q (G.E t).chart.tip (G.F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (G.E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (G.E t).chart.R=G.Q.S)
    (hCut : ∀ t : Bool, G.Q.C₁*(G.E t).ρ<G.Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(G.E t).chart.R) (G.E t).chart.R ∧
        ((G.E t).chart.velocity k s).im≠0)
    {l r y : ℝ} (hlr : l≤r) (hy : y≠0) {pole : ℂ} (hPole : y≠pole.im) (j : Fin 2) :
    let a := v 0
    let b := v 1
    let u := v 2
    let h := v 3
    let R := v 4
    let lam := v 5
    let χ := closedZeroCoordinate a b u h R lam (v 6) X
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) G.Q.C₁ (G.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) G.Q.C₁ (G.E true).ρ)
    let H := firstModeStoppedH G n p a b u h R lam d ε (ε^8) χ c ell
    let flux := fun t : ℝ => ∫ x in l..r, (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)
    (∀ (t : ℝ) k, ((A k).support ∩ (fun s => ((A k).point s).im) ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    0<u →
    (∀ y∈Ioo (-b) b, χ (-y)=χ y) →
    SzegoLocalTubeData a b Xr Ls η B₀ U χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) univ →
    FirstModeLiteralMomentZero n p a b d ε χ c →
    (∀ z : ℂ, z.im≠0 → (∀ tip : Bool, z≠(G.E tip).chart.tip) →
      ∃ D₀ : ℝ, ∀ᶠ w in 𝓝 z, w∉range (physicalMomentPoint a b χ) → ‖(H w).ofLp j‖≤D₀) →
    Tendsto flux (𝓝 y) (𝓝 (flux y)) ∧
    (∀ sL sR : ℕ→ℝ, Tendsto sL atTop (𝓝 y) → Tendsto sR atTop (𝓝 y) →
      Tendsto (fun k => flux (sL k)-flux (sR k)) atTop (𝓝 0)) ∧
    (∀ᶠ t in 𝓝 y, IntervalIntegrable (fun x : ℝ =>
      (H (cartPoint x t)).ofLp j/(cartPoint x t-pole)) volume l r) := by
  intro a b u h R lam χ A Bad H flux hFib hAnal hu hEven HS hMom hAmbient
  have Ch : LensCommonCollar.Chart G.Q (cartPoint (v 0) (v 1)) (G.F true)
      (F₁ true) (F₂ true) (D true).Z (D true).Z₁ (σ true) := by
    simpa only [hTip,if_true] using C true
  apply firstMode_nonreal_physical_caps_and_intervalIntegrability G MM RR n p a b u h R lam d ε χ c ell
    hOut hTip D C hZ hRadius hCut hSeed hlr hy hPole j hFib hAnal
  · intro s hs
    obtain ⟨B,hB,e,he,hBnd⟩ :=
      firstMode_uniform_nonreal_horizontal_bound_of_nontip_ambient (fun z => (H z).ofLp j)
        (range (physicalMomentPoint a b χ)) (fun tip => (G.E tip).chart.tip)
        l r y s hy hs hAmbient
    exact ⟨B,hB,e,he,fun x hx h1 h2 => hBnd x ⟨hx,h1,h2⟩⟩
  · intro tip
    obtain ⟨e,he,B,hB,h⟩ :=
      firstMode_stopped_H_tip_halfPower_of_literal_moments G hE hX hv hn hp c hd ha ell tip
        hρ hρb hTip hSizes Ch hBox hS hL hu hEven HS hMom
    refine ⟨e,he,B,hB,?_⟩
    rw [hTip]
    exact fun w hw hOff => h w hw hOff j

end
end Nuttall.DeficitII
