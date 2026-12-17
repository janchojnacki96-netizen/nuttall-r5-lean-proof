import Nuttall.DeficitIIFirstModeUpperCircleActualCommonGerms
import Nuttall.DeficitIIFirstModeActualNativeCircleRegularGuards

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem firstMode_upper_circle_germ_at_named_center
    {q p : ℕ} {a b u h R lam d ε Xr L η B G dlo dhi M : ℝ}
    {χ : ℝ→ℝ} {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    {W : Set ℂ}
    {AU : ℂ} (hAU : AU = cartPoint a b)
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (AU) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (AU) chart F₁ F₂ D.Z D.Z₁ 1)
    (hChart : chart = fun z => Lc (z-AU))
    (hq : 0 < q) (hd : 0 < d) (hρ : 0 < ε^8) (hdhi : 0 < dhi) (hC : 2*dhi≤Q.C₁)
    (hM : 1 < M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hw : ‖w-AU‖=ε^8)
    (hBad : w∉d8InternalAirySectorInterfaces D Q.C₁ (ε^8))
    (hu : 0 < u) (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (hρR : 2*ε^8≤Q.R) (hρS : Q.U*(2*ε^8)≤Q.S) (hSmall : Q.K*(2*ε^8)≤Q.V⁻¹/8)
    (hAxis : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let P := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ chart φ
    let ell := upperVerticalGConstant a u h R lam ε
    let S := fun z => firstModeLensRow (endpointCircleLensRegion true (chart z))
      q p a b u h R lam d ε χ c ell z
    ContinuousAt S w ∧ ContinuousAt P w ∧ IsUnit (P w) := by
  subst AU
  exact firstMode_upper_circle_commonRow_and_parametrix_from_actual_guards (u:=u) (h:=h) (R:=R) (lam:=lam)
    Q D C hChart hq hd hρ hdhi hC hM HS c hI hw hBad hu hSrc hIm hρR hρS hSmall hAxis

/-- Produce the genuine upper common-row germ and invertible Airy
germ from the same regular native circle and actual cut calendar. -/
theorem firstMode_actual_native_upper_circle_germ_of_calendar
    {q p : ℕ} {a b u h R lam d ε Xr L η B G M : ℝ} {χ : ℝ→ℝ} {W : Set ℂ}
    (Q : Scales) (E : Bool→CauchyLensEndpointAssemblyData)
    (N : Bool→D8StoppedLipParent→CauchyAnalyticSource) (T : D8StoppedArcRefinement N)
    {Lc F F₁ F₂ : Bool→ℂ→ℂ} {dl dh : Bool→ℝ}
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (Lc t) Q.R Q.S (dl t) (dh t) Q.K)
    (C : ∀ t, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (if t then 1 else -1))
    (hChart : ∀ t, F t = fun z => Lc t (z-(E t).chart.tip))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hRad : ∀ t, (E t).ρ=ε^8)
    (hq : 0<q) (hd : 0<d) (hρ : 0<ε^8)
    (hdhi : ∀ t, 0<dh t) (hC : ∀ t, 2*dh t≤Q.C₁) (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hu : 0<u) (hρR : 2*ε^8≤Q.R) (hρS : Q.U*(2*ε^8)≤Q.S)
    (hSmall : Q.K*(2*ε^8)≤Q.V⁻¹/8)
    (hClip : Q.C₁*ε^8 < Q.S)
    (hAxis : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ)) ∈ curvedCut b χ)
    (j : D8StoppedArcIndex E N T) (slot : Fin 24)
    (hParent : j.1=Sum.inl (true,Sum.inl slot))
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi)
    (marks : Set ℝ) (h0 : (0:ℝ)∈marks) (hReg : y∉marks) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N T)
    let carrier := d8AugmentedHeightParentCarrier E N T D Q.C₁ b χ
    let w := cartPoint (X y) y
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D true) (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ (E true).ρ →
      v.im∈marks) →
    (∀ t∈Ioo lo hi, cartPoint (X t) t∈(A j).closedSource) →
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (F true) φ
    let P := PU
    let ell := upperVerticalGConstant a u h R lam ε
    let S := fun z => firstModeLensRow (endpointCircleLensRegion true (F true z))
      q p a b u h R lam d ε χ c ell z
    ContinuousAt S w ∧ ContinuousAt P w ∧ IsUnit (P w) := by
  intro A carrier w hContact hOld hAux hRow
  have hc : Q.C₁*(E true).ρ≤Q.S := by rw [hRad]; exact hClip.le
  obtain ⟨hw,hs,hi,_,hb⟩ :=
    firstMode_actual_native_circle_regular_guards E N T D Q.C₁ a b χ marks
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hTip hOut h0 j true slot hParent hc (hAxis true)
      X hy hReg hContact hOld hAux hRow
  have hw' : ‖w-(E true).chart.tip‖=ε^8 := hw.trans (hRad true)
  have hb' : w∉d8InternalAirySectorInterfaces (D true) Q.C₁ (ε^8) := by
    simpa only [hRad true] using hb
  have hU : (E true).chart.tip=cartPoint a b := by simpa only [if_true] using hTip true
  exact firstMode_upper_circle_germ_at_named_center (u:=u) (h:=h) (R:=R) (lam:=lam) hU Q (D true) (C true)
    (hChart true) hq hd hρ (hdhi true) (hC true) hM HS c hI hw' hb' hu hs hi
    hρR hρS hSmall (hAxis true)

end
end Nuttall.DeficitII
