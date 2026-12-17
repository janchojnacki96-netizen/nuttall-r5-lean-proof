import Nuttall.DeficitIIFirstModeLowerCircleActualCommonGerms
import Nuttall.DeficitIIFirstModeActualNativeCircleRegularGuards

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph OuterReflection OuterLog
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

theorem firstMode_lower_circle_germ_at_named_center
    {q p : ℕ} {a b u h R lam d ε Xr L η B G M : ℝ}
    {χ : ℝ→ℝ} {LU LL CU CL U₁ U₂ L₁ L₂ : ℂ→ℂ} {w : ℂ}
    {dlU dhU dlL dhL : ℝ} {W : Set ℂ}
    {AU AL : ℂ} (hAU : AU = cartPoint a b) (hAL : AL = cartPoint a (-b))
    (Q : Scales)
    (DU : PhysicalEndpointInverseCertificate (AU) LU Q.R Q.S dlU dhU Q.K)
    (DL : PhysicalEndpointInverseCertificate (AL) LL Q.R Q.S dlL dhL Q.K)
    (CUp : Chart Q (AU) CU U₁ U₂ DU.Z DU.Z₁ 1)
    (CLow : Chart Q (AL) CL L₁ L₂ DL.Z DL.Z₁ (-1))
    (hCU : CU = fun z => LU (z-AU))
    (hCL : CL = fun z => LL (z-AL))
    (hq : 0<q) (hd : 0<d) (hρ : 0<ε^8)
    (hdU : 0<dhU) (hdL : 0<dhL) (hCU₁ : 2*dhU≤Q.C₁) (hCL₁ : 2*dhL≤Q.C₁)
    (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hw : ‖w-AL‖=ε^8)
    (hBad : w∉d8InternalAirySectorInterfaces DL Q.C₁ (ε^8))
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), DL.Z (conj z)=conj (DU.Z z))
    (hClip : Q.C₁*ε^8 < Q.S)
    (hu : 0<u) (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0)
    (hρR : 2*ε^8≤Q.R) (hρS : Q.U*(2*ε^8)≤Q.S) (hSmall : Q.K*(2*ε^8)≤Q.V⁻¹/8)
    (hAxisU : ∀ t∈Icc 0 Q.S, DU.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hAxisL : ∀ t∈Icc 0 Q.S, DL.Z (-(t:ℂ)) ∈ curvedCut b χ) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ CU φ
    let P := lowerParametrixReflection PU
    let ell := upperVerticalGConstant a u h R lam ε
    let S := fun z => firstModeLensRow (endpointCircleLensRegion false (CL z))
      q p a b u h R lam d ε χ c ell z
    ContinuousAt S w ∧ ContinuousAt P w ∧ IsUnit (P w) := by
  subst AU
  subst AL
  exact firstMode_lower_circle_commonRow_and_parametrix_from_actual_guards (u:=u) (h:=h) (R:=R) (lam:=lam)
    Q DU DL CUp CLow hCU hCL hq hd hρ hdU hdL hCU₁ hCL₁ hM HS c hI hw hBad hEven hInv
    hClip hu hSrc hIm hρR hρS hSmall hAxisU hAxisL

/-- Produce the genuine lower common-row germ and invertible Airy
germ from the same regular native circle and actual cut calendar. -/
theorem firstMode_actual_native_lower_circle_germ_of_calendar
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
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hInv : ∀ᶠ z in 𝓝 (0:ℂ), (D false).Z (conj z)=conj ((D true).Z z))
    (j : D8StoppedArcIndex E N T) (slot : Fin 24)
    (hParent : j.1=Sum.inl (false,Sum.inl slot))
    (X : ℝ→ℝ) {lo hi y : ℝ} (hy : y∈Ioo lo hi)
    (marks : Set ℝ) (h0 : (0:ℝ)∈marks) (hReg : y∉marks) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N T)
    let carrier := d8AugmentedHeightParentCarrier E N T D Q.C₁ b χ
    let w := cartPoint (X y) y
    (∀ i k, i≠k → ∀ v∈carrier i∩carrier k, v.im∈marks) →
    (∀ v∈(A j).closedSource, v∈curvedCut b χ → v.im∈marks) →
    (∀ (k : Option Bool) v, v∈(A j).closedSource →
      v∈d8InternalAiryUnitAxis (D false) (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ (E false).ρ →
      v.im∈marks) →
    (∀ t∈Ioo lo hi, cartPoint (X t) t∈(A j).closedSource) →
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) (ε^8) a b d χ (F true) φ
    let P := lowerParametrixReflection PU
    let ell := upperVerticalGConstant a u h R lam ε
    let S := fun z => firstModeLensRow (endpointCircleLensRegion false (F false z))
      q p a b u h R lam d ε χ c ell z
    ContinuousAt S w ∧ ContinuousAt P w ∧ IsUnit (P w) := by
  intro A carrier w hContact hOld hAux hRow
  have hc : Q.C₁*(E false).ρ≤Q.S := by rw [hRad]; exact hClip.le
  obtain ⟨hw,hs,hi,_,hb⟩ :=
    firstMode_actual_native_circle_regular_guards E N T D Q.C₁ a b χ marks
      ⟨HS.graph.left_end,HS.graph.right_end⟩ hTip hOut h0 j false slot hParent hc (hAxis false)
      X hy hReg hContact hOld hAux hRow
  have hw' : ‖w-(E false).chart.tip‖=ε^8 := hw.trans (hRad false)
  have hb' : w∉d8InternalAirySectorInterfaces (D false) Q.C₁ (ε^8) := by
    simpa only [hRad false] using hb
  have hU : (E true).chart.tip=cartPoint a b := by simpa only [if_true] using hTip true
  have hL : (E false).chart.tip=cartPoint a (-b) := by
    simpa only [Bool.false_eq_true,if_false] using hTip false
  exact firstMode_lower_circle_germ_at_named_center (u:=u) (h:=h) (R:=R) (lam:=lam) hU hL Q (D true) (D false)
    (C true) (C false) (hChart true) (hChart false) hq hd hρ
    (hdhi true) (hdhi false) (hC true) (hC false) hM HS c hI hw' hb' hEven hInv
    hClip hu hs hi hρR hρS hSmall (hAxis true) (hAxis false)

end
end Nuttall.DeficitII
