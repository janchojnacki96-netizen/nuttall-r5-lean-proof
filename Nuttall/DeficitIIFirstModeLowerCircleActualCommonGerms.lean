import Nuttall.DeficitIIFirstModeUpperCircleActualCommonGerms
import Nuttall.DeficitIActualTipConjugateSourceGuards
import Nuttall.DeficitIActualInternalAiryInterfacesReflection

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Metric MeasureTheory TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog OuterReflection
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix ComplexConjugate
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The selected lower-circle source row uses its actual lower chart.
Only the Airy matrix is reflected; the upper source and sector guards
are transported from the *same* lower point using exact reflection. -/
theorem firstMode_lower_circle_commonRow_and_parametrix_from_actual_guards
    {q p : ℕ} {a b u h R lam d ε Xr L η B G M : ℝ}
    {χ : ℝ→ℝ} {LU LL CU CL U₁ U₂ L₁ L₂ : ℂ→ℂ} {w : ℂ}
    {dlU dhU dlL dhL : ℝ} {W : Set ℂ}
    (Q : Scales)
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) LU Q.R Q.S dlU dhU Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LL Q.R Q.S dlL dhL Q.K)
    (CUp : Chart Q (cartPoint a b) CU U₁ U₂ DU.Z DU.Z₁ 1)
    (CLow : Chart Q (cartPoint a (-b)) CL L₁ L₂ DL.Z DL.Z₁ (-1))
    (hCU : CU = fun z => LU (z-cartPoint a b))
    (hCL : CL = fun z => LL (z-cartPoint a (-b)))
    (hq : 0<q) (hd : 0<d) (hρ : 0<ε^8)
    (hdU : 0<dhU) (hdL : 0<dhL) (hCU₁ : 2*dhU≤Q.C₁) (hCL₁ : 2*dhL≤Q.C₁)
    (hM : 1<M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ε^8)) (firstModeLogDomain d) W)
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hw : ‖w-cartPoint a (-b)‖=ε^8)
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
  intro φ PU P ell S
  have hR₁ : ε^8 ≤ Q.R := by linarith only [hρ,hρR]
  have hS₁ : Q.U*ε^8 ≤ Q.S :=
    (mul_le_mul_of_nonneg_left (show ε^8 ≤ 2*ε^8 by linarith only [hρ]) Q.U_pos.le).trans hρS
  obtain ⟨hChartC,hSlit,hPos,hNeg,hDom⟩ :=
    firstMode_circle_chart_and_log_guards Q DL CLow hCL hρ hdL hCL₁ hM HS hAxisL
      hR₁ hS₁ hw hBad
  have hRow : ContinuousAt S w :=
    firstMode_circle_selected_lensRow_continuousAt (h:=h) (R:=R) (lam:=lam)
      HS hd hu c ell hI false CL hSrc hIm hChartC hSlit hPos hNeg hDom
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hGuards := actual_tip_and_conjugate_original_source_guards HS.graph.height_pos
    hEnds hEven false hSrc
  have hwU : ‖conj w-cartPoint a b‖=ε^8 := hGuards.2.2.2.2.2.2.2.2.trans hw
  have hSrcU : conj w∉range (physicalMomentPoint a b χ) := by
    rintro ⟨s,hs⟩
    apply hSrc
    refine ⟨-s,?_⟩
    rw [physicalMomentPoint_height_reflection hEven,hs,Complex.conj_conj]
  have hImU : (conj w).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using hIm
  have hA : cartPoint a (-b) = conj (cartPoint a b) := by
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im]
  have hSpos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hConj :=
    actual_internalAiry_sectorInterfaces_conj_iff DU DL hA
      (show Q.C₁*ε^8 < min Q.S Q.S from lt_min hClip hClip) hInv hSpos hSpos w
  have hBadU : conj w∉d8InternalAirySectorInterfaces DU Q.C₁ (ε^8) :=
    fun H => hBad (hConj.mpr H)
  have hUpper := firstMode_upper_circle_commonRow_and_parametrix_from_actual_guards
    (u:=u) (h:=h) (R:=R) (lam:=lam) Q DU CUp hCU hq hd hρ hdU hCU₁ hM HS c hI
    hwU hBadU hu hSrcU hImU hρR hρS hSmall hAxisU
  have hP : ContinuousAt P w ∧ IsUnit (P w) :=
    firstMode_circle_reflected_parametrix_continuousAt_and_unit PU hUpper.2.1 hUpper.2.2
  exact ⟨hRow,hP.1,hP.2⟩

end
end Nuttall.DeficitII
