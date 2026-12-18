import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIAiryActualSelectedCircleP
import Nuttall.DeficitIMellinActualSelectedCircleS
import Nuttall.DeficitIPhysicalUpperVerticalGSum

namespace Nuttall.DeficitI
open Complex Set Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensEndpointAngles LowerEndpointGraph HomogeneousRow PhysicalPhaseAdapter OuterLog
  EndpointPositivity SzegoInfinity
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 5000000 in
/-- The actual paired D7 point trace and the two ambient continuities
consumed by the native-literal square bank installer. All constants
come from the same Mellin parameter packet. Analytic bank conclusions
are constructed here, not assumed through D7 ambient hypotheses. -/
theorem actual_stopped_H_paired_circle_fields_at_regular_point
    {C E Xr δ Lcap M : ℝ} (hE : 0≤E)
    (hXR : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor C E Xr)
    (p₇ : PhaseParameterVector) (hp : p₇∈saddleParamDomain C E)
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    (hC : C=9/4-2*Real.log 2)
    (hε : p₇ 6=(mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹)
    {χ : ℝ→ℝ} (hχ : χ=closedZeroCoordinate (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) (p₇ 6) Xr)
    (Q : Scales) (F F₁ F₂ L : Bool→ℂ→ℂ) {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (cartPoint (p₇ 0) ((if tip then 1 else -1)*(p₇ 1)))
      (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (cartPoint (p₇ 0) ((if tip then 1 else -1)*(p₇ 1)))
      (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hU : ∀ tip, Q.U=(10/9:ℝ)*dhi tip) (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤Q.C₁)
    (hAxis : ∀ tip r, r∈Icc 0 Q.S → (D tip).Z (-(r:ℂ))∈curvedCut (p₇ 1) χ)
    (rExit : Bool→Bool→ℝ) (hM : 1<M) (hL : 0≤Lcap)
    {v : ℂ} (tip : Bool) :
    let a := p₇ 0
    let b := p₇ 1
    let u := p₇ 2
    let h := p₇ 3
    let R := p₇ 4
    let lam := p₇ 5
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax C
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax C))
    let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
      (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
    let w := if tip then v else conj v
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true)
      (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z))
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        q p a b u h R lam d ε χ c ell z
    PhaseData a b u h R lam ε →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      G χ (deriv χ) (weightLog d) (physicalCutTube (curvedCut b χ) (M*ρ))
      (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → Q.C₁*ρ≤Q.S → 2*ρ≤1 →
    Q.K*(2*ρ)≤Q.V⁻¹/8 →
    ‖v-cartPoint a ((if tip then 1 else -1)*b)‖=ρ →
    ‖w-cartPoint a b‖=ρ →
    v∉range (physicalMomentPoint a b χ) → w∉curvedCut b χ →
    (∀ t j, rExit t j∈Icc 0 (Q.C₁*ρ) ∧
      ‖(D t).Z (lensRay j (rExit t j))-cartPoint a ((if t then 1 else -1)*b)‖=ρ) →
    (∀ j, v ≠ (D tip).Z (lensRay j (rExit tip j))) →
    (∀ j, w ≠ (D true).Z (lensRay j (rExit true j))) →
    (F true w).arg≠0 → w≠cartPoint a b+ρ•Complex.I →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      phaseWithRoot a u h R lam ε ((D true).Z l) (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∃ T : D7CircleTrace (q:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G),
      d7CircleUpper T=PU w ∧ T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) ∧
      ContinuousAt PU w ∧ ContinuousAt S v := by
  intro a b u h R lam ε d ell ρ Kmax G K κ w PU S DP hda HT HS hρb hρR hρS hCutρ hρ₁ hSmall
    hv hw hvOff hwOff hExit hvExit hwExit hOld hNew hPhase
  have hεp : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) hεp
  have hρ : 0<ρ := by
    have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
    exact div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  have hρR' : ρ<Q.R := by linarith only [hρ,hρR]
  have hCenter : cartPoint a ((if true then 1 else -1)*b)=cartPoint a b := by simp
  have hCenter' : cartPoint a ((if true then 1 else -1)*b)=exteriorPhaseRayPoint a b 1 0 := by
    simp [cartPoint,exteriorPhaseRayPoint,mul_comm]
  let D' : PhysicalEndpointInverseCertificate (cartPoint a b) (L true) Q.R Q.S
      (dlo true) (dhi true) Q.K := hCenter ▸ D true
  let D'' : PhysicalEndpointInverseCertificate (exteriorPhaseRayPoint a b 1 0) (L true) Q.R Q.S
      (dlo true) (dhi true) Q.K := hCenter' ▸ D true
  have cCast {A B : ℂ} {Lc : ℂ→ℂ} {lo hi : ℝ}
      (e : A=B) (T : PhysicalEndpointInverseCertificate A Lc Q.R Q.S lo hi Q.K) :
      let T' : PhysicalEndpointInverseCertificate B Lc Q.R Q.S lo hi Q.K := e ▸ T
      T'.Z=T.Z ∧ T'.Z₁=T.Z₁ := by
    subst B
    exact ⟨rfl,rfl⟩
  obtain ⟨hZ',hZ₁'⟩ := cCast hCenter (D true)
  obtain ⟨hZ'',hZ₁''⟩ := cCast hCenter' (D true)
  have CD' : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D'.Z D'.Z₁ 1 := by
    change D'.Z=(D true).Z at hZ'
    change D'.Z₁=(D true).Z₁ at hZ₁'
    rw [hZ',hZ₁',←hCenter]
    exact DC true
  have CD'' : Chart Q (exteriorPhaseRayPoint a b 1 0) (F true) (F₁ true) (F₂ true) D''.Z D''.Z₁ 1 := by
    change D''.Z=(D true).Z at hZ''
    change D''.Z₁=(D true).Z₁ at hZ₁''
    rw [hZ'',hZ₁'',←hCenter']
    exact DC true
  have hAx' (r : ℝ) (hr : r∈Icc 0 Q.S) : D'.Z (-(r:ℂ))∈curvedCut b χ := by
    have hZ : D'.Z=(D true).Z := hZ'
    rw [hZ]
    exact hAxis true r hr
  have hExit' (j : Bool) : rExit true j∈Icc 0 (Q.C₁*ρ) ∧
      ‖D'.Z (lensRay j (rExit true j))-cartPoint a b‖=ρ := by
    have hZ : D'.Z=(D true).Z := hZ'
    rw [hZ,←hCenter]
    exact hExit true j
  have hwExit' (j : Bool) : w≠D'.Z (lensRay j (rExit true j)) := by
    have hZ : D'.Z=(D true).Z := hZ'
    rw [hZ]
    exact hwExit j
  obtain ⟨_,hSlit,_,_,_⟩ := actual_regular_circle_chart_guards D' CD' (hU true) (hdhi true)
    (hC₁ true) hρ hρR'.le hCutρ hw hAx' hwOff (rExit true) hExit' hwExit'
  have hPU : ContinuousAt PU w := actualD7UpperCircleValue_continuousAt_regular Q D' CD'
    (hU true) (hdhi true) (hC₁ true) (by exact_mod_cast hq) hd hρ hρR hρS hCutρ
    hSmall HT HS hM hw hwOff hAx' (rExit true) hExit' hwExit' hOld hNew
    (by have hZ : D'.Z=(D true).Z := hZ'; simpa only [hZ] using hPhase)
  have hKmax : Kmax=Xr+endpointRMax (9/4-2*Real.log 2) := by change _+endpointRMax C=_; rw [hC]
  have hG : G=physicalSzegoValueCap δ (Xr+endpointRMax (9/4-2*Real.log 2)) := by
    change physicalSzegoValueCap δ Kmax=_
    rw [hKmax]
  have hHS := HS
  rw [hG] at hHS
  have hHT := HT
  rw [hKmax] at hHT
  have hSS : ContinuousAt S v :=
    (actual_mellin_selected_S_radial_sides hq hq₁ τ hX c ell tip rfl Q (D tip) (DC tip)
      (hU tip) (hdhi tip) (hC₁ tip) (hAxis tip) (rExit tip) hvExit
      DP hHT hHS hρb hρR' hCutρ hv hvOff (hExit tip)).2.1
  have hεE : p₇ 6=ε := hε
  have hPE : 0<p₇ 6 := hεE.symm ▸ hεp
  have hZZ : D''.Z=(D true).Z := hZ''
  obtain ⟨T,hT⟩ := actual_d7_paired_circle_trace Q q hq hE hXR hp hχ hd hda D'' CD''
    HT HS hL hρ hρb.le hρR hρS (hU true) hρ₁ hPE hM hw hwOff hSlit
    (by simpa only [hZZ,hεE] using hPhase)
    (by intro r hr; rw [hZZ]; exact hAxis true r hr)
  rcases hT with ⟨hNu,hNl,hWeight,hModel,hAngle,hSector,hOuter,hPhi,hInside,hTU,hTL⟩
  clear hNu hNl hWeight hModel hAngle hSector hOuter hPhi hInside
  -- Rewrite only the already chosen physical ε and the two required trace receipts.
  revert hTU hTL T
  rw [hεE]
  intro T hTU hTL
  exact ⟨T,hTU,hTL,hPU,hSS⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_paired_circle_fields_at_regular_point
