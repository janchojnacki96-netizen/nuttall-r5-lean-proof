import Nuttall.DeficitIActualStoppedSquareCircleD7FieldsOfPhysicalCalendar
import Nuttall.DeficitID10ActualMomentSourceContinuationOfRadius

/-! Additive radius-parametric companions to the verified regular
circle path. Same native chart/collar/calendar, paired Airy damping,
physical raw row and physical source as in the first-order statements. -/

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog EndpointPositivity SzegoInfinity
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology ComplexConjugate Matrix

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 6500000 in
theorem actual_mellin_lensRow_continuousAt_regular_circle_of_radius
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L ρ M σ : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (region : Option Bool) (ell : ℂ) {w : ℂ}
    (hσ : σ=1 ∨ σ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    0 < ρ → PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → ‖w-cartPoint a (σ*b)‖=ρ → w∉range (physicalMomentPoint a b χ) →
    ContinuousAt (physicalMellinLensRow region q p a b u h R lam d ε χ c ell) w := by
  intro ε d Kmax U hρ DP HT HS hρb hCircle hOff
  let z₀ := cartPoint a (σ*b)
  have hχc := HS.graph.graph_cont
  have hL := HS.graph.left_end
  have hR := HS.graph.right_end
  have hχ (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  have hχl (y : ℝ) (hy : y∈Ioo (-b) b) : a≤χ y := (hχ y hy).le
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨hL,hR⟩
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl H
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hq₀ : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hq₀) hε
  have hda : (128:ℝ)≤d*a := HT.guarded_disk_margin.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [DP.a_nonneg,hρ]) hd.le)
  have hIm : w.im≠0 := by
    intro h
    have H := Complex.abs_im_le_norm (w-z₀)
    rw [Complex.sub_im,show z₀.im=σ*b from cartPoint_im _ _,h,zero_sub,abs_neg,
      show ‖w-z₀‖=ρ from hCircle] at H
    have h' : |σ*b|=b := by
      rw [abs_mul,abs_of_pos DP.b_pos]
      rcases hσ with hS|hS <;> simp [hS]
    rw [h'] at H
    exact (not_le_of_gt hρb) H
  have hwClear : (128:ℝ)<d*w.re := by
    have H := Complex.abs_re_le_norm (w-z₀)
    rw [Complex.sub_re,show z₀.re=a from cartPoint_re _ _,
      show ‖w-z₀‖=ρ from hCircle] at H
    have hRw : a/2-ρ≤w.re := by linarith only [(abs_le.mp H).1,DP.a_nonneg]
    exact HT.guarded_disk_margin.trans_le (mul_le_mul_of_nonneg_left hRw hd.le)
  let G (z : ℂ) := localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))
  let φ (z : ℂ) := phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let f (z : ℂ) := Complex.exp (weightLog d z)
  let Y (z : ℂ) := physicalHomogeneousY c a b χ q t d z
  let S (z : ℂ) := physicalYUSRow region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)
  let g (z : ℂ) := (q:ℂ)*(G z-ell/2)
  let α (z : ℂ) := physicalSLensCoefficient region q (f z) (φ z)
  obtain ⟨hGa,hφa⟩ := actual_curvedG_and_phase_analytic_nonreal_off_cut
    (h:=h) (R:=R) (lam:=lam) (ε:=ε) DP.b_pos DP.u_pos hχc hL hR hχ hCut hIm
  have hGc : ContinuousAt G w := hGa.continuousAt
  have hφ : ContinuousAt φ w := hφa.continuousAt
  have hf : ContinuousAt f w := (weightLog_hasDerivAt hd hwClear.le).continuousAt.cexp
  have hfi : ContinuousAt (fun z => (f z)⁻¹) w := hf.inv₀ (Complex.exp_ne_zero _)
  have hEp : ContinuousAt (fun z => Complex.exp (g z)) w := by unfold g; fun_prop
  have hEm : ContinuousAt (fun z => Complex.exp (-g z)) w := by unfold g; fun_prop
  have hPhaseExp : ContinuousAt (fun z => Complex.exp (-((q:ℂ)*φ z))) w := by fun_prop
  have hα : ContinuousAt α w := by
    cases region with
    | none => exact continuousAt_const
    | some v =>
      cases v
      · exact hfi.mul hPhaseExp
      · exact (hfi.mul hPhaseExp).neg
  have hNum := actualMellin_rawDensity_eq_physicalDensity hq t hX c hχl hda
  have hInt : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) := by
    rw [hNum]
    simpa only [pow_zero,one_mul] using
      physicalMellin_weightedSource_integrable_of_tube_of_radius hq t hX c hρ.le HT HS 0
  have hY₁ : ContinuousAt (fun z => Y z 0) w := by
    simpa only [Y,physicalHomogeneousY_first] using (kernelPolynomial c).continuous.continuousAt
  have hY₂ : ContinuousAt (fun z => Y z 1) w :=
    (physicalY2_hasDerivAt_off_actual_source c DP.b_pos hχc hEnds hOff hInt).continuousAt
  have hComp₁ : (fun z => S z 0) =
      (fun z => Y z 0*Complex.exp (-g z)+(Y z 1*Complex.exp (g z))*α z) := by
    funext z
    exact (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).1
  have hComp₂ : (fun z => S z 1) = (fun z => Y z 1*Complex.exp (g z)) := by
    funext z
    exact (physicalYUSRow_entries region q ell (G z) (f z) (φ z) (Y z 0) (Y z 1)).2
  have hS : ContinuousAt S w := by
    apply continuousAt_pi.2
    intro i
    fin_cases i
    · change ContinuousAt (fun z => S z 0) w
      rw [hComp₁]
      exact (hY₁.mul hEm).add ((hY₂.mul hEp).mul hα)
    · change ContinuousAt (fun z => S z 1) w
      rw [hComp₂]
      exact hY₂.mul hEp
  have hSame : physicalMellinLensRow region q p a b u h R lam d ε χ c ell=S := by
    funext z
    exact actualMellin_lensRow_eq_rawYUSRow hq t hX c hχl hda region ell z
  rwa [hSame]

set_option maxHeartbeats 6500000 in
theorem actual_mellin_selected_S_radial_sides_of_radius
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L ρ M σ dlo dhi : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ) (ell : ℂ) (tipUpper : Bool)
    (hSign : σ=(if tipUpper then 1 else -1))
    (Q : Scales) {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (σ*b)) Lc Q.R Q.S dlo dhi Q.K)
    (DC : Chart Q (cartPoint a (σ*b)) chart F₁ F₂ D.Z D.Z₁ σ)
    (hU : Q.U=(10/9:ℝ)*dhi) (hdhi : 0<dhi) (hC₁ : 2*dhi≤Q.C₁)
    (hAxis : ∀ r∈Icc 0 Q.S, D.Z (-(r:ℂ))∈curvedCut b χ)
    (rExit : Bool→ℝ)
    (hOffExit : ∀ j, w ≠ D.Z (lensRay j (rExit j))) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let A := cartPoint a (σ*b)
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let region (z : ℂ) := endpointCircleLensRegion tipUpper (chart z)
    let S (r : Option Bool) := physicalMellinLensRow r q p a b u h R lam d ε χ c ell
    let row := fun z : ℂ => S (region z) z
    0 < ρ → PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → ρ<Q.R → Q.C₁*ρ≤Q.S → ‖w-A‖=ρ →
    w∉range (physicalMomentPoint a b χ) →
    (∀ j, rExit j∈Icc 0 (Q.C₁*ρ) ∧ ‖D.Z (lensRay j (rExit j))-A‖=ρ) →
    (row =ᶠ[𝓝 w] S (region w)) ∧ ContinuousAt row w ∧
      Tendsto row (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 (S (region w) w)) ∧
      Tendsto row (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 (S (region w) w)) := by
  intro ε d A Kmax U region S row hρ DP HT HS hρb hρR hCutρ hCircle hOff hExit
  have hσ : σ=1 ∨ σ= -1 := by
    cases tipUpper with
    | false => exact Or.inr (by simpa using hSign)
    | true => exact Or.inl (by simpa using hSign)
  have hCut : w∉curvedCut b χ := by
    intro H
    apply hOff
    rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl H
  have hGerm := actual_regular_circle_local_lens_germ tipUpper D DC hU hdhi hC₁ hρ hρR hCutρ
    hCircle hAxis hCut rExit hExit hOffExit
  have hEq : row =ᶠ[𝓝 w] S (region w) := by
    filter_upwards [hGerm] with z hz
    change S (region z) z=S (region w) z
    rw [show region z=region w from hz.2.2.2.2]
  have hFixed : ContinuousAt (S (region w)) w :=
    actual_mellin_lensRow_continuousAt_regular_circle_of_radius hq hq₁ t hX c (region w) ell hσ
      hρ DP HT HS hρb hCircle hOff
  have hRow : ContinuousAt row w := hFixed.congr hEq.symm
  exact ⟨hEq,hRow,hRow.continuousWithinAt,hRow.continuousWithinAt⟩

set_option maxHeartbeats 6500000 in
theorem actual_stopped_H_paired_circle_fields_at_regular_point_of_radius
    {C E Xr δ Lcap ρ M : ℝ} (hE : 0≤E)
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
    0 < ρ → PhaseData a b u h R lam ε →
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
  intro a b u h R lam ε d ell Kmax G K κ w PU S hρ DP hda HT HS hρb hρR hρS hCutρ hρ₁ hSmall
    hv hw hvOff hwOff hExit hvExit hwExit hOld hNew hPhase
  have hεp : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) hεp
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
    (actual_mellin_selected_S_radial_sides_of_radius hq hq₁ τ hX c ell tip rfl Q (D tip) (DC tip)
      (hU tip) (hdhi tip) (hC₁ tip) (hAxis tip) (rExit tip) hvExit
      hρ DP hHT hHS hρb hρR' hCutρ hv hvOff (hExit tip)).2.1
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

set_option maxHeartbeats 6500000 in
theorem actual_stopped_square_circle_D7_fields_of_same_physical_calendar_of_radius
    {CBox EBox Xr δ Lcap ρ MTube : ℝ} (hE : 0≤EBox)
    (hXR : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor CBox EBox Xr)
    (p₇ : PhaseParameterVector) (hp : p₇∈saddleParamDomain CBox EBox)
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    (hC : CBox=9/4-2*Real.log 2)
    (hε : p₇ 6=(mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹)
    {χ : ℝ→ℝ} (hχ : χ=closedZeroCoordinate (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) (p₇ 6) Xr)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ L : Bool→ℂ→ℂ) {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, F tip z=L tip (z-(E tip).chart.tip))
    (hZ : ∀ tip, (D tip).Z=(E tip).chart.Z)
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint (p₇ 0) ((if tip then 1 else -1)*(p₇ 1)))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hU : ∀ tip, Q.U=(10/9:ℝ)*dhi tip) (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤Q.C₁)
    (hAxis : ∀ tip r, r∈Icc 0 Q.S → (D tip).Z (-(r:ℂ))∈curvedCut (p₇ 1) χ)
    (hGerm : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    (hM : 1<MTube) (hL : 0≤Lcap)
    (hEven : ∀ y∈Icc (-(p₇ 1)) (p₇ 1), χ (-y)=χ y)
    (hEnds : χ (-(p₇ 1))=(p₇ 0) ∧ χ (p₇ 1)=(p₇ 0))
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M)
    (Y : Set ℝ) (hRay : ∀ tip, ((E tip).outRay 0).im∈Y)
    (hCross : ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M RR)) j).closedSource →
      (z∈curvedCut (p₇ 1) χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Y)
    :
    let a := p₇ 0
    let b := p₇ 1
    let u := p₇ 2
    let h := p₇ 3
    let R := p₇ 4
    let lam := p₇ 5
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let Kmax := Xr+endpointRMax CBox
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax CBox))
    let κ := exteriorRayDecayCoeff (endpointUMin CBox) (2*endpointRMax CBox)
      (endpointBMin CBox EBox) (endpointRMax CBox)/(Q.U*Q.V)^(3/2:ℝ)
    let rExit := fun (tip side : Bool) => ((E tip).collar side).start
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true)
      (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z))
    PhaseData a b u h R lam ε →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      G χ (deriv χ) (weightLog d) (physicalCutTube (curvedCut b χ) (MTube*ρ))
      (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → Q.C₁*ρ<Q.S → 2*ρ≤1 →
    Q.K*(2*ρ)≤Q.V⁻¹/8 →
    (∀ tip, (E tip).ρ=ρ) →
    (∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      phaseWithRoot a u h R lam ε ((D true).Z l) (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∀ tip (v : ℂ), ‖v-(E tip).chart.tip‖=ρ →
      v.im∉Y → v∉range (physicalMomentPoint a b χ) →
      let w := if tip then v else conj v
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        q p a b u h R lam d ε χ c ell z
      ∃ T : D7CircleTrace (q:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G),
        d7CircleUpper T=PU w ∧ T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) ∧
        ContinuousAt PU w ∧ ContinuousAt S v := by
  intro a b u h R lam ε d ell Kmax G K κ rExit PU DP hClear HT HS
    hρb hR hS hCut hρ₁ hSmall hRad hStop hPhase tip v hv hy hOff w S
  have hρ : 0<ρ := by rw [←hRad true]; exact (E true).ρ_pos
  have hExit (e j : Bool) : rExit e j∈Icc 0 (Q.C₁*ρ) ∧
      ‖(D e).Z (lensRay j (rExit e j))-(E e).chart.tip‖=ρ := by
    let right := endpointLensUpper e j
    have he : endpointLensUpper e right=j := by
      cases e <;> cases j <;> rfl
    obtain ⟨h₀,h₁,h₂⟩ := actual_endpoint_profile_native_entrance E Q e right
      (hRad e) (hZ e) (hStop e (endpointLensUpper e right))
    exact ⟨⟨by simpa only [rExit,he] using h₀,by simpa only [rExit,he] using h₁⟩,
      by simpa only [rExit,he] using h₂⟩
  have hTA (e : Bool) : (E e).chart.tip=cartPoint a (if e then b else -b) := by
    rw [hTip]
    cases e <;> simp [a,b]
  have hA : (E false).chart.tip=conj (E true).chart.tip := by
    rw [hTA false,hTA true]
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im,Complex.conj_re,Complex.conj_im]
  have hSphere : ‖v-(E tip).chart.tip‖=(E tip).ρ := hv.trans (hRad tip).symm
  have hNative : ∃ j, v∈((CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents E M RR)) j).closedSource := by
    have hm : v∈⋃ j, ((E tip).analyticSource j).closedSource := by
      rw [(E tip).closedCarrier_eq]
      exact Or.inl (Or.inl hSphere)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    have hp : v∈⋃ k, (d8StoppedContourSource E M k).closedSource :=
      mem_iUnion_of_mem (Sum.inl (tip,j)) hj
    rw [← CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M RR)] at hp
    exact mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := hNative
  obtain ⟨hw,hvI,hwI,hSlit,hOld,hplus,hminus⟩ :=
    actual_regular_native_circle_D7_sector_admission E Q F F₁ F₂ L D DC hF
      hRad hρ hA hR hS hCut hdhi hC₁ hGerm hAxis M RR Y hCross tip j hj hy hv
  have hvK : v∉curvedCut b χ := by
    intro hk
    exact hOff ((physicalMomentPoint_range_eq hEnds).symm ▸ Or.inl hk)
  obtain ⟨hwK,hNew⟩ :=
    actual_regular_circle_reflected_K_and_ray_clearance E hTA hOut hRad hEven Y hRay tip hy hvK
  have hvO := actual_regular_circle_off_actual_oblique_exits (D tip) (rExit tip) hvI (hExit tip)
  have hwO := actual_regular_circle_off_actual_oblique_exits (D true) (rExit true) hwI (hExit true)
  let DS (e : Bool) : PhysicalEndpointInverseCertificate
      (cartPoint a ((if e then 1 else -1)*b)) (L e) Q.R Q.S (dlo e) (dhi e) Q.K := hTip e ▸ D e
  have hTransport {A B : ℂ} {F₀ G₁ G₂ L₀ : ℂ→ℂ} {lo hi σ : ℝ}
      (e : A=B) (D₀ : PhysicalEndpointInverseCertificate A L₀ Q.R Q.S lo hi Q.K)
      (C₀ : Chart Q A F₀ G₁ G₂ D₀.Z D₀.Z₁ σ) :
      let D₁ : PhysicalEndpointInverseCertificate B L₀ Q.R Q.S lo hi Q.K := e ▸ D₀
      D₁.Z=D₀.Z ∧ Chart Q B F₀ G₁ G₂ D₁.Z D₁.Z₁ σ := by
    subst B
    exact ⟨rfl,C₀⟩
  have hDZ (e) : (DS e).Z=(D e).Z := (hTransport (hTip e) (D e) (DC e)).1
  have hDC (e) : Chart Q (cartPoint a ((if e then 1 else -1)*b))
      (F e) (F₁ e) (F₂ e) (DS e).Z (DS e).Z₁ (if e then 1 else -1) :=
    (hTransport (hTip e) (D e) (DC e)).2
  exact actual_stopped_H_paired_circle_fields_at_regular_point_of_radius hE hXR p₇ hp hq hq₁ τ hX c hC hε hχ
    Q F F₁ F₂ L DS hDC hU hdhi hC₁ (fun e r hr => by rw [hDZ]; exact hAxis e r hr)
    rExit hM hL tip hρ DP hClear HT HS hρb hR hS hCut.le hρ₁ hSmall
    (by rw [←hTip]; exact hv)
    (by
      change ‖w-cartPoint a b‖=ρ
      have hUpper : (E true).chart.tip=cartPoint a b := hTA true
      rw [←hUpper]
      exact hw)
    hOff hwK (fun e k => by rw [hDZ,←hTip]; exact hExit e k)
    (by simpa only [hDZ] using hvO) (by simpa only [hDZ] using hwO)
    hOld hNew (by simpa only [hDZ] using hPhase)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_lensRow_continuousAt_regular_circle_of_radius
#print axioms Nuttall.DeficitI.actual_mellin_selected_S_radial_sides_of_radius
#print axioms Nuttall.DeficitI.actual_stopped_H_paired_circle_fields_at_regular_point_of_radius
#print axioms Nuttall.DeficitI.actual_stopped_square_circle_D7_fields_of_same_physical_calendar_of_radius
