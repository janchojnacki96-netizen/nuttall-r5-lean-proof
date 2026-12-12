import Nuttall.DeficitIMellinActualCircleOrdinaryHBankLp
import Nuttall.DeficitIMellinActualCircleSRegularAngles
import Nuttall.DeficitIMellinActualD8CircleY2Bound
import Nuttall.DeficitIAiryActualD7RegularAngles
import Nuttall.DeficitIAiryActualUpperCutFinite

/-! Both ordinary H banks on actual D8 circles are square
integrable for the same physical parameter packet and coefficient
row. No a.e. trace, uniform source amplitude, or finite exceptional
set is assumed. The conclusion is not nontangential convergence. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds Nuttall.DeficitI.RightStripGlobalGraphRegular
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
/-- One physical contact radius works for both ordinary circle
banks, with given same-chart analytic/phase data and the verified
D7 budget. At the canonical logarithmic radius, the actual source
density is integrable by the existing tube theorem. The actual
B compact Y₂ bound and the genuine finite P/S domains discharge
the last ordinary L² premises without an auxiliary row. -/
theorem exists_actual_mellin_D8_circle_ordinary_H_bank_memLp_of_local_continuity (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (c : Fin k→ℂ) (ell : ℂ)
      {δ L M dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (lower : Bool),
      let a := p 0
      let b := p 1
      let u := p 2
      let h := p 3
      let R := p 4
      let lam := p 5
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hx)⁻¹
      let d := 4*(n:ℝ)*ε
      let ρ := 1/(Real.log (n:ℝ))^2
      let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
      let A := exteriorPhaseRayPoint a b 1 0
      let G := physicalSzegoValueCap δ Kmax
      let K := 2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C))
      let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
        (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
      let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
      let chart := if lower then chartLower else chartUpper
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := if lower then lowerParametrixReflection PU else PU
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
        n k a b u h R lam d ε χ c ell z
      let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
      p 6=ε → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
      Q.U=(10/9:ℝ)*dhi → 0<dhi → 2*dhi≤Q.C₁ → Q.C₁*ρ≤Q.S →
      Q.K*(2*ρ)≤Q.V⁻¹/8 → 0≤L → 1<M →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
      ∀ (DU : PhysicalEndpointInverseCertificate A LcU Q.R Q.S dlo dhi Q.K)
        (_DCU : Chart Q A chartUpper F₁U F₂U DU.Z DU.Z₁ 1)
        (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LcL Q.R Q.S dlo dhi Q.K)
        (_DCL : Chart Q (cartPoint a (-b)) chartLower F₁L F₂L DL.Z DL.Z₁ (-1)),
        (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
        (∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ r∈Icc 0 Q.S, DL.Z (-(r:ℂ))∈curvedCut b χ) →
        MemLp (fun θ : ℝ => S (γ θ) ᵥ* (P (γ θ))⁻¹) 2 μ ∧
          MemLp (fun θ : ℝ => S (γ θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ θ)) 2 μ := by
  classical
  obtain ⟨ηC,hηC,hC⟩ := exists_actual_d7_upper_cut_finite C E hE
  obtain ⟨ηS,hηS,hSrc⟩ := exists_actual_original_source_circle_finite_angles C E hE
  refine ⟨min ηC ηS,lt_min hηC hηS,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q lower a b u h R lam ε d ρ Kmax A G K κ φ γ chart PU P S μ
    hPε hρη hρb hρR hρS hρ₁ hU hdhi hC₁ hCutρ hSmall hL hM HT HS B
    DU DCU DL DCL hBranch hAxisU hAxisL
  let turn := Ico (0:ℝ) (2*Real.pi)
  let source := range (physicalMomentPoint a b χ)
  have hnR : (1:ℝ)<n := by exact_mod_cast hn₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hnR))
  have hR' : ρ<Q.R := by linarith only [hρ,hρR]
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hn hx).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (zero_lt_one.trans hnR)) hε
  have hda : 128≤d*a := by
    have H := HT.guarded_disk_margin
    nlinarith only [H,mul_nonneg hd.le hρ.le]
  obtain ⟨PD,haMax,_,_⟩ := saddleParamDomain_inputs hE hp
  have hu : 0<u := PD.u_pos
  have hPD : PhaseData a b u h R lam ε := by rw [←hPε]; exact PD
  have haX : a<Xr := by linarith only [haMax,hX.1,endpointRMax_pos C]
  have hAna (y : ℝ) (hy : y∈Ioo (-b) b) : AnalyticAt ℝ χ y := by
    rw [hχ]
    exact closedZeroCoordinate_analyticAt PD haX (hX.2 p hp) hy
  have hCont : ContinuousOn χ (Icc (-b) b) := HS.graph.graph_cont
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hEven (y : ℝ) (hy : y∈Ioo (-b) b) : χ (-y)=χ y := by
    rw [hχ]
    exact closedZeroCoordinate_even_height hE hX hp y (Ioo_subset_Icc_self hy)
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a≤χ y :=
    (HS.graph.graph_value y hy).1.le
  have hSecond (y : ℝ) (hy : y∈Ioo (-b) b) :
      HasDerivAt (deriv χ) (deriv (deriv χ) y) y :=
    (hAna y hy).deriv.differentiableAt.hasDerivAt
  have hDen : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight n d ε)) := by
    have H := physicalMellin_weightedSource_integrable_of_tube hn t hx c HT HS 0
    simpa only [pow_zero,one_mul] using H
  obtain ⟨B₂,hB₂⟩ := actual_mellinY₂_bounded_on_D8_circle_off_source_of_local_continuity hn c t hx lower
    hρ hρb hM hCont hEnds hEven hRight HS.graph.graph_deriv HS.graph.graph_deriv_cont
    hSecond HT rfl hda hDen
  have hCircleEq :
      cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ=γ := by
    funext θ
    cases lower <;> rfl
  have hSource : (turn ∩ γ ⁻¹' source).Finite := by
    rw [←hCircleEq]
    have H := hSrc p Xr hp hX (!lower) ρ hρ (hρη.trans (min_le_right _ _))
    change (turn ∩ (cauchyCirclePoint (d8CircleCenter a b (!lower)) (d8CircleRadial (!lower)) ρ) ⁻¹'
      range (physicalMomentPoint a b χ)).Finite
    rw [hχ]
    exact H
  have hCut := hC p Xr χ hp hX hχ ρ hρ (hρη.trans (min_le_left _ _))
  have hCenter : A=cartPoint a b := by simp [A,exteriorPhaseRayPoint,cartPoint,mul_comm]
  let φp := fun z : ℂ => phaseWithRoot a u h R lam (p 6) z (curvedRoot a b χ z)
  have hBranchp : ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φp (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ) := by
    intro l hl
    simpa only [φp,hPε] using hBranch l hl
  have hεp : 0<p 6 := hPε.symm ▸ hε
  obtain ⟨badP,hBP,hRegP⟩ := actual_d7_circle_regular_angles Q n hn hE hX hp hχ hd hda
    DU DCU HT HS hL hρ hρb.le hρR hρS hU hρ₁ hεp hM hdhi hC₁ hCutρ hSmall hCut lower
    hBranchp hAxisU
  have hChooseS {σ : ℝ} {Lc F F₁ F₂ : ℂ→ℂ} {A' : ℂ}
      (tip : Bool) (hσ : σ=(if tip then 1 else -1)) (hA' : A'=cartPoint a (σ*b))
      (DT : PhysicalEndpointInverseCertificate A' Lc Q.R Q.S dlo dhi Q.K)
      (DCT : Chart Q A' F F₁ F₂ DT.Z DT.Z₁ σ)
      (hAxis : ∀ r∈Icc 0 Q.S, DT.Z (-(r:ℂ))∈curvedCut b χ)
      (hΓ : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ=γ)
      (hSdef : (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)=S) :
      ∃ badS : Set ℝ, badS.Finite ∧ ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    subst A'
    have hSrc' :
        (turn ∩ (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ) ⁻¹' source).Finite := by
      rw [hΓ]
      exact hSource
    obtain ⟨bs,hbs,hLocal⟩ := actual_mellin_circle_S_finite_regular_angles
      hn hn₁ t hx c ell tip hσ Q DT DCT hU hdhi hC₁ hAxis hPD HT HS hρb hR' hCutρ hSrc'
    refine ⟨bs,hbs,fun θ hθ => ?_⟩
    have H := hLocal θ hθ
    change cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ∉source ∧
      ContinuousAt (fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F z))
        n k a b u h R lam d ε χ c ell z)
        (cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ) at H
    have hAt : cauchyCirclePoint (d8CircleCenter a b tip) (d8CircleRadial tip) ρ θ=γ θ :=
      congrFun hΓ θ
    rw [hAt,hSdef] at H
    exact H
  have hST : ∃ badS : Set ℝ, badS.Finite ∧
      ∀ θ∈turn \ badS, γ θ∉source ∧ ContinuousAt S (γ θ) := by
    cases lower
    · have hA' : A=cartPoint a ((1:ℝ)*b) := by simpa only [one_mul] using hCenter
      exact hChooseS true rfl hA' DU DCU hAxisU hCircleEq rfl
    · have hA' : cartPoint a (-b)=cartPoint a ((-1:ℝ)*b) := by rw [neg_one_mul]
      exact hChooseS false rfl hA' DL DCL hAxisL hCircleEq rfl
  obtain ⟨badS,hBS,hRegS⟩ := hST
  have hPoint (θ : ℝ) (hθ : θ∈turn \ (badP ∪ badS)) :
      θ∈turn \ badP ∧ θ∈turn \ badS :=
    ⟨⟨hθ.1,fun hb => hθ.2 (Or.inl hb)⟩,⟨hθ.1,fun hb => hθ.2 (Or.inr hb)⟩⟩
  refine actual_mellin_circle_ordinary_H_bank_memLp (B₂:=B₂)
    hn t hx (chartUpper:=chartUpper) (chartLower:=chartLower) c ell hRight hu hρ hρb hM
      lower (badP ∪ badS) (hBP.union hBS) hda HT HS B ?_ ?_
  · intro θ hθ v w
    have HSθ := (hRegS θ (hPoint θ hθ).2).2
    have H := hRegP θ (hPoint θ hθ).1
    rw [hPε] at H
    obtain ⟨hOff,hPU,T,hNu,hNl,hUp,hLow⟩ := H
    exact ⟨hOff,HSθ,hPU,T,hNu,hNl,hUp,hLow⟩
  · intro θ hθ
    exact hB₂ θ (hRegS θ (hPoint θ hθ).2).1

/-- Compatibility: the circle source uses only the literal cut continuity. -/
theorem exists_actual_mellin_D8_circle_ordinary_H_bank_memLp (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (hχm : Measurable χ) (c : Fin k→ℂ) (ell : ℂ)
      {δ L M dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (lower : Bool),
      let a := p 0
      let b := p 1
      let u := p 2
      let h := p 3
      let R := p 4
      let lam := p 5
      let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hx)⁻¹
      let d := 4*(n:ℝ)*ε
      let ρ := 1/(Real.log (n:ℝ))^2
      let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
      let A := exteriorPhaseRayPoint a b 1 0
      let G := physicalSzegoValueCap δ Kmax
      let K := 2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C))
      let κ := exteriorRayDecayCoeff (endpointUMin C) (2*endpointRMax C)
        (endpointBMin C E) (endpointRMax C)/(Q.U*Q.V)^(3/2:ℝ)
      let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
      let γ := if lower then cauchyD8LowerCircle a b ρ else cauchyD8UpperCircle a b ρ
      let chart := if lower then chartLower else chartUpper
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := if lower then lowerParametrixReflection PU else PU
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion (!lower) (chart z))
        n k a b u h R lam d ε χ c ell z
      let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
      p 6=ε → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
      Q.U=(10/9:ℝ)*dhi → 0<dhi → 2*dhi≤Q.C₁ → Q.C₁*ρ≤Q.S →
      Q.K*(2*ρ)≤Q.V⁻¹/8 → 0≤L → 1<M →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
        (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
        (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G) →
      ∀ (DU : PhysicalEndpointInverseCertificate A LcU Q.R Q.S dlo dhi Q.K)
        (_DCU : Chart Q A chartUpper F₁U F₂U DU.Z DU.Z₁ 1)
        (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) LcL Q.R Q.S dlo dhi Q.K)
        (_DCL : Chart Q (cartPoint a (-b)) chartLower F₁L F₂L DL.Z DL.Z₁ (-1)),
        (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ (DU.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
        (∀ r∈Icc 0 Q.S, DU.Z (-(r:ℂ))∈curvedCut b χ) →
        (∀ r∈Icc 0 Q.S, DL.Z (-(r:ℂ))∈curvedCut b χ) →
        MemLp (fun θ : ℝ => S (γ θ) ᵥ* (P (γ θ))⁻¹) 2 μ ∧
          MemLp (fun θ : ℝ => S (γ θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ θ)) 2 μ := by
  obtain ⟨η,hη,H⟩ := exists_actual_mellin_D8_circle_ordinary_H_bank_memLp_of_local_continuity C E hE
  refine ⟨η,hη,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ hχm c ell δ L M dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q lower
  exact @H n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q lower

end

#print axioms Nuttall.DeficitI.exists_actual_mellin_D8_circle_ordinary_H_bank_memLp
#print axioms Nuttall.DeficitI.exists_actual_mellin_D8_circle_ordinary_H_bank_memLp_of_local_continuity

end Nuttall.DeficitI
