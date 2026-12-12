import Nuttall.DeficitIAiryActualNativeCircleHFamily
import Nuttall.DeficitIMellinActualD8CircleOrdinaryHBankLp

/-! Both circle inputs of the stopped boundary construction, on a
single true chart, coefficient vector, and actual angular measure.
The analytic ordinary normal limits and the L² theorem keep the
same rows; only the smaller of their two uniform radii is chosen. -/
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
open scoped Topology Matrix Matrix.Norms.Operator ComplexConjugate ENNReal

noncomputable section

set_option autoImplicit false


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4800000 in
theorem exists_actual_d10_circle_boundary_fields_of_same_physical_data (C E : ℝ) (hE : 0≤E) :
    ∃ η>0, ∀ {n k : ℕ} (hn : 0<n) (hn₁ : 1<n)
      (t : ℝ) (hx : 0<Real.pi*Real.exp (4*t))
      (p : PhaseParameterVector) (hp : p∈saddleParamDomain C E)
      (Xr : ℝ) (hX : RightAnchor C E Xr)
      {χ : ℝ→ℝ}
      (hχ : χ=closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) Xr)
      (c : Fin k→ℂ) (ell : ℂ)
      {δ L M dlo dhi : ℝ} {chartUpper chartLower LcU LcL F₁U F₂U F₁L F₂L : ℂ→ℂ}
      (Q : Scales) (frames : Bool → CauchyLensEndpointAssemblyData) (circle : Bool → ℝ),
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
      let γ := fun (tip : Bool) (θ : ℝ) =>
        if tip then cauchyD8UpperCircle a b ρ θ else cauchyD8LowerCircle a b ρ θ
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) chartUpper φ
      let P := fun tip : Bool => if tip then PU else lowerParametrixReflection PU
      let chart := fun tip : Bool => if tip then chartUpper else chartLower
      let S := fun (tip : Bool) (z : ℂ) => physicalMellinLensRow (endpointCircleLensRegion tip (chart tip z))
        n k a b u h R lam d ε χ c ell z
      let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
      let HC := fun (tip : Bool) (z : ℂ) =>
        if ‖z-(frames tip).chart.tip‖<ρ then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (N z)⁻¹
      let bank := fun (tip : Bool) (τ : ℝ) (z : ℂ) =>
        if circle tip*τ=1 then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (N z)⁻¹
      let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
      (∀ tip, (frames tip).chart.tip=d8CircleCenter a b tip) →
      (∀ tip, (frames tip).o=d8CircleRadial tip) → (∀ tip, (frames tip).ρ=ρ) →
      (∀ tip, circle tip=1 ∨ circle tip= -1) → p 6=ε → ρ≤η → ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → 2*ρ≤1 →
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
        (∀ tip (i : Fin 24), ∀ᵐ s ∂volume.restrict ((frames tip).support (.inl i)),
          (∀ τ : ℝ, τ=1 ∨ τ= -1 →
            Tendsto (fun r : ℝ => HC tip ((frames tip).point (.inl i) s+
              ((((circle tip*τ)*r:ℝ):ℂ)*Complex.I)*(frames tip).velocity (.inl i) s))
              (𝓝[>] (0:ℝ)) (𝓝 (bank tip τ ((frames tip).point (.inl i) s)))) ∧
          bank tip 1 ((frames tip).point (.inl i) s)=bank tip (-1) ((frames tip).point (.inl i) s) ᵥ*
            (actualD7CircleDelta (n:ℝ) ρ a b d χ chartUpper φ (!tip) (decide (circle tip=1))
              ((frames tip).point (.inl i) s)+1)) ∧
        (∀ tip, MemLp (fun θ : ℝ => S tip (γ tip θ) ᵥ* (P tip (γ tip θ))⁻¹) 2 μ ∧
          MemLp (fun θ : ℝ => S tip (γ tip θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ tip θ)) 2 μ) := by
  classical
  obtain ⟨ηN,hηN,HN⟩ := exists_actual_d7_native_circle_family_normal_ae C E hE
  obtain ⟨ηL,hηL,HL⟩ := exists_actual_mellin_D8_circle_ordinary_H_bank_memLp_of_local_continuity C E hE
  refine ⟨min ηN ηL,lt_min hηN hηL,?_⟩
  intro n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
    LcU LcL F₁U F₂U F₁L F₂L Q frames circle a b u h R lam ε d ρ Kmax A G K κ φ
    γ PU P chart S N HC bank μ hTip hOut hRadius hOri hPε hη hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall
    hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
  have hNρ : ρ≤ηN := hη.trans (min_le_left _ _)
  have hLρ : ρ≤ηL := hη.trans (min_le_right _ _)
  have hCenter (tip : Bool) : (frames tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_⟩
  · intro tip i
    cases tip
    · have h := @HN n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
        LcU LcL F₁U F₂U F₁L F₂L Q true (frames false) (circle false)
        (hTip false) (hOut false) (hRadius false) (hOri false) hPε hNρ
        hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL i
      filter_upwards [h] with s hs
      simpa only [HC,bank,P,S,chart,PU,N,hCenter,Bool.false_eq_true,if_false,if_true,Bool.not_false, Bool.not_true]
        using hs.2.2
    · have h := @HN n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
        LcU LcL F₁U F₂U F₁L F₂L Q false (frames true) (circle true)
        (hTip true) (hOut true) (hRadius true) (hOri true) hPε hNρ
        hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL i
      filter_upwards [h] with s hs
      simpa only [HC,bank,P,S,chart,PU,N,hCenter,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true]
        using hs.2.2
  · intro tip
    cases tip
    · have h := @HL n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
        LcU LcL F₁U F₂U F₁L F₂L Q true hPε hLρ hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall
        hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
      simpa only [S,P,chart,PU,γ,μ,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] using h
    · have h := @HL n k hn hn₁ t hx p hp Xr hX χ hχ c ell δ L M dlo dhi chartUpper chartLower
        LcU LcL F₁U F₂U F₁L F₂L Q false hPε hLρ hρb hρR hρS hρ₁ hU hdhi hC₁ hCut hSmall
        hL hM HT HS B DU DCU DL DCL hBranch hAxisU hAxisL
      simpa only [S,P,chart,PU,γ,μ,Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] using h

end

#print axioms Nuttall.DeficitI.exists_actual_d10_circle_boundary_fields_of_same_physical_data

end Nuttall.DeficitI
