import Nuttall.DeficitIActualStoppedHUniformNonrealHorizontalSection
import Nuttall.DeficitIActualStoppedHTipHalfPowerOfPhysicalYCap
import Nuttall.DeficitIPhysicalHomogeneousYClosedZeroTipCap

namespace Nuttall.DeficitI
open Complex Set Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensHorizontalOverlap
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- The two domination inputs of the actual square-calendar cap packet.
The off-tip compact-section theorem is unpacked without changing its
section or collar. The tip theorem receives the bounded original
homogeneous Y on the same closed-zero cut, not a new bound on H and
not a different row or phase. -/
theorem actual_stopped_H_calendar_bounds_from_closedZero_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M Lcap C₀ E₀ : ℝ} {χ χ₂ : ℝ→ℝ}
    {P : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP : P∈saddleParamDomain C₀ E₀) (haP : a=P 0) (hbP : b=P 1)
    (hχ : χ=closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) Xr)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z (Z₁ t) (sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ) (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))<M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hδ : 0<δ) (hL : 0≤Lcap) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (j : Fin 2) (l r y s : ℝ), y≠0 → 0<s →
      ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
        s≤‖cartPoint x y-(E false).chart.tip‖ →
        s≤‖cartPoint x y-(E true).chart.tip‖ →
        ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
        ‖(H (cartPoint x t)).ofLp j‖≤D₀) ∧
    (∀ tip : Bool, ∃ r>0, ∃ K≥0, ∀ w∈ball (E tip).chart.tip r,
      w∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖≤K*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) := by
  intro ε d H g HT HS hClear hInt hMid
  have hb : 0<b := hρ.1.trans hρb
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  constructor
  · intro j l r y s hy hs
    obtain ⟨D₀,hD,e,he,hB⟩ := actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips_of_local_continuity
      E Q F F₁ F₂ Z₁ (u:=u) (h:=h) (R:=R) (lam:=lam) (w:=(0:ℂ)) hq τ hX c C hTip hRadius hOut
      hρ hρb hSmall hu hρR hρS hM hPad hWidth hOrder hAxis  HS.graph.graph_cont
      hEnds hRight hEven hDeriv hDerivCont hSecond HT HS hL ell j l r y s hy hs hMid rfl hInt
    exact ⟨D₀,hD,e,he,fun x hx hL' hR' => hB x ⟨hx,hL',hR'⟩⟩
  · intro tip
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
    have hBox : 0<Q.R :=
      (mul_pos Q.V_pos (Q.t₀_pos.trans Q.t₀_lt_t₁)).trans Q.physical_clearance
    have hP₀ : (128:ℝ)≤128 := le_rfl
    have hBudget : physicalCorrectionBudget 128≤1 :=
      (physicalCorrectionBudget_le_div hP₀).trans (by norm_num)
    have hCU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true)
        (E true).chart.Z (Z₁ true) (sideSign true) := by
      simpa only [hTip,if_true] using C true
    have hdA : 1<d*(P 0) := by
      rw [←haP]
      linarith only [hClear]
    obtain ⟨rY,hrY,B₁,B₂,_,_,hY⟩ := physicalHomogeneousY_closedZero_tip_common_cap
      hE₀ hAnchor hP c q τ hd hdA tip (by simpa only [haP,hbP,hχ] using hInt)
    have hY' : ∀ w∈ball (cartPoint a (if tip then b else -b)) rY,
        w∉range (physicalMomentPoint a b χ) →
        ‖physicalHomogeneousY c a b χ q τ d w 0‖≤B₁ ∧
        ‖physicalHomogeneousY c a b χ q τ d w 1‖≤B₂ := by
      simpa only [haP,hbP,hχ] using hY
    obtain ⟨r,hr,K,hK,hB⟩ := actual_stopped_H_tip_halfPower_of_physical_Y_cap
      E Q F (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c ell tip
      hb hu hρ.1 hρb.le hTip hRadius hEnds hEven (fun y hy => (hRight y hy).le)
      hCU hBox hδ hL hP₀ hBudget hrY HT HS hd hClear hY'
    refine ⟨r,hr,K,hK,?_⟩
    intro w hw hOff
    rw [hTip tip] at hw ⊢
    exact hB w hw hOff

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_calendar_bounds_from_closedZero
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M Lcap C₀ E₀ : ℝ} {χ χ₂ : ℝ→ℝ}
    {P : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP : P∈saddleParamDomain C₀ E₀) (haP : a=P 0) (hbP : b=P 1)
    (hχ : χ=closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) Xr)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z (Z₁ t) (sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ) (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))<M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hχm : Measurable χ) (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hδ : 0<δ) (hL : 0≤Lcap) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (j : Fin 2) (l r y s : ℝ), y≠0 → 0<s →
      ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
        s≤‖cartPoint x y-(E false).chart.tip‖ →
        s≤‖cartPoint x y-(E true).chart.tip‖ →
        ∀ t : ℝ, |t-y|<e → cartPoint x t∉range (physicalMomentPoint a b χ) →
        ‖(H (cartPoint x t)).ofLp j‖≤D₀) ∧
    (∀ tip : Bool, ∃ r>0, ∃ K≥0, ∀ w∈ball (E tip).chart.tip r,
      w∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖≤K*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) := by
  exact @actual_stopped_H_calendar_bounds_from_closedZero_of_local_continuity
    E Q F F₁ F₂ Z₁ q p hq τ hX c
    a b u h R lam ρ Xr δ Kmax M Lcap
    C₀ E₀ χ χ₂ P hE₀ hAnchor hP haP hbP hχ C
    hTip hRadius hOut hρ hρb hSmall hu hρR hρS hM hPad hWidth
    hOrder hAxis hEven hDeriv hDerivCont hSecond hδ hL ell

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_calendar_bounds_from_closedZero

#print axioms Nuttall.DeficitI.actual_stopped_H_calendar_bounds_from_closedZero_of_local_continuity
