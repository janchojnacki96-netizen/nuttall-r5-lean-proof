import Nuttall.DeficitIActualStoppedHShortVerticalCommonOrdinaryOfPhysicalData
import Nuttall.DeficitIActualStoppedHOldSourceSortedBankBundle

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter
open LensCommonCollar LensPhysicalOrientation PhysicalCutClearance LensHorizontalOverlap
open scoped Topology ComplexConjugate
noncomputable section

/-- Install the common short-vertical ordinary bank callback at an
actual regular horizontal section. The true circle attachment and
tip are excluded by their heights, not by requiring a positive
buffer away from either one. -/
theorem actual_stopped_H_short_vertical_sorted_auxiliary_bank
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (coef : Fin p → ℂ)
    {a b u h R lam ρ μ M L η₀ B G₀ dlo dhi δcut Kmax M_cut : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} {Lchart F₁ F₂ : ℂ → ℂ}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    {F₁L F₂L ZL Z₁L : ℂ→ℂ}
    (CL : Chart Q (cartPoint a (-b)) (F false) F₁L F₂L ZL Z₁L (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, ZL (conj z)=conj (D.Z z))
    (hF : F true = fun z => Lchart (z-cartPoint a b))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hRad : ∀ tip, (E tip).ρ=ρ) (hρb : ρ<b) (hM : 1≤M_cut)
    (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hχd : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hTubeU : U = physicalCutTube (curvedCut b χ) (M_cut*ρ))
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    (hb : 0<b) (hχeven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (tip : Bool) {y : ℝ} (k : Fin 2)
    (hAt : cartPoint a y∈actualOriginalVerticalDiskPiece E tip)
    {Y : Set ℝ} (hY : y∉Y)
    (hFirst : ((E tip).chart.tip).im∈Y)
    (hLast : ((E tip).chart.tip+(E tip).o*(ρ:ℂ)).im∈Y) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let w := cartPoint a y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    PhysicalCutTubeClearance a δcut Kmax d ρ M_cut 128 (curvedCut b χ) →
    SzegoLocalTubeData a b M L η₀ B G₀ χ (deriv χ) (weightLog d) U V W →
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<a}] w) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | a<z.re}] w) (𝓝 v) := by
  intro ε d ell w H HT HS hRC hClear hInt
  have h₀ : w≠(E tip).chart.tip := by
    intro he
    have hey : y=((E tip).chart.tip).im := (cartPoint_im a y).symm.trans (congrArg Complex.im he)
    exact hY (hey.symm ▸ hFirst)
  have h₁ : w≠(E tip).chart.tip+(E tip).o*(ρ:ℂ) := by
    intro he
    have hey : y=((E tip).chart.tip+(E tip).o*(ρ:ℂ)).im :=
      (cartPoint_im a y).symm.trans (congrArg Complex.im he)
    exact hY (hey.symm ▸ hLast)
  have hTip' : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> simp [sideSign]
  obtain ⟨t,ht,he⟩ := actual_short_original_vertical_strict_anchor E tip
    hTip' (hOut tip) (hRad tip) hAt h₀ h₁
  have hw : w=cartPoint a (sideSign tip*(b+t)) := by
    change cartPoint a y = _
    rw [he]
    cases tip
    · simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul]
      congr 1 <;> ring
    · simp only [sideSign,if_true,one_mul]
  have hB := actual_stopped_H_short_vertical_common_ordinary_of_physical_data
    hq τ hX coef E Q F D C CL hInv hF hu hh ha hb₂ ht hR hS hSmall hdhi hμ hAxis hAngle
    hTip hRad hρb hM hχc hEnds hχd hTubeU hRight hb hχeven hDegree tip k HT HS hRC hClear hInt
  simpa only [←hw] using hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_short_vertical_sorted_auxiliary_bank
