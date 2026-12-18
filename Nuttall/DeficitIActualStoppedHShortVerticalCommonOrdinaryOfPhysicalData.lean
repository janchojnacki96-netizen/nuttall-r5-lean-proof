import Nuttall.DeficitIActualShortOldVerticalTubeAndForwardReflection
import Nuttall.DeficitIActualStoppedHShortUpperVerticalCommonOrdinary
import Nuttall.DeficitIActualStoppedHShortLowerVerticalCommonOrdinary
import Nuttall.DeficitIPhysicalVerticalY2LocalEnvelope
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter
open LensCommonCollar LensPhysicalOrientation PhysicalCutClearance LensHorizontalOverlap
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Ordinary common banks on both literal short original verticals,
with the same actual H and coefficients. The lower model alone is
reflected, using the existing density reflection and actual chart
identity; neither reflected H nor reflected data W are substituted. -/
theorem actual_stopped_H_short_vertical_common_ordinary_of_physical_data
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (coef : Fin p → ℂ)
    {a b u h R lam ρ t μ M L η₀ B G₀ dlo dhi δcut Kmax M_cut : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} {Lchart F₁ F₂ : ℂ → ℂ}
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lchart Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) F₁ F₂ D.Z D.Z₁ 1)
    {F₁L F₂L ZL Z₁L : ℂ→ℂ}
    (CL : Chart Q (cartPoint a (-b)) (F false) F₁L F₂L ZL Z₁L (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, ZL (conj z)=conj (D.Z z))
    (hF : F true = fun z => Lchart (z-cartPoint a b))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (ht : t∈Ioo 0 ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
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
    (tip : Bool) (k : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let w := cartPoint a (sideSign tip*(b+t))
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
  let A := cartPoint a b
  let wU := cartPoint a (b+t)
  have hK : cartPoint a b∈curvedCut b χ := by
    change (cartPoint a b).im ∈ Icc (-b) b ∧ (cartPoint a b).re = χ (cartPoint a b).im
    rw [cartPoint_im,cartPoint_re,hEnds.2]
    exact ⟨⟨by linarith [hb],le_rfl⟩,rfl⟩
  let Z : Bool→ℂ→ℂ := fun tip => if tip then D.Z else ZL
  let Z₁ : Bool→ℂ→ℂ := fun tip => if tip then D.Z₁ else Z₁L
  let V₁ : Bool→ℂ→ℂ := fun tip => if tip then F₁ else F₁L
  let V₂ : Bool→ℂ→ℂ := fun tip => if tip then F₂ else F₂L
  obtain ⟨hTube,hOtherU,hOtherL,hRef⟩ := actual_short_old_vertical_tube_and_forward_reflection
    E Q F V₁ V₂ Z Z₁ hTip hRad C CL hInv ht hρb hM hR hS hμ hAxis hAngle hK
  have hU : wU∈U := by rw [hTubeU]; exact hTube
  cases tip
  · have hρ : 0<ρ := ht.1.trans ht.2
    have hNorm : ‖wU-A‖=t := by
      have hD : wU-A=(t:ℂ)*I := by
        simp only [wU,A,cartPoint,Complex.ofReal_add]
        ring
      rw [hD,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1,Complex.norm_I,mul_one]
    have hWU : wU∈ball A Q.R := by
      rw [mem_ball,dist_eq_norm,hNorm]
      linarith only [ht.2,hR,hρ]
    have hDif : DifferentiableOn ℂ (F true) (ball A Q.R) := by
      intro z hz
      exact ((C.forward z (ball_subset_closedBall hz)).1.differentiableAt).differentiableWithinAt
    have hAn : AnalyticAt ℂ (F true) wU := (hDif.analyticOnNhd isOpen_ball) wU hWU
    have hShift : wU-A+A=wU := sub_add_cancel _ _
    have hAn' : AnalyticAt ℂ (F true) ((fun z : ℂ => z+A) (wU-A)) := by simpa only [hShift] using hAn
    have hTranslation : AnalyticAt ℂ (fun z : ℂ => z+A) (wU-A) :=
      (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) (wU-A)).add
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => A) (wU-A))
    have hL₀ : AnalyticAt ℂ ((F true) ∘ (fun z : ℂ => z+A)) (wU-A) :=
      AnalyticAt.comp_of_eq (f := fun z : ℂ => z+A) (g := F true) hAn hTranslation hShift
    have hE : (F true) ∘ (fun z : ℂ => z+A) = Lchart := by
      funext z
      rw [Function.comp_apply,hF]
      change Lchart (z+A-A) = Lchart z
      rw [add_sub_cancel_right]
    have hL : AnalyticAt ℂ Lchart (wU-A) := hE ▸ hL₀
    have hI := physical_density_integrable_conjugate_coefficients coef hχeven hχd hInt
    have hB := actual_stopped_H_short_lower_vertical_common_ordinary hq τ hX coef E Q F D C hF
      hu hh ha hb₂ ht hR hS hSmall hdhi hμ hAxis hAngle
      (by simpa only [sideSign,if_false,Bool.false_eq_true,neg_one_mul] using hTip false)
      (hRad false) hRight hb hχeven hDegree hL k hU hOtherL hRef HT HS hRC hClear hI
    have hW : w=cartPoint a (-b-t) := by
      change cartPoint a (sideSign false*(b+t)) = _
      simp only [sideSign,Bool.false_eq_true,if_false,neg_one_mul]
      congr 1 <;> ring
    simpa only [hW] using hB
  · have hB := actual_stopped_H_short_upper_vertical_common_ordinary (lam:=lam) hq τ hX coef E Q F D C hF
      hu hh ha hb₂ ht hR hS hSmall hdhi hμ hAxis hAngle
      (by simpa only [sideSign,if_true,one_mul] using hTip true)
      (hRad true) hRight k hU hOtherU HS hRC hClear hInt
    have hW : w=wU := by change cartPoint a (sideSign true*(b+t))=_; simp only [sideSign,if_true,one_mul,wU]
    simpa only [hW,wU] using hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_short_vertical_common_ordinary_of_physical_data
