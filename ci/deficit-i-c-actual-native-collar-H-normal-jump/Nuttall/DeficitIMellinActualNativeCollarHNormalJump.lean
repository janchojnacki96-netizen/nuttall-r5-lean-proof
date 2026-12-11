import Nuttall.DeficitILensNativeCollarOrdinaryProbe
import Nuttall.DeficitIMellinActualEndpointLensOrdinaryH

/-! Both physical ordinary exterior H banks on the same actual
straight collar. The true collar probe chooses the labels, while
the fixed-chart Mellin theorem supplies the two row limits and the
literal pointwise shear. No global contour representation is used. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory TruncatedDeformation HomogeneousRow JumpAlgebra
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation
open scoped Topology Matrix

noncomputable section
set_option autoImplicit false

def CauchyLensEndpointCollar.physicalExteriorHNormalJump
    {C : CauchyLensEndpointChart} {ρ : ℝ}
    (P : CauchyLensEndpointCollar C ρ) (q p : ℕ)
    (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell A : ℂ) (L : ℂ → ℂ) (tipUpper right : Bool) (s : ℝ) : Prop :=
  let w := P.point s
  let Ω : ℝ → ℝ := fun _ => 2 * Real.pi / 3
  let Hfix (g : Option Bool) (z : ℂ) :=
    physicalMellinLensRow g q p a b u h R lam d ε χ c ell z
      ᵥ* physicalMellinOuterModelInv a b d χ z
  let H (z : ℂ) := Hfix (endpointTwoLipAngularRegion tipUpper Ω (L (z - A))) z
  let E : ℝ := if tipUpper then -1 else 1
  let Z (τ k : ℝ) := openedLipPhysicalNormal w (P.velocity s) (E * τ) k
  let gPlus := if right then some false else none
  let gMinus := if right then none else some true
  let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let β := (Complex.exp (weightLog d w))⁻¹ * Complex.exp (-((q : ℂ) * φ))
  let N := actualD7OuterUnit a b d χ (deriv χ) w
  Tendsto (fun k => H (Z 1 k)) (𝓝[>] (0 : ℝ)) (𝓝 (Hfix gPlus w)) ∧
  Tendsto (fun k => H (Z (-1) k)) (𝓝[>] (0 : ℝ)) (𝓝 (Hfix gMinus w)) ∧
  Hfix gPlus w = Hfix gMinus w ᵥ* ((N : Mat2) * lower β * (↑N⁻¹ : Mat2))

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
theorem CauchyLensEndpointCollar.actual_mellin_native_collar_H_normal_and_jump
    {q p : ℕ} (hq : 0 < q) (t : ℝ) (hX : 0 < Real.pi * Real.exp (4 * t))
    (c : Fin p → ℂ)
    {A : ℂ} {L L₁ L₂ : ℂ → ℂ} {C : CauchyLensEndpointChart}
    {dlo dhi ρ s a b u h R lam dTube M Xr δ Kmax Ls η B G : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (sc : Scales) (tipUpper right : Bool)
    (D : PhysicalEndpointInverseCertificate A L sc.R sc.S dlo dhi sc.K)
    (DC : Chart sc A (fun z => L (z - A)) L₁ L₂ D.Z D.Z₁ (sideSign tipUpper))
    (P : CauchyLensEndpointCollar C ρ)
    (hZ : C.Z = D.Z) (hTip : C.tip = A) (hSide : P.side = endpointLensUpper tipUpper right)
    (hA : A = cartPoint a (sideSign tipUpper * b))
    (hρ : 0 < ρ) (hρb : ρ < b) (hStop : P.stop < sc.S) (hDepth : sc.V * sc.S ≤ b)
    (hs : s ∈ Ioo 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0 : ℂ) sc.R))
    (hu : 0 < u) (hh : 0 < h) (ha : a = u - h)
    (hb₂ : b ^ 2 = 4 * u * h) (hDegree : (q : ℝ) * lam = (p : ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b) = a ∧ χ b = a)
    (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hCutSlit : ∀ z ∈ closedBall (0 : ℂ) sc.S ∩ Complex.slitPlane, D.Z z ∉ curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Ls η B G χ (deriv χ) (weightLog dTube) U V W)
    (ell : ℂ) :
    let ε := (mellinW q (Real.pi * Real.exp (4 * t)) hq hX)⁻¹
    let d := 4 * (q : ℝ) * ε
    P.point s ∈ physicalCutTube (curvedCut b χ) (M * ρ) →
    dTube = d → 128 ≤ d * a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    P.physicalExteriorHNormalJump q p a b u h R lam d ε χ c ell A L tipUpper right s := by
  intro ε d hTube had hBase hInt
  obtain ⟨hOff, _, _, hPos, hNeg⟩ := CauchyLensEndpointCollar.actual_native_collar_ordinary_probe
    (s := s) sc tipUpper right D DC P hZ hTip hSide hA hρ hρb hStop hDepth hs hF hχ hEnds hCutSlit
  have hClear : 128 ≤ d * (P.point s).re := by
    have H : 128 < ((dTube : ℂ) * P.point s).re :=
      (HT.tube_disk_pointwise (P.point s) hTube (P.point s) (mem_closedBall_self hρ.le)).1
    have H' : 128 < d * (P.point s).re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, had] using H
    exact H'.le
  have hP := hPos.mono (fun _ hz => hz.2)
  have hM := hNeg.mono (fun _ hz => hz.2)
  exact actual_mellin_endpoint_lip_H_normal_and_jump
    (A := A) (W := P.point s) (v := P.velocity s) (chart := L)
    (Ω := fun _ => 2 * Real.pi / 3) (R := R) (lam := lam)
    hq c t hX ell tipUpper right hu hh (hρ.trans hρb) hρ.le ha hb₂ hDegree
    hχ hEnds hRight hOff HT HS had hBase hClear hInt hP hM

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_mellin_native_collar_H_normal_and_jump
