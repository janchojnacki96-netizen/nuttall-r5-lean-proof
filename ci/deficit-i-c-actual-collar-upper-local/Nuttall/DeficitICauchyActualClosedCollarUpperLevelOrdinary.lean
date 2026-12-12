import Nuttall.DeficitIMellinActualNativeCollarHNormalJump
import Nuttall.DeficitICauchyActualClosedCollarModelSupport

/-! The fixed-chart ordinary collar inputs hold on the exact native
collar of the common model support. Its endpoint and first-exit radius
are not selected again. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar LensHorizontalOverlap LensEndpointAngles LensPhysicalOrientation
open LensActualEndpointSupport

set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem d8ActualClosedCollar_upperLevel_ordinary
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    (c : Fin p→ℂ) (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (Z : Bool→ℂ→ℂ) (tip right : Bool) {Lc L₁ L₂ : ℂ→ℂ} {dlo dhi ρ : ℝ}
    (rExit : Bool→Bool→ℝ)
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (fun z => Lc (z-(E tip).chart.tip)) L₁ L₂
      D.Z D.Z₁ (sideSign tip))
    (hZ : (E tip).chart.Z=D.Z) (hSame : Z tip=D.Z)
    (hRay : ∀ tip j s, (E tip).chart.point j s=Z tip (lensRay j s))
    (hStart : ∀ tip j, ((E tip).collar j).start=rExit tip j)
    (hStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    {a b u h R lam dTube δ Kmax M Xr Ls η B Gcap : ℝ} {χ : ℝ→ℝ}
    (hTip : (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hρE : (E tip).ρ=ρ) (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b)
    (hDhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁) (hDepth : Q.V*Q.S≤b)
    (hF : AnalyticOnNhd ℂ Lc (ball (0:ℂ) Q.R))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hCutSlit : ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      D.Z l∉curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let j := endpointLensUpper tip right
    let P := (E tip).collar j
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ l∈modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j,
      D.Z l∈physicalCutTube (curvedCut b χ) (M*ρ)) →
    ∀ s∈Ioo 0 P.len, P.physicalExteriorHNormalJump q p a b u h R lam d ε χ c ell
      (E tip).chart.tip Lc tip right s := by
  subst ρ
  intro j P ε d ell hd had hInt hTube s hs
  have hSupp : s∈(E tip).support (.inr (some j)) := Ioo_subset_Icc_self hs
  have hSource : P.point s∈((E tip).analyticSource (.inr (some j))).closedSource := by
    rw [(E tip).analyticSource_closedSource]
    exact subset_closure ⟨s,hSupp,rfl⟩
  obtain ⟨l,hl,he⟩ := d8ActualClosedCollar_subset_same_modelSupport E Q Z (E tip).ρ rExit
    hRay hStart hStop tip right hSource
  have hTubeP : P.point s∈physicalCutTube (curvedCut b χ) (M*(E tip).ρ) := by
    rw [← he,hSame]
    exact hTube l hl
  have hC : 0<Q.C₁ := (by linarith only [hDhi] : 0<2*dhi).trans_le hLarge
  have hCρ : 0<Q.C₁*(E tip).ρ := mul_pos hC hρ.1
  have hLow : Q.lower<Q.S := by
    unfold Scales.lower
    linarith only [Q.t₀_pos,Q.t₀_lt_t₁,Q.t₁_lt_S]
  have hPStop : P.stop<Q.S := by
    have h := Q.transition_radius hρ
    change ((E tip).collar j).stop<Q.S
    rw [hStop tip j]
    linarith only [h,hLow,hCρ]
  exact CauchyLensEndpointCollar.actual_mellin_native_collar_H_normal_and_jump
    (R := R) (lam := lam) hq t hX c Q tip right D C P hZ rfl ((E tip).side j)
    hTip hρ.1 hρb hPStop hDepth hs hF hu hh ha hb₂ hDegree hχ hEnds hRight hCutSlit HT HS
    ell hTubeP hd had hInt

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualClosedCollar_upperLevel_ordinary
