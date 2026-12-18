import Nuttall.DeficitIMellinActualNativeTurnHNormalJump
import Nuttall.DeficitICauchyActualParallelProfileOrdinary
import Nuttall.DeficitILensModelSupportOriginalSource
import Nuttall.DeficitID8RowNorm

/-! The actual native radial parent supplies its two ordinary
upper-level H limits. These are the existing true turn and true
parallel results, applied on one fixed inverse chart and actual
model tube. No global stopped-H selection is assumed here. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open LensActualEndpointSupport
open OuterLog LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow CurvedRoot RightStripBoundary
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube TruncatedDeformation
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 2300000 in
theorem PhysicalEndpointInverseCertificate.actual_radial_parent_upper_level_ordinary
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    (c : Fin p→ℂ) (Q : Scales) (tip right parallel : Bool)
    {A : ℂ} {Lc L₁ L₂ : ℂ→ℂ} {dlo dhi ρ stop rExit : ℝ}
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A (fun z => Lc (z-A)) L₁ L₂ D.Z D.Z₁ (sideSign tip))
    {a b u h R lam dTube δ Kmax M Xr Ls η B Gcap : ℝ} {χ : ℝ→ℝ}
    (hTip : A=cartPoint a (sideSign tip*b))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hDhi : 2*dhi≤Q.C₁)
    (hDepth : Q.V*Q.S≤b)
    (hStop₀ : 2*(Q.C₁*ρ) ≤ stop) (hStop : stop<Q.upper)
    (hExit₀ : 0<rExit) (hExit : rExit≤Q.C₁*ρ)
    (hF : AnalyticOnNhd ℂ Lc (ball (0:ℂ) Q.R))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hCutSlit : ∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, D.Z l∉curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let j := endpointLensUpper tip right
    let r₀ := Q.C₁*ρ
    let α := if parallel then 2*r₀ else r₀
    let β := if parallel then stop else 2*r₀
    let ψ := fun s => D.Z (lensTransition ρ Q.c₁ Q.C₁ j s)
    let v := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ j
    let P := cauchyCurveArclengthParam ψ v α (r₀/2) Q.S
    let T := cauchyCurveArclengthTangent v α (r₀/2) Q.S
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let raw := d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
    let profile := endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁)
    let Hloc := d8EndpointUpperLevelH q p a b u h R lam d ε χ c A Lc profile
    let o : ℝ := if tip then -1 else 1
    let tag (τ : ℝ) := if τ=1 then (if right then some false else none)
      else (if right then none else some true)
    dTube=d → 128≤d*a → PhaseData a b u h R lam ε →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q t d)) →
    (∀ l∈modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j,
      D.Z l∈physicalCutTube (curvedCut b χ) (M*ρ)) →
    ∀ x∈Ioo 0 (cauchyCurveArclength v α β), ∀ τ : ℝ, τ=1 ∨ τ= -1 →
      Tendsto (fun k => Hloc (openedLipPhysicalNormal (P x) (T x) (o*τ) k))
        (𝓝[>] (0:ℝ)) (𝓝 (raw (tag τ) (P x))) := by
  intro j r₀ α β ψ v P T ε d ell raw profile Hloc o tag hD hA hPhase hInt hTubeModel x hx τ hτ
  have hc₀ : 0<Q.C₁ := by linarith only [Q.c₁_pos,hSmall]
  have hUpper : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hStopS : stop<Q.S := hStop.trans hUpper
  have hCap : 2*(Q.C₁*ρ)<Q.S := hStop₀.trans_lt hStopS
  have hX₀ := Ioo_subset_Icc_self hx
  let r := cauchyCurveArclengthInv v α (r₀/2) Q.S x
  let l := lensTransition ρ Q.c₁ Q.C₁ j r
  have hR : r∈Icc α β := by
    cases parallel
    · exact (D.regular_lensTurn j hρ.1 Q.c₁_pos hc₀ hSmall hdlo hdhi hCap).inverse_mem hX₀
    · exact (D.regular_lensParallel j hρ.1 Q.c₁_pos hc₀ hSmall hdlo hdhi hStop₀ hStopS).inverse_mem hX₀
  have hMod : l∈modelSupport ρ Q.c₁ Q.C₁ rExit Q.upper j := by
    cases parallel
    · exact Or.inl (Or.inr ⟨r,hR,rfl⟩)
    · have hhR : r∈Icc (2*(Q.C₁*ρ)) stop := hR
      have hEq := (lensTransition_right_value_D ρ Q.c₁ Q.C₁ r j hρ.1 Q.c₁_pos hc₀ hSmall hhR.1).1
      exact Or.inr ⟨r,⟨hhR.1,hhR.2.trans hStop.le⟩,hEq.symm⟩
  have hPt : P x=D.Z l := rfl
  have hTube : P x∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    rw [hPt]
    exact hTubeModel l hMod
  have hSlit := (modelSupport_connected_disk_guards j hρ.1 Q.c₁_pos hc₀ hSmall
    hExit₀ hExit (hStop₀.trans hStop.le) hUpper.le).1 hMod
  have hOff : P x∉range (physicalMomentPoint a b χ) := by
    rw [hPt]
    exact C.modelSupport_off_original_mellin_source j hTip (hρ.1.trans hρb) hDepth hρ.1
      hSmall hExit₀ hExit (hStop₀.trans hStop.le) hUpper.le hEnds hMod (hCutSlit l hSlit)
  have hForm (z : ℂ) : Hloc z=raw (profile (Lc (z-A))) z := rfl
  cases parallel
  · have hBT := D.actual_mellin_native_turn_H_normal_and_jump (s:=x) (R:=R) (lam:=lam) hq t hX c
      Q tip right C hTip hρ.1 hρb hSmall hdlo hdhi hDhi hCap hDepth
      hF hu hh ha hb₂ hDegree hχ hEnds hRight hCutSlit HT HS ell hx hTube hD hA hInt
    let J : (Fin 2→ℂ) →L[ℂ] D8Row :=
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap
    let G := D.nativeTurnFrame ρ Q.c₁ Q.C₁ tip right
    have hGP : G.point x=P x := rfl
    have hGT : G.tangent x=T x := rfl
    have hGa : lensTurnAngleAtSq G.ρ G.c₁ G.C₁=lensTurnAngleAtSq ρ Q.c₁ Q.C₁ := rfl
    have hLift (g : Option Bool) (z : ℂ) :
        J (physicalMellinLensRow g q p a b u h R lam d ε χ c ell z
          ᵥ* physicalMellinOuterModelInv a b d χ z)=raw g z := rfl
    change G.physicalExteriorHNormalJump q p a b u h R lam d ε χ c ell A Lc tip right x at hBT
    dsimp only [NativeLensTurnFrame.physicalExteriorHNormalJump] at hBT
    rcases hτ with rfl|rfl
    · have hT := J.continuous.continuousAt.tendsto.comp hBT.1
      simpa only [Function.comp_def,hGP,hGT,hGa,hLift,hForm,profile,o,tag,ite_true,if_pos rfl] using hT
    · have he : (-1:ℝ)≠1 := by norm_num
      have hT := J.continuous.continuousAt.tendsto.comp hBT.2.1
      simpa only [Function.comp_def,hGP,hGT,hGa,hLift,hForm,profile,o,tag,if_neg he] using hT
  · have hRe := (HT.tube_disk_pointwise _ hTube _ (mem_closedBall_self hρ.1.le)).1
    have hClear : 128≤d*(P x).re := by
      exact (by simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,hD] using hRe : 128<d*(P x).re).le
    have hBP := D.actual_parallel_upper_level_profile_ordinary (s:=x) (R₀:=R) (lam:=lam) tip right hρ.1 Q.c₁_pos hc₀
      hSmall hdlo hdhi hStop₀ hStopS hF hq c t hX hDegree hχ hEnds hRight HT HS
      hx hPhase hOff hD hA hClear hInt
    have hPP : cauchyCurveArclengthParam
        (fun s => D.Z (lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper tip right) s))
        (d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ (endpointLensUpper tip right))
        (2*(Q.C₁*ρ)) (Q.C₁*ρ/2) Q.S x=P x := rfl
    have hTT : cauchyCurveArclengthTangent
        (d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ (endpointLensUpper tip right))
        (2*(Q.C₁*ρ)) (Q.C₁*ρ/2) Q.S x=T x := rfl
    rcases hτ with rfl|rfl
    · simpa only [hPP,hTT,hForm,d8EndpointUpperLevelH,profile,o,tag,raw,ell,
        if_pos rfl,ite_true] using hBP.2.1
    · have he : (-1:ℝ)≠1 := by norm_num
      simpa only [hPP,hTT,hForm,d8EndpointUpperLevelH,profile,o,tag,raw,ell,
        if_neg he] using hBP.2.2

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_radial_parent_upper_level_ordinary
