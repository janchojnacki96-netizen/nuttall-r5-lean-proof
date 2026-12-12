import Nuttall.DeficitICauchyActualNativeEndpointDeltaFields
import Nuttall.DeficitICauchyActualNativeMiddleDeltaFields

/-! One actual stopped collection of lip sources. The same first
circle exits, old model arcs, stopped middle graph and literal Δ
supply both the native measurability and the D9 norm receipt. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation CurvedRoot
open RightStripBoundary RightStripGlobalGraphEnds
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport LensCentralDamping
open OuterLog PhysicalCutClearance OuterPhysicalPrefactor
open SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix.Norms.Operator

set_option autoImplicit false

private theorem stopped_lip_decay_bound_mono
    {x ρ n BL a b : ℝ} (hρ : 0≤ρ) (hn : 0≤n) (hBL : 0≤BL) (ha : a≤b)
    (hx : x ≤ (BL/Real.sqrt ρ)*Real.exp (-(n*b*ρ^(3/2:ℝ)))) :
    x ≤ (BL/Real.sqrt ρ)*Real.exp (-(n*a*ρ^(3/2:ℝ))) := by
  have hpow : 0≤ρ^(3/2:ℝ) := Real.rpow_nonneg hρ _
  have hmul : n*a*ρ^(3/2:ℝ)≤n*b*ρ^(3/2:ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hn) hpow
  exact hx.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hmul))
    (div_nonneg hBL (Real.sqrt_nonneg ρ)))

set_option maxHeartbeats 1800000 in
theorem d8ActualStoppedLip_physical_fields_of_model_and_middle
    (E : Bool → CauchyLensEndpointAssemblyData)
    {N : Bool → D8StoppedLipParent → CauchyAnalyticSource} (R : D8StoppedArcRefinement N)
    {C E₀ X d ρ δ Kmax L M cM : ℝ} {p : PhaseParameterVector}
    (Q : Scales) (n m : ℕ) (Z : Bool → ℂ → ℂ) (rExit : Bool → Bool → ℝ)
    (stopL stopU : Bool → ℝ)
    (gL g gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (J : ∀ bank, D8LipMiddleData (gL bank) (g bank) (gU bank)
      (lL bank) (rL bank) (u₀ bank) (u₁ bank))
    (H : ∀ bank, D8StoppedLipLabelCarriers (N bank) (Z false) (Z true)
      ρ Q.c₁ Q.C₁ (stopL bank) (stopU bank)
      (endpointLensUpper false bank) (endpointLensUpper true bank)
      (gL bank) (g bank) (gU bank) (lL bank) (rL bank) (u₀ bank) (u₁ bank))
    (hRay : ∀ tip j t, (E tip).chart.point j t=Z tip (lensRay j t))
    (hStart : ∀ tip j, ((E tip).collar j).start=rExit tip j)
    (hStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    (hStopL : ∀ bank, stopL bank ≤ Q.upper) (hStopU : ∀ bank, stopU bank ≤ Q.upper)
    (hE : 0≤E₀) (hp : p∈saddleParamDomain C E₀) (hρ : 0<ρ) (hd : 0<d)
    (hDegree : (n:ℝ)*(p 5)=(m:ℝ)) :
    let χ := supportCut p X
    let Φ := physicalSupportPhase p X
    let Δ := d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    let PE := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j
    let PM := fun bank => graphPoint (d8LipMiddleAbscissa (rL bank) (u₀ bank)
      (gL bank) (g bank) (gU bank)) '' Icc (lL bank) (u₁ bank)
    let cE := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let aL := min cE cM
    let BL := physicalLensJumpPrefactor δ Kmax L 1
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let Bnd := fun c : ℝ => (BL/Real.sqrt ρ)*Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      T (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)) →
    (∀ tip j, ∀ l∈PE tip j, let w := Z tip l
      w∈T ∧ w∉curvedCut (p 1) χ ∧
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w (Φ w)‖ ≤ Bnd cE) →
    (∀ bank, ∀ w∈PM bank, w∈T \ curvedCut (p 1) χ) →
    (∀ bank, ∀ w∈PM bank,
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) w (Φ w)‖ ≤ Bnd cM) →
    (∀ tip j : Bool, let F := (E tip).analyticSource (.inr (some j))
      AEStronglyMeasurable (fun s => Δ (F.point s)) (volume.restrict F.support) ∧
      (∀ᵐ s ∂volume.restrict F.support, ‖Δ (F.point s)‖ ≤ Bnd aL)) ∧
    (∀ (bank : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,j))).count),
      let F := A ⟨.inr (bank,j),k⟩
      AEStronglyMeasurable (fun s => Δ (F.point s)) (volume.restrict F.support) ∧
      (∀ᵐ s ∂volume.restrict F.support, ‖Δ (F.point s)‖ ≤ Bnd aL)) := by
  intro χ Φ Δ T PE PM cE aL BL A Bnd HT HS hEP hMP hMN
  have hBL : 0≤BL := physicalLensJumpPrefactor_nonneg δ Kmax L 1
  have hn : (0:ℝ)≤n := Nat.cast_nonneg n
  have hEfields (tip j : Bool) (F : CauchyAnalyticSource)
      (hS : ∀ᵐ s ∂volume.restrict F.support, F.point s∈ Z tip '' PE tip j) :
      AEStronglyMeasurable (fun s => Δ (F.point s)) (volume.restrict F.support) ∧
      (∀ᵐ s ∂volume.restrict F.support, ‖Δ (F.point s)‖ ≤ Bnd aL) := by
    obtain ⟨hm,hb⟩ := d8ActualNativeEndpointDelta_physical_fields_of_same_modelSupport
      (X:=X) (rExit:=rExit tip j) Q n m j (Z tip) F hE hp hρ hd hDegree HT HS (hEP tip j) hS
    exact ⟨hm,hb.mono (fun _ hs =>
      stopped_lip_decay_bound_mono hρ.le hn hBL (min_le_left cE cM) hs.2)⟩
  constructor
  · intro tip j F
    exact hEfields tip j F (d8StoppedArc_collar_native_point_in_modelSupport E R tip j
      (hRay tip j) (hStart tip j) (hStop tip j) (0 : Fin 1))
  · intro bank j k F
    rcases j with ⟨tip,par⟩|middle
    · have hS := d8StoppedArc_radial_native_point_in_modelSupport E R bank tip par
        (rExitL:=rExit false (endpointLensUpper false bank))
        (rExitU:=rExit true (endpointLensUpper true bank)) (rEnd:=Q.upper)
        (H bank) (hStopL bank) (hStopU bank) k
      exact hEfields tip (endpointLensUpper tip bank) F (by cases tip <;> exact hS)
    · obtain ⟨hm,hb⟩ := d8ActualNativeMiddleDelta_physical_fields_of_same_joined E R bank middle
        (J bank) (H bank) k (X:=X) (cM:=cM) n m hE hp hρ hd hDegree HT HS (hMP bank) (hMN bank)
      exact ⟨hm,hb.mono (fun _ hs =>
        stopped_lip_decay_bound_mono hρ.le hn hBL (min_le_right cE cM) hs.2)⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedLip_physical_fields_of_model_and_middle
