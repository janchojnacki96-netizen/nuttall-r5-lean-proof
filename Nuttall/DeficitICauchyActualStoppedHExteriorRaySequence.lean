import Nuttall.DeficitICauchyActualStoppedHExteriorRays
import Nuttall.DeficitICauchyNativeExteriorRayUpperLevel
import Nuttall.DeficitICauchyNativeExteriorRaySequenceCongr

/-! The existing same-sequence ray banks are the banks of the literal
global stopped H, at B's upper normalization. The operator geometry,
sequence, jump, orientations and boundary functions are not changed. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open scoped Topology ENNReal Matrix

namespace Nuttall.DeficitI

set_option autoImplicit false

private theorem d8ActualRawNone_eq_exteriorPairRow
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell z : ℂ) :
    d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell none z =
      d8ExteriorPairRow (physicalMellinExteriorRow q p a b u h R lam d ε χ c ell z) := by
  have hV := d8ActualMellinLipRawRow_none_coordinates_eq_exteriorRow
    q p a b u h R lam d ε χ c ell z
  dsimp only at hV
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j
  · simpa [d8ExteriorPairRow] using congrArg Prod.fst hV
  · simpa [d8ExteriorPairRow] using congrArg Prod.snd hV

set_option maxHeartbeats 1000000 in
/-- No global exterior-component selector is an input: the actual
row agrees with the upper-level exterior branch on full neighborhoods
of the same ray anchors used by the existing normal sequence. -/
theorem d8ActualStoppedH_nativeRays_sameSequence
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (MM : Bool → ι → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (Q : Scales) (F F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ i : Bool, Chart Q (E i).chart.tip (F i) (F₁ i) (F₂ i)
      (E i).chart.Z (Z₁ i) (sideSign i))
    {q p : ℕ} {a b u h R lam d ε ρ : ℝ} (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (hb : 0<b) (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I) (hRadius : ∀ i, (E i).ρ = ρ)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝[>] (0:ℝ)))
    {r : Bool → Bool → ℝ → D8Row} {Δ : Bool → ℝ → D8JumpMatrix} :
    let A := fun i => CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
      (d8NativeExteriorRayIndex E MM RR i)
    let e := fun i => d8StoppedContourOrientation circle kind (d8NativeExteriorRayIndex E MM RR i).1
    let Hext := fun z => d8ExteriorPairRow (physicalMellinExteriorRow q p a b u h R lam d ε χ c ell z)
    D8ExteriorNativeSequence A e Hext k r Δ →
      D8ExteriorNativeSequence A e (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell) k r Δ := by
  intro A e Hext hS
  apply hS.congr_eventually_normal hk
  intro i j
  filter_upwards [ae_restrict_mem (μ := volume) (A i).support_measurable] with s hs
  have hSupp : (A i).support = Ioi (0:ℝ) := rfl
  have hs₀ : 0<s := Set.mem_Ioi.mp (hSupp ▸ hs)
  have hB : ∀ i, (E i).chart.tip.im=sideSign i*b := by
    intro i
    rw [hTip i]
    cases i <;> simp [cauchyD8CircleCenter,sideSign]
  obtain ⟨hAxis,hY,hDisk⟩ := d8ActualStoppedOutRay_physical_admission E Q F F₁ F₂ Z₁ i (C i)
    hRadius hB (hOut i) hρ.1 hb hs₀
  have hHere := d8ActualStoppedH_eventually_eq_raw_none_outRay E Q F F₁ F₂ Z₁ i (C i)
    hρ hSmall hPad hWidth hOrder (add_pos hρ.1 hs₀) q p a b u h R lam d ε χ c ell hAxis hY hDisk
  have hp : (A i).point s=(E i).outRay s := by
    change (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
      (d8NativeExteriorRayIndex E MM RR i)).point s=(E i).outRay s
    rw [d8NativeExteriorRay_source_eq]
    exact (E i).analyticSource_point (.inr none) (show s ∈ Ioi (0:ℝ) from hs₀)
  let Z (v : ℝ) := (A i).point s+((((e i*physicalMellinBankSign j)*v:ℝ):ℂ)*I)*(A i).tangent s
  have hZ : Continuous Z := by dsimp only [Z]; fun_prop
  have hZ₀ : Z 0=(E i).outRay s := by simp [Z,hp]
  have hT : Tendsto Z (𝓝[>] (0:ℝ)) (𝓝 ((E i).outRay s)) := by
    rw [←hZ₀]
    exact hZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hT.eventually (hHere.mono fun z hz =>
    (hz.trans (d8ActualRawNone_eq_exteriorPairRow q p a b u h R lam d ε χ c ell z)).symm)

set_option maxHeartbeats 1400000 in
/-- Literal upper-level endpoint-ray receipt for the same actual
stopped geometry used by D9 and D10. There is one common positive
sequence for both rays and both sides. -/
theorem actual_mellin_stoppedH_nativeRays_same_sequence_and_verticalDelta
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (MM : Bool → ι → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (Q : Scales) (F F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ i : Bool, Chart Q (E i).chart.tip (F i) (F₁ i) (F₂ i)
      (E i).chart.Z (Z₁ i) (sideSign i))
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ)
    (hb : 0<b) (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := upperVerticalGConstant a u h R lam ε
    (∀ i, (E i).ρ = ρ) →
    ρ∈Ioc 0 Q.ρmax → 2*Q.c₁≤Q.C₁ →
    Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q → Q.c₁*ρ≤(Q.t₁-Q.t₀)/2 →
    d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true →
    PhaseData a b u h R lam ε →
    (2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    let A := fun i => CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
      (d8NativeExteriorRayIndex E MM RR i)
    let e := fun i => d8StoppedContourOrientation circle kind (d8NativeExteriorRayIndex E MM RR i).1
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let H₀ (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    let Δ (i : Bool) (s : ℝ) :=
      let σ := physicalMellinBankSign i
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (v i j s+H₀ i (Z i s))
      D8ExteriorNativeSequence A e H k
        (fun i j s => d8ExteriorPairRow (r i j (s+ρ))) (fun i s => Δ i (s+ρ)) := by
  intro ε d ρ Kmax U ell hRadius hρ hSmall hPad hWidth hOrder DP hsolve HT HS γ g hMom A e Z H₀ Δ H
  obtain ⟨v,k,hk,hSeq⟩ := actual_mellin_exterior_nativeRays_same_sequence_and_verticalDelta_upper_level
    E MM RR circle kind (Xr := Xr) (δ := δ) (L := L) (M := M)
    hq hq₁ hp t hX hDegree c hTip hOut hRadius DP hsolve HT HS hMom
  exact ⟨v,k,hk,d8ActualStoppedH_nativeRays_sameSequence E MM RR circle kind Q F F₁ F₂ Z₁ C
    χ c ell hb hTip hOut hRadius hρ hSmall hPad hWidth hOrder hk hSeq⟩

end Nuttall.DeficitI
