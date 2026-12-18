import Nuttall.DeficitICauchyActualRefinedDiagonalFamily
import Nuttall.DeficitID8RowNorm
import Nuttall.DeficitIMellinActualExteriorVerticalDelta

/-! Pull back the one already constructed four-bank Mellin sequence to
the two literal native D8 rays. Their orientations compensate the
opposite outward velocities. The two arms and both sides keep the
same sequence; no ordinary or integrated-edge limit is inferred. -/

noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open scoped Topology ENNReal Matrix

namespace Nuttall.DeficitI

abbrev d8NativeExteriorRayIndex {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) (i : Bool) :
    D8StoppedArcIndex E M R :=
  ⟨.inl (i,.inr none),(0 : Fin 1)⟩

theorem d8NativeExteriorRay_source_eq {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M) (i : Bool) :
    CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
      (d8NativeExteriorRayIndex E M R i) = (E i).analyticSource (.inr none) := rfl

theorem d8NativeExteriorRay_shift_measurePreserving (ρ : ℝ) :
    MeasurePreserving (fun s : ℝ => s+ρ) (volume.restrict (Ioi (0:ℝ)))
      (volume.restrict (Ioi ρ)) := by
  let S (s : ℝ) := s+ρ
  have hPre : S ⁻¹' Ioi ρ = Ioi (0:ℝ) := by
    ext s
    change (ρ<s+ρ) ↔ 0<s
    constructor <;> intro h <;> linarith only [h]
  have hP := (measurePreserving_add_right (volume : Measure ℝ) ρ).restrict_preimage
    (measurableSet_Ioi (a:=ρ))
  change MeasurePreserving S (volume.restrict (S ⁻¹' Ioi ρ)) (volume.restrict (Ioi ρ)) at hP
  rwa [hPre] at hP

set_option maxHeartbeats 700000 in
theorem d8NativeExteriorRay_signed_normal_eq
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {a b ρ : ℝ}
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a
      (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ) (i j : Bool) (s h : ℝ) (hs : 0 < s) :
    let k := d8NativeExteriorRayIndex E M R i
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) k
    let e := d8StoppedContourOrientation circle kind k.1
    A.point s+((((e*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*A.tangent s =
      physicalMellinTailPoint a b (physicalMellinBankSign i)
        (-physicalMellinBankSign j*h) (s+ρ) := by
  intro k A e
  have hA : A = (E i).analyticSource (.inr none) :=
    d8NativeExteriorRay_source_eq E M R i
  have he : e = physicalMellinBankSign i := rfl
  have hp : A.point s = (E i).outRay s := by
    rw [hA]
    exact (E i).analyticSource_point (.inr none) (show s ∈ Ioi (0:ℝ) from hs)
  have hv : A.tangent s = (E i).o := by
    rw [hA]
    exact (E i).analyticSource_tangent (.inr none) (show s ∈ Ioi (0:ℝ) from hs)
  have hN :
      ((((physicalMellinBankSign i*physicalMellinBankSign j)*h:ℝ):ℂ)*I)*(E i).o =
        ((-physicalMellinBankSign j*h:ℝ):ℂ) := by
    cases i <;> cases j <;> apply Complex.ext <;>
      simp [hOut,physicalMellinBankSign,Complex.mul_re,Complex.mul_im] <;> ring
  have hP (x : ℝ) :
      physicalMellinTailPoint a b (physicalMellinBankSign i) x (s+ρ) =
        (E i).outRay s+(x:ℂ) := by
    cases i
    · simpa [physicalMellinBankSign,CauchyLensEndpointAssemblyData.outRay,
        cauchyD8LowerOutRay,hTip,hOut,hRadius,add_comm s ρ] using
        physicalMellinTailPoint_D8Lower a b ρ x s
    · simpa [physicalMellinBankSign,CauchyLensEndpointAssemblyData.outRay,
        cauchyD8UpperOutRay,hTip,hOut,hRadius,add_comm s ρ] using
        physicalMellinTailPoint_D8Upper a b ρ x s
  rw [he,hp,hv,hN,hP]

def d8ExteriorPairRow (x : ℂ × ℂ) : D8Row :=
  WithLp.toLp 2 ![x.1,x.2]

private theorem d8ExteriorPairRow_memLp {μ : Measure ℝ} {r : ℝ → ℂ × ℂ}
    (h₀ : MemLp (fun s => (r s).1) 2 μ) (h₁ : MemLp (fun s => (r s).2) 2 μ) :
    MemLp (fun s => d8ExteriorPairRow (r s)) 2 μ := by
  let L₀ := cauchyContourInsert (E := fun _ : Fin 2 => ℂ) 0
  let L₁ := cauchyContourInsert (E := fun _ : Fin 2 => ℂ) 1
  have hL₀ : MemLp (fun s => L₀ (r s).1) 2 μ :=
    L₀.comp_memLp' h₀
  have hL₁ : MemLp (fun s => L₁ (r s).2) 2 μ :=
    L₁.comp_memLp' h₁
  have hSum : MemLp (fun s => L₀ (r s).1 + L₁ (r s).2) 2 μ :=
    hL₀.add hL₁
  apply hSum.ae_eq
  apply Filter.Eventually.of_forall
  intro s
  apply PiLp.ext
  intro j
  change (L₀ (r s).1).ofLp j + (L₁ (r s).2).ofLp j = ![(r s).1,(r s).2] j
  fin_cases j <;> simp [L₀,L₁]

/-- The conditions needed by the D9 trace/jump interface, restricted to
the two actual native ray cells. The matrix is simply the translated
calibrated vertical mismatch; its size is not re-estimated here. -/
structure D8ExteriorNativeSequence (A : Bool → CauchyAnalyticSource)
    (e : Bool → ℝ) (H : ℂ → D8Row) (k : ℕ → ℝ)
    (r : Bool → Bool → ℝ → D8Row) (Δ : Bool → ℝ → D8JumpMatrix) : Prop where
  normal : ∀ i j (m : Fin 2), ∀ᵐ s ∂volume.restrict (A i).support,
    Tendsto (fun n => (H ((A i).point s+
      ((((e i*physicalMellinBankSign j)*k n:ℝ):ℂ)*I)*(A i).tangent s)).ofLp m)
      atTop (𝓝 ((r i j s).ofLp m))
  memLp : ∀ i j, MemLp (r i j) 2 (volume.restrict (A i).support)
  jump : ∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s ∈ (A i).support →
    r i true s = d8RowMul (r i false s) (1+Δ i s)

set_option maxHeartbeats 1250000 in
theorem d8NativeExteriorRay_pullback_same_sequence
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {a b ρ : ℝ}
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a
      (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ)
    (H : ℂ → ℂ × ℂ) (k : ℕ → ℝ) (r : Bool → Bool → ℝ → ℂ × ℂ)
    (Δ : Bool → ℝ → D8JumpMatrix)
    (hAE : ∀ᵐ s ∂volume.restrict (Ioi ρ),
      (∀ i j : Bool, Tendsto (fun n => H (physicalMellinTailPoint a b
        (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (r i j s))) ∧
      (∀ i : Bool, (![ (r i true s).1,(r i true s).2 ] : Fin 2 → ℂ) =
        (![ (r i false s).1,(r i false s).2 ] : Fin 2 → ℂ) ᵥ* (1+Δ i s)))
    (hLp : ∀ i j, MemLp (fun s => (r i j s).1) 2 (volume.restrict (Ioi ρ)) ∧
      MemLp (fun s => (r i j s).2) 2 (volume.restrict (Ioi ρ))) :
    let A := fun i => CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
      (d8NativeExteriorRayIndex E M R i)
    let e := fun i => d8StoppedContourOrientation circle kind (d8NativeExteriorRayIndex E M R i).1
    D8ExteriorNativeSequence A e (fun z => d8ExteriorPairRow (H z)) k
      (fun i j s => d8ExteriorPairRow (r i j (s+ρ))) (fun i s => Δ i (s+ρ)) := by
  intro A e
  have hAs (i : Bool) : (A i).support = Ioi (0:ℝ) := rfl
  let S (s : ℝ) := s+ρ
  have hMP : MeasurePreserving S (volume.restrict (Ioi (0:ℝ))) (volume.restrict (Ioi ρ)) :=
    d8NativeExteriorRay_shift_measurePreserving ρ
  have hPull := hMP.quasiMeasurePreserving.ae hAE
  refine ⟨?_,?_,?_⟩
  · intro i j m
    rw [hAs i]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))),hPull] with s hs ht
    have hZ (n : ℕ) :
        (A i).point s+((((e i*physicalMellinBankSign j)*k n:ℝ):ℂ)*I)*(A i).tangent s =
          physicalMellinTailPoint a b (physicalMellinBankSign i)
            (-physicalMellinBankSign j*k n) (s+ρ) :=
      d8NativeExteriorRay_signed_normal_eq E M R circle kind hTip hOut hRadius i j s (k n) hs
    have hh := ht.1 i j
    simp only [hZ]
    fin_cases m
    · simpa [S,d8ExteriorPairRow,Function.comp_def] using (continuous_fst.tendsto _).comp hh
    · simpa [S,d8ExteriorPairRow,Function.comp_def] using (continuous_snd.tendsto _).comp hh
  · intro i j
    rw [hAs i]
    exact d8ExteriorPairRow_memLp ((hLp i j).1.comp_measurePreserving hMP)
      ((hLp i j).2.comp_measurePreserving hMP)
  · intro i
    apply (ae_restrict_iff' (A i).support_measurable).mp
    rw [hAs i]
    exact hPull.mono fun s hs => congrArg (WithLp.toLp 2) (hs.2 i)

set_option maxHeartbeats 1400000 in
theorem actual_mellin_exterior_nativeRays_same_sequence_and_verticalDelta
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (MM : Bool → ι → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let ell := calibratedMellinLevel a u h R lam ε
    (∀ i, (E i).ρ = ρ) →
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
    let H := physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (v i j s+H₀ i (Z i s))
      D8ExteriorNativeSequence A e (fun z => d8ExteriorPairRow (H z)) k
        (fun i j s => d8ExteriorPairRow (r i j (s+ρ))) (fun i s => Δ i (s+ρ)) := by
  intro ε d ρ Kmax U ell hRadius DP hsolve HT HS γ g hMom A e Z H₀ Δ H
  obtain ⟨v,k,hk,hAE,hLp⟩ := actual_mellin_exterior_fourBank_sequence_and_verticalDelta
    (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq hq₁ hp t hX hDegree c DP hsolve HT HS hMom
  refine ⟨v,k,hk,?_⟩
  let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
    (Z i s) (v i j s+H₀ i (Z i s))
  have hBank : ∀ᵐ s ∂volume.restrict (Ioi ρ),
      (∀ i j : Bool, Tendsto (fun n => H (physicalMellinTailPoint a b
        (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (r i j s))) ∧
      (∀ i : Bool, (![ (r i true s).1,(r i true s).2 ] : Fin 2 → ℂ) =
        (![ (r i false s).1,(r i false s).2 ] : Fin 2 → ℂ) ᵥ* (1+Δ i s)) := by
    exact hAE
  exact d8NativeExteriorRay_pullback_same_sequence E MM RR circle kind
    hTip hOut hRadius H k r Δ hBank hLp

end Nuttall.DeficitI
