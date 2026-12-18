import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitICauchyActualStoppedDelta
import Nuttall.DeficitICauchyActualStoppedHCircleSequence
import Nuttall.DeficitICauchyNativeExteriorRaySequence

/-! The physical bank functions of one literal stopped H on one native
refinement. The genuine exterior sequence chooses κ; the verified ordinary
finite-cell limits are evaluated on that κ. This module does not construct
any geometric or ordinary-limit premise and does not assert hRep. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open CurvedRoot LowerEndpointGraph OuterReflection Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

def d8ActualStoppedCircleBankRow
    (F : Bool → ℂ→ℂ) (circle : Bool→ℝ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (tip bank : Bool) (z : ℂ) : D8Row :=
  let φ := fun w : ℂ => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
  let P := if tip then PU else lowerParametrixReflection PU
  let S := physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
    n p a b u h R lam d ε χ c ell z
  let N := (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
  WithLp.toLp 2 (if circle tip*physicalMellinBankSign bank=1 then S ᵥ* (P z)⁻¹ else S ᵥ* N⁻¹)

def d8ActualStoppedLipBankRow
    (n p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (right bank : Bool) (z : ℂ) : D8Row :=
  d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    (if bank then (if right then some false else none) else (if right then none else some true)) z

def d8ActualStoppedBankRow
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : D10NativeParentFamily) (W : D8StoppedArcRefinement N)
    (F : Bool → ℂ→ℂ) (circle : Bool→ℝ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (ray : Bool→Bool→ℝ→D8Row) (bank : Bool)
    (i : D8StoppedArcIndex E N W) (s : ℝ) : D8Row :=
  let z := (d10StoppedSource E N W i).point s
  match i.1 with
  | .inl (tip,.inl _) =>
    d8ActualStoppedCircleBankRow F circle n p a b u h R lam d ε ρ χ c ell tip bank z
  | .inl (tip,.inr none) => ray tip bank s
  | .inl (tip,.inr (some j)) =>
    d8ActualStoppedLipBankRow n p a b u h R lam d ε χ c ell (Bool.xor tip j) bank z
  | .inr (right,_) => d8ActualStoppedLipBankRow n p a b u h R lam d ε χ c ell right bank z

set_option maxHeartbeats 1700000 in
theorem d8ActualStoppedBankRow_native_trace_fields
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : D10NativeParentFamily) (W : D8StoppedArcRefinement N)
    (Q : Scales) (F : Bool → ℂ→ℂ) (circle : Bool→ℝ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (κ : ℕ→ℝ) (ray : Bool→Bool→ℝ→D8Row) :
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction
    let ori := d10StoppedOrientation (E := E) (N := N) (R := W) circle kind
    let probe := d10StoppedProbe (E := E) (N := N) (R := W) circle kind
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let Δ := d8ActualStoppedDelta E N W circle (F true) n a b u h R lam d ε ρ χ
    let bank := d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell ray
    let CBank := d8ActualStoppedCircleBankRow F circle n p a b u h R lam d ε ρ χ c ell
    let LBank := d8ActualStoppedLipBankRow n p a b u h R lam d ε χ c ell
    let normals (S : CauchyAnalyticSource) (e : ℝ) (v : Bool→ℝ→D8Row) : Prop :=
      ∀ j : Bool, ∀ k : Fin 2, ∀ᵐ s ∂volume.restrict S.support,
        Tendsto (fun m => (H (S.point s+
          ((((e*physicalMellinBankSign j)*κ m:ℝ):ℂ)*Complex.I)*S.tangent s)).ofLp k)
          atTop (𝓝 ((v j s).ofLp k))
    D8ExteriorNativeSequence (fun tip => A (d8NativeExteriorRayIndex E N W tip))
      (fun tip => ori (d8NativeExteriorRayIndex E N W tip)) H κ ray
      (fun tip => Δ (d8NativeExteriorRayIndex E N W tip)) →
    (∀ tip (j : Fin 24),
      let S := (E tip).analyticSource (.inl j)
      let v bank s := CBank tip bank (S.point s)
      normals S (circle tip) v ∧ MemLp (v false) 2 (volume.restrict S.support) ∧
      (∀ᵐ s ∂volume.restrict S.support,
        v true s=d8RowMul (v false s)
          (1+actualD7CircleDelta (n:ℝ) ρ a b d χ (F true)
            (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)) (!tip)
            (decide (circle tip=1)) (S.point s)))) →
    (∀ tip right,
      let S := (E tip).analyticSource (.inr (some (endpointLensUpper tip right)))
      let v bank s := LBank right bank (S.point s)
      normals S (if tip then -1 else 1) v ∧ MemLp (v false) 2 (volume.restrict S.support)) →
    (∀ (right : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N W (.inr (right,j))).count),
      let i : D8StoppedArcIndex E N W := ⟨.inr (right,j),k⟩
      let S := A i
      let v bank s := LBank right bank (S.point s)
      normals S (ori i) v ∧ MemLp (v false) 2 (volume.restrict S.support)) →
    (∀ i, MemLp (bank false i) 2 (volume.restrict (A i).support)) ∧
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun m => (H (probe 1 (κ m) i s)).ofLp k)
        atTop (𝓝 ((bank true i s).ofLp k))) ∧
    (∀ i k, ∀ᵐ s ∂volume.restrict (A i).support,
      Tendsto (fun m => (H (probe (-1) (κ m) i s)).ofLp k)
        atTop (𝓝 ((bank false i s).ofLp k))) ∧
    (∀ i, ∀ᵐ s ∂(volume : Measure ℝ), s∈(A i).support →
      bank true i s=d8RowMul (bank false i s) (1+Δ i s)) := by
  intro A kind ori probe H Δ bank CBank LBank normals hRay hCircle hCollar hLip
  have hLJ (right : Bool) (z : ℂ) :
      LBank right true z=d8RowMul (LBank right false z)
        (1+d8ActualMellinLipDelta n a b u h R lam d ε χ z) := by
    have hh := d8ActualMellinLipRawRows_jump n p a b u h R lam d ε χ c ell z (!right)
    cases right <;> simpa [LBank,d8ActualStoppedLipBankRow] using hh
  have hFinNormals (i : D8StoppedArcIndex E N W) :
      normals (A i) (ori i) (fun j s => bank j i s) ∧
      MemLp (bank false i) 2 (volume.restrict (A i).support) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s∈(A i).support →
        bank true i s=d8RowMul (bank false i s) (1+Δ i s)) := by
    rcases i with ⟨⟨tip,piece⟩|⟨right,j⟩,k⟩
    · rcases piece with j|(_|j)
      · obtain ⟨hN,hF,hJ⟩ := hCircle tip j
        exact ⟨hN,hF,(ae_restrict_iff' ((E tip).analyticSource (.inl j)).support_measurable).mp hJ⟩
      · exact ⟨hRay.normal tip,hRay.memLp tip false,hRay.jump tip⟩
      · let r := Bool.xor tip j
        have he : endpointLensUpper tip r=j := by cases tip <;> cases j <;> rfl
        have H := hCollar tip r
        dsimp only at H
        rw [he] at H
        exact ⟨H.1,H.2,ae_of_all _ fun s _ => hLJ r (((E tip).analyticSource (.inr (some j))).point s)⟩
    · exact ⟨(hLip right j k).1,(hLip right j k).2,
        ae_of_all _ fun s _ => hLJ right ((A ⟨.inr (right,j),k⟩).point s)⟩
  refine ⟨fun i => (hFinNormals i).2.1,?_,?_,fun i => (hFinNormals i).2.2⟩
  · intro i k
    exact (hFinNormals i).1 true k
  · intro i k
    exact (hFinNormals i).1 false k

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedBankRow_native_trace_fields
