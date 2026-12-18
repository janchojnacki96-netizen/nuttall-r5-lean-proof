import Nuttall.DeficitICauchyActualStoppedHNativeCollarSequence
import Nuttall.DeficitICauchyActualStoppedHNativeRadialSequence
import Nuttall.DeficitICauchyActualStoppedMiddleSequence
import Nuttall.DeficitICauchyActualStoppedLipBankLp
import Nuttall.DeficitICauchyActualMiddleParentRawContinuity

/-! All finite opened-lip bank inputs on the same native physical W.
The closed-source guards are those already proved for the actual
physical carriers. The collar and radial parent ordinary limits
are the exact local physical inputs, not assumptions on global H.
This file does not dispatch any circle/ray or assert hRep. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend OuterLog LowerEndpointGraph
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 3000000 in
theorem d8ActualStoppedLip_inputs_of_closed_guards
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lc : Bool → ℂ→ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    {n p : ℕ} (hn : 0<n) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam d ρ δ Kmax M Xr L η B Gcap dlo dhi : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ)
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lc tip) Q.R Q.S dlo dhi Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hF : ∀ tip z, F tip z=Lc tip (z-(E tip).chart.tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hρE : ∀ tip, (E tip).ρ=ρ)
    (hDepth : Q.V*Q.S≤b) (hWidth : ρ<d8AxisFixedWidth Q)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hTips : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hCL : (E false).chart.tip.im= -b) (hCU : (E true).chart.tip.im=b)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    (hAxis : ∀ tip, ∀ r∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im=(E tip).chart.Z (-(r:ℂ)))
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁) (hSmall : 2*Q.c₁≤Q.C₁)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hCollarStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    (stop : Bool→Bool→ℝ)
    (hStop₀ : ∀ tip right, 2*(Q.C₁*ρ) ≤ stop tip right)
    (hStop : ∀ tip right, stop tip right<Q.upper)
    (hStopHeight : ∀ tip right, ((E tip).chart.Z
      (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam E Q tip)
    (hW : ∀ right tip par, (W right (.inl (tip,par))).StoppedRadialLiteral (D tip)
      (endpointLensUpper tip right) par ρ Q.c₁ Q.C₁ (stop tip right))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (n:ℝ)*lam=(p:ℝ))
    (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hχ : ∀ y∈Ioo (-b) b, DifferentiableAt ℝ χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    {U V T : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V T)
    (heightV : Bool→Option Bool→ℝ) (κ : ℕ→ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let ell := upperVerticalGConstant a u h R lam ε
    let raw := d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N W)
    let guard (x : ℂ) := x∈physicalCutTube (curvedCut b χ) (M*ρ) ∧
      x∉curvedCut b χ ∧ x∉range (physicalMomentPoint a b χ)
    let v (right bank : Bool) (S : CauchyAnalyticSource) (s : ℝ) :=
      raw (if bank then (if right then some false else none) else (if right then none else some true)) (S.point s)
    let normals (S : CauchyAnalyticSource) (dir : ℝ) (right : Bool) : Prop :=
      ∀ bank : Bool, ∀ k : Fin 2, ∀ᵐ s ∂volume.restrict S.support,
        Tendsto (fun m => (H (S.point s+
          ((((dir*(if bank then (1:ℝ) else -1))*κ m:ℝ):ℂ)*Complex.I)*S.tangent s)).ofLp k)
          atTop (𝓝 ((v right bank S s).ofLp k))
    let w := d8AxisFixedWidth Q
    let yL := ((E false).chart.Z (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let g (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => joinedPhysical lL rL aL w ρ right χ
        (d8ActualOldHorizontalBank Q (E false).chart.Z false right ρ)
      | none => fun y => χ y+sideSign right*ρ
      | some true => fun y => joinedPhysical lU rU aU w ρ right (fun y => χ (-y))
        (fun y => d8ActualOldHorizontalBank Q (E true).chart.Z true right ρ (-y)) (-y)
    let lo (j : Option Bool) : ℝ := match j with
      | some false => lL
      | none => rL
      | some true => -rU
    let hi (j : Option Bool) : ℝ := match j with
      | some false => rL
      | none => -rU
      | some true => -lU
    d=4*(n:ℝ)*ε → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight n t d)) →
    (∀ tip right, ∀ x∈((E tip).analyticSource (.inr (some (endpointLensUpper tip right)))).closedSource,
      guard x) →
    (∀ right j, ∀ x∈(N right j).closedSource, guard x) →
    (∀ right j, let W' := W right (.inr j)
      CauchyPhysicalGraphHeightBudget W'.parentPoint (g right j) W'.parentLength (lo j) (hi j)
        (heightV right j)) →
    (∀ tip right, let P := (E tip).collar (endpointLensUpper tip right)
      ∀ s∈Ioo 0 P.len, P.physicalExteriorHNormalJump n p a b u h R lam d ε χ c ell
        (E tip).chart.tip (Lc tip) tip right s) →
    (∀ (tip right par : Bool),
      let j := endpointLensUpper tip right
      let r₀ := Q.C₁*ρ
      let α := if par then 2*r₀ else r₀
      let β := if par then stop tip right else 2*r₀
      let ψ := fun x => (D tip).Z (lensTransition ρ Q.c₁ Q.C₁ j x)
      let z := d8PhysicalLensTurnD (D tip).Z₁ ρ Q.c₁ Q.C₁ j
      let P := cauchyCurveArclengthParam ψ z α (r₀/2) Q.S
      let V := cauchyCurveArclengthTangent z α (r₀/2) Q.S
      let Hloc := d8EndpointUpperLevelH n p a b u h R lam d ε χ c (E tip).chart.tip (Lc tip)
        (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁))
      let dir : ℝ := if tip then -1 else 1
      let tag (τ : ℝ) := if τ=1 then (if right then some false else none)
        else (if right then none else some true)
      ∀ x∈Ioo 0 (cauchyCurveArclength z α β), ∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun r => Hloc (openedLipPhysicalNormal (P x) (V x) (dir*τ) r))
          (𝓝[>] (0:ℝ)) (𝓝 (raw (tag τ) (P x)))) →
    (∀ tip right, let S := (E tip).analyticSource (.inr (some (endpointLensUpper tip right)))
      normals S (if tip then -1 else 1) right ∧ MemLp (v right false S) 2 (volume.restrict S.support)) ∧
    (∀ (right : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N W (.inr (right,j))).count),
      let S := A ⟨.inr (right,j),k⟩
      let dir : ℝ := match j with
        | .inl (tip,_) => if tip then -1 else 1
        | .inr _ => 1
      normals S dir right ∧ MemLp (v right false S) 2 (volume.restrict S.support)) := by
  intro ε ell raw H A guard v normals w yL yU lL aL rL lU aU rU g lo hi
    hd hA hInt hGuardCollar hGuardCont hGeo hOrdCollar hOrdRadial
  have hb := hρ.1.trans hρb
  have hFin := d8ActualStoppedLip_negativeBank_memLp (R := R) E N W hn t hX c ell
    hu hh hb hρ.1.le ha hb₂ hDegree hχc hEnds hRight HT HS
    hd hA hInt hGuardCollar hGuardCont
  have C' (tip : Bool) : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (D tip).Z₁ (sideSign tip) := by rw [hZ tip]; exact C tip
  have CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false)
      (E false).chart.Z (D false).Z₁ (-1) := C' false
  have CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true)
      (E true).chart.Z (D true).Z₁ 1 := C' true
  have hRaw (right : Bool) (j : Option Bool) (z : ℂ) (hz : z∈(N right (.inr j)).closedSource)
      (r : Option Bool) : ContinuousAt (raw r) z := by
    obtain ⟨hTube,hCut,hSource⟩ := hGuardCont right (.inr j) z hz
    exact d8ActualMellinLipRawRow_continuousAt_of_tube (R:=R) hn t hX c ell r
      hu hh hb hρ.1.le ha hb₂ hDegree hχc hEnds hRight HT HS hTube hCut hSource hd hA hInt
  have hMid := d8ActualStoppedH_middle_native_sequence_and_jump E Q F F₁ F₂
    (fun tip => (D tip).Z₁) n p a b u h R lam d ε ρ χ c ell N W heightV CL CU
    hCL hCU hDepth hρ hρE hWidth hLower hUpper hAxis hχ κ hκ hGeo hRaw
  refine ⟨?_,?_⟩
  · intro tip right S
    have HH := d8ActualStoppedH_native_collar_sequence_and_jump E Q F F₁ F₂
      n p a b u h R lam d ε ρ χ c ell tip right (D tip) (C tip) (hZ tip) (hF tip)
      hOrder hρ hρE hρb (hTips tip) hDepth hdhi hLarge hClear κ hκ
      (hCollarStop tip (endpointLensUpper tip right)) (hOrdCollar tip right)
    refine ⟨?_,hFin.1 tip right⟩
    intro bank k
    cases bank
    · exact HH.2.1 k
    · exact HH.1 k
  · intro right j k S dir
    rcases j with ⟨tip,par⟩|j
    · have HH := d8ActualStoppedH_native_radial_sequence_and_jump E Q F F₁ F₂
        n p a b u h R lam d ε ρ χ c tip right par (D tip) (C tip) (hZ tip) (hF tip)
        hOrder hρ hρE hρb (hTips tip) hDepth hdlo hdhi hLarge hSmall hClear
        (hStop₀ tip right) (hStop tip right) (fun _ => hStopHeight tip right)
        (W right (.inl (tip,par))) (hW right tip par) κ hκ (hOrdRadial tip right par) k
      refine ⟨?_,hFin.2 right (.inl (tip,par)) k⟩
      intro bank i
      cases bank
      · exact HH.2.1 i
      · exact HH.1 i
    · have HH := hMid right j k
      refine ⟨?_,hFin.2 right (.inr j) k⟩
      intro bank i
      cases bank
      · change ∀ᵐ s ∂volume.restrict S.support,
          Tendsto (fun m => (H (S.point s+
            ((((1:ℝ)*(-1)*κ m:ℝ):ℂ)*Complex.I)*S.tangent s)).ofLp i)
            atTop (𝓝 ((raw (if right then none else some true) (S.point s)).ofLp i))
        simpa only [one_mul,neg_one_mul] using HH.2.1 i
      · change ∀ᵐ s ∂volume.restrict S.support,
          Tendsto (fun m => (H (S.point s+
            ((((1:ℝ)*1*κ m:ℝ):ℂ)*Complex.I)*S.tangent s)).ofLp i)
            atTop (𝓝 ((raw (if right then some false else none) (S.point s)).ofLp i))
        simpa only [one_mul] using HH.1 i

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedLip_inputs_of_closed_guards
