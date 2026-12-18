import Nuttall.DeficitICauchyActualStoppedLipBoundaryInputs
import Nuttall.DeficitICauchyActualStoppedLipClosedGuards
import Nuttall.DeficitICauchyActualClosedCollarUpperLevelOrdinary
import Nuttall.DeficitICauchyActualRadialParentUpperLevelOrdinary

/-! Same physical invocation of all the native lip receipts. The actual
frame gives the first exit, and the two physical ordinary local module
results are applied on this exact chart and Mellin/Szegő tube. No new
normal limits, H selectors, or representation are assumed. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensEndpointActualExit LensActualEndpointSupport
open OuterLog LowerEndpointGraph RightStripBoundary
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix

set_option autoImplicit false

set_option maxHeartbeats 3000000 in
theorem d8ActualStoppedLip_inputs_of_same_physical_supports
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
    (hChartA : ∀ tip, AnalyticOnNhd ℂ (Lc tip) (ball (0:ℂ) Q.R))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hCutSlit : ∀ tip, ∀ z∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      (D tip).Z z∉curvedCut b χ)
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
    let loSeam := d8ActualStoppedLensSeam E Q false
    let hiSeam := d8ActualStoppedLensSeam E Q true
    let rExit := fun tip j => ((E tip).collar j).start
    let model := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j
    let middle := fun right =>
      graphPoint (d8LipMiddleAbscissa rL (-rU) (g right (some false)) (g right none)
        (g right (some true))) '' Icc loSeam hiSeam
    d=4*(n:ℝ)*ε → 128≤d*a → PhaseData a b u h R lam ε →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight n t d)) →
    (∀ right, D8LipMiddleData (g right (some false)) (g right none) (g right (some true))
      loSeam rL (-rU) hiSeam) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (D false).Z (D true).Z ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (g right (some false)) (g right none) (g right (some true)) loSeam rL (-rU) hiSeam) →
    (∀ tip j, ∀ z∈model tip j, (D tip).Z z∈physicalCutTube (curvedCut b χ) (M*ρ)) →
    (∀ right, ∀ z∈middle right, z∈physicalCutTube (curvedCut b χ) (M*ρ) \ curvedCut b χ) →
    (∀ right j, let W' := W right (.inr j)
      CauchyPhysicalGraphHeightBudget W'.parentPoint (g right j) W'.parentLength (lo j) (hi j)
        (heightV right j)) →
    (∀ tip right, let S := (E tip).analyticSource (.inr (some (endpointLensUpper tip right)))
      normals S (if tip then -1 else 1) right ∧ MemLp (v right false S) 2 (volume.restrict S.support)) ∧
    (∀ (right : Bool) (j : D8StoppedLipParent)
        (k : Fin (d8StoppedArcParents E N W (.inr (right,j))).count),
      let S := A ⟨.inr (right,j),k⟩
      let dir : ℝ := match j with
        | .inl (tip,_) => if tip then -1 else 1
        | .inr _ => 1
      normals S dir right ∧ MemLp (v right false S) 2 (volume.restrict S.support)) := by
  intro ε ell raw H A v normals w yL yU lL aL rL lU aU rU g lo hi
    loSeam hiSeam rExit model middle hd hA hPhase hInt hJ hLabels hTubeModel hTubeMiddle hGeo
  subst d
  have C' (tip : Bool) : Chart Q (E tip).chart.tip (fun z => Lc tip (z-(E tip).chart.tip))
      (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip) := by
    rw [←funext (hF tip)]
    exact C tip
  have hRay (tip j : Bool) (t' : ℝ) :
      (E tip).chart.point j t'=(D tip).Z (lensRay j t') := by
    rw [CauchyLensEndpointChart.point,hZ tip,airyDirection_mul_eq_lensRay]
  have hStarts (tip j : Bool) : 0<rExit tip j ∧ rExit tip j≤Q.C₁*ρ := by
    let P := (E tip).collar j
    have hMin : 0≤rExit tip j := P.start_mem.1
    have hMax : rExit tip j≤Q.C₁*ρ := by
      have h := P.regular.ordered
      change rExit tip j≤((E tip).collar j).stop at h
      rwa [hCollarStop tip j] at h
    have hJoin := (E tip).join j
    change (E tip).chart.point P.side (rExit tip j) =
      cauchyCirclePoint (E tip).chart.tip (E tip).o (E tip).ρ
        (cauchyLensCircleCut (E tip).α (E tip).β ((E tip).node j)) at hJoin
    rw [show P.side=j from (E tip).side j,hRay] at hJoin
    have hRad : ‖(D tip).Z (lensRay j (rExit tip j))-(E tip).chart.tip‖=ρ := by
      rw [hJoin,←hρE tip]
      exact cauchyCirclePoint_norm_sub_center (E tip).o_unit (E tip).ρ_pos.le (E tip).chart.tip _
    have hPos : 0<rExit tip j := by
      refine lt_of_le_of_ne hMin ?_
      intro hZero
      have hZeroRay : lensRay j (0:ℝ)=0 := by
        rw [←airyDirection_mul_eq_lensRay,Complex.ofReal_zero,mul_zero]
      rw [←hZero,hZeroRay,(C tip).zero,sub_self,norm_zero] at hRad
      exact hρ.1.ne hRad
    exact ⟨hPos,hMax⟩
  have hEnd := (hStop₀ false false).trans (hStop false false).le
  have hLower' : -b≤((E false).chart.Z (-(Q.t₀:ℂ))).im := hCL ▸ hLower
  have hUpper' : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤b := hCU ▸ hUpper
  have hGuard := d8ActualStoppedLip_closed_guards_of_same_physical_data E N Q F F₁ F₂
    (fun tip => (D tip).Z) (fun tip => (D tip).Z₁) a b ρ M χ C hTip hρ.1 (hρ.1.trans hρb)
    hDepth hSmall hEnds hLower' hUpper' rExit stop hRay (fun _ _ => rfl) hCollarStop hStarts
    hEnd (fun tip right => (hStop tip right).le)
    (fun right => g right (some false)) (fun right => g right none) (fun right => g right (some true))
    rL (-rU) hCutSlit hJ hLabels hTubeModel hTubeMiddle
  have hOrdCollar (tip right : Bool) :=
    d8ActualClosedCollar_upperLevel_ordinary (R:=R) (lam:=lam) hn t hX c E Q
      (fun tip => (D tip).Z) tip right rExit (D tip) (C' tip) (hZ tip) rfl hRay
      (fun _ _ => rfl) hCollarStop (hTip tip) (hρE tip) hρ hρb hdhi hLarge hDepth (hChartA tip)
      hu hh ha hb₂ hDegree hχc hEnds hRight (hCutSlit tip) HT HS rfl hA hInt
      (hTubeModel tip (endpointLensUpper tip right))
  have hOrdRadial (tip right par : Bool) :=
    PhysicalEndpointInverseCertificate.actual_radial_parent_upper_level_ordinary
      (R:=R) (lam:=lam) hn t hX c Q tip right par (D tip) (C' tip) (hTip tip)
      hρ hρb hSmall hdlo hdhi hLarge hDepth (hStop₀ tip right) (hStop tip right)
      (hStarts tip (endpointLensUpper tip right)).1 (hStarts tip (endpointLensUpper tip right)).2
      (hChartA tip) hu hh ha hb₂ hDegree hχc hEnds hRight (hCutSlit tip) HT HS
      rfl hA hPhase hInt (hTubeModel tip (endpointLensUpper tip right))
  exact d8ActualStoppedLip_inputs_of_closed_guards (R:=R) (lam:=lam) E Q F F₁ F₂ Lc N W hn t hX c D C hZ hF
    hρ hρb hρE hDepth hWidth hOrder hTips hCL hCU hLower hUpper hAxis hdlo hdhi hLarge hSmall
    hClear hCollarStop stop hStop₀ hStop hStopHeight hW hu hh ha hb₂ hDegree hχc hEnds hRight hχ
    HT HS heightV κ hκ rfl hA hInt hGuard.1 hGuard.2 hGeo hOrdCollar hOrdRadial

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedLip_inputs_of_same_physical_supports
