import Nuttall.DeficitID10ActualFirstOrderStoppedBoundary
import Nuttall.DeficitID10ActualFirstOrderStoppedJumpFields

/-! Apply the checked quantitative W to the unchanged original
native contour, constructing its eight jump inputs first. All
rank and radius cuts precede the physical point and coefficient. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open OuterLog LowerEndpointGraph RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds EndpointPositivity
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterReflection OuterPhysicalPrefactor PhysicalPhaseAdapter Airy Airy.Saddle
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

private theorem d10StoppedW_recenter {A B : ℂ} {F : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (h : A = B) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B F r s dlo dhi K,
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ := by
  subst B
  exact ⟨D,rfl,rfl⟩

/-- The exact W result for one coefficient, with the same native
source, circle orientation, common sequence and literal H. -/
def D10StoppedBoundaryAtCoefficient
    (Q : Scales) (n p : ℕ) (a b u h R lam d ε ρ β : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (E : Bool → CauchyLensEndpointAssemblyData) (F : Bool → ℂ → ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (Sasm : Set ℂ) (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W))
    (c : Fin p → ℂ) : Prop :=
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction

    let Δ := d8ActualStoppedDelta E N W circle (F true) n a b u h R lam d ε ρ χ
    let Z (tip : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign tip) 0 s
    let Y₂ (tip : Bool) := physicalMellinY₂HeightPart n p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign tip))
    let rayRow (vR : Bool→Bool→CauchyArcL2) (tip bank : Bool) (s : ℝ) : D8Row :=
      d8ExteriorPairRow (physicalMellinExteriorRowWithY₂ n p a b u h R lam d ε χ c ell
        (Z tip (s+ρ)) (vR tip bank (s+ρ)+Y₂ tip (Z tip (s+ρ))))
    ∃ (vR : Bool→Bool→CauchyArcL2) (κ : ℕ→ℝ)
      (J : D10NativeBoundaryData E N W (n:ℝ) ρ β Sasm H),
      D8ExteriorNativeSequence (fun tip => A (d8NativeExteriorRayIndex E N W tip))
        (fun tip => d10StoppedOrientation circle kind (d8NativeExteriorRayIndex E N W tip))
        H κ (rayRow vR) (fun tip => Δ (d8NativeExteriorRayIndex E N W tip)) ∧
      J.circle=circle ∧ J.kind=kind ∧ J.T=T₀ ∧ J.κ=κ ∧
      J.Hplus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) true ∧
      J.Hminus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) false ∧ J.Δ=Δ

/-- The physical budget and tube results have no coefficient input.
Only the final continuation uses the literal coefficient moments. -/
def D10StoppedBoundaryReceiptsAtPoint
    (Q : Scales) (n p : ℕ) (t a b u h R lam d ε ρ β : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (Cbox Ebox δ Kmax L M : ℝ)
    (E : Bool → CauchyLensEndpointAssemblyData) (F : Bool → ℂ → ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    (Zc : Bool → ℂ → ℂ) (circle : Bool → ℝ) (Sasm : Set ℂ)
    (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W)) : Prop :=
    let Gcap := physicalSzegoValueCap δ Kmax
    let bmin := endpointBMin Cbox Ebox
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    (let Kc := 2*Real.exp (szegoInfinityExponentCap Gcap L)*
       Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax Cbox))
     let κc := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
       bmin (endpointRMax Cbox)/(Q.U*Q.V)^(3/2:ℝ)
     D7CircleBudget (n:ℝ) ρ κc ε Q.V⁻¹ Kc (Real.exp (Gcap/2)) (Real.exp Gcap)) ∧
    (∀ tip j, ∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j,
      Zc tip l ∈ U) ∧
    (∀ right, ∀ z ∈ graphPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) ''
      Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      z ∈ U \ curvedCut b χ) ∧
    (∀ c : Fin p → ℂ,
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight n t d)) →
    (let γ := physicalMomentPoint a b χ
     let f := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight n d ε)
     ∀ j < p, Integrable (fun y => (γ y)^j*f y) ∧ (∫ y, (γ y)^j*f y)=0) →
    D10StoppedBoundaryAtCoefficient Q n p a b u h R lam d ε ρ β χ ell E F N W circle Sasm T₀ c)

private theorem d10StoppedW_tipSeparation (E : Bool → CauchyLensEndpointAssemblyData)
    {b : ℝ} (hCL : (E false).chart.tip.im = -b) (hCU : (E true).chart.tip.im = b)
    (tip : Bool) : 2*b ≤ ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ := by
  have H' := Complex.abs_im_le_norm ((E tip).chart.tip-(E (!tip)).chart.tip)
  cases tip
  · simp only [Bool.not_false,Complex.sub_im,hCL,hCU] at H'
    exact (by linarith only [neg_le_abs (-(b)-b)] : 2*b ≤ |-(b)-b|).trans H'
  · simp only [Bool.not_true,Complex.sub_im,hCU,hCL] at H'
    exact (by linarith only [le_abs_self (b-(-b))] : 2*b ≤ |b-(-b)|).trans H'

private theorem d10StoppedW_endpointBankInvolution (tip j : Bool) :
    endpointLensUpper tip (endpointLensUpper tip j) = j := by
  cases tip <;> cases j <;> rfl

/-- Fixed before the rank, physical point or coefficient. -/
structure D10StoppedWScales where
  Q : Scales
  Xr : ℝ
  δ : ℝ
  L : ℝ
  M : ℝ
  dlo : ℝ
  dhi : ℝ
  rFix : ℝ
  Cnum : ℝ
  Bnum : ℝ
  hFix : 0 < rFix
  hL : 0 ≤ L
  hdlo : 0 < dlo
  hdhi : 0 < dhi
  hSmall : 2*Q.c₁ ≤ Q.C₁
  hLarge : 2*dhi ≤ Q.C₁
  hU : Q.U = (10/9:ℝ)*dhi
  hV : Q.V = ((8/9:ℝ)*dlo)⁻¹
  hME : 2*Q.V*Q.C₁ < M
  hMM : max (Q.c₁/Q.m) 1 < M

namespace D10StoppedWScales

abbrev Cbox : ℝ := (9/4:ℝ)-2*Real.log 2
abbrev Ebox : ℝ := mellinEpsilonUpper 1400
abbrev bmin : ℝ := endpointBMin Cbox Ebox
abbrev B₀ : ℝ := endpointRMax Cbox
abbrev Kmax (S : D10StoppedWScales) : ℝ := S.Xr+B₀
abbrev Gcap (S : D10StoppedWScales) : ℝ := physicalSzegoValueCap S.δ S.Kmax
abbrev cE (S : D10StoppedWScales) : ℝ := endpointSupportDecayConstant S.Q.V S.Q.c₁ S.Q.C₁
abbrev cV : ℝ := exteriorRayDecayCoeff (endpointUMin Cbox) (2*B₀) bmin B₀/4
abbrev slack (S : D10StoppedWScales) (cM : ℝ) : ℝ := min (min S.cE cM) (cV/2)

end D10StoppedWScales

/-- The physical quantities at the actual Mellin point; no contour,
coefficient or representative is part of this record. -/
structure D10StoppedWPoint (n p : ℕ) (t : ℝ) where
  hn : 0 < n
  hp : 0 < p
  ht : 0 ≤ t
  hX : 0 < thetaScale t
  a : ℝ
  b : ℝ
  u : ℝ
  h : ℝ
  R : ℝ

namespace D10StoppedWPoint

variable {n p : ℕ} {t : ℝ}

abbrev lam (_ : D10StoppedWPoint n p t) : ℝ := (p:ℝ)/(n:ℝ)
abbrev ε (P : D10StoppedWPoint n p t) : ℝ := (mellinW n (thetaScale t) P.hn P.hX)⁻¹
abbrev d (P : D10StoppedWPoint n p t) : ℝ := 4*(n:ℝ)*P.ε
abbrev ρ (_ : D10StoppedWPoint n p t) : ℝ := 1/(Real.log (n:ℝ))^2
abbrev par (P : D10StoppedWPoint n p t) : PhaseParameterVector :=
  ![P.a,P.b,P.u,P.h,P.R,P.lam,P.ε]
abbrev cut (P : D10StoppedWPoint n p t) (S : D10StoppedWScales) : ℝ→ℝ :=
  supportCut P.par S.Xr
abbrev level (P : D10StoppedWPoint n p t) : ℂ := upperVerticalGConstant P.a P.u P.h P.R P.lam P.ε
abbrev phase (P : D10StoppedWPoint n p t) (S : D10StoppedWScales) (z : ℂ) : ℂ :=
  phaseWithRoot P.a P.u P.h P.R P.lam P.ε z (curvedRoot P.a P.b (P.cut S) z)
abbrev Lc (P : D10StoppedWPoint n p t) (tip : Bool) : ℂ → ℂ :=
  supportChart P.par (sideSign tip)

end D10StoppedWPoint

structure D10StoppedWPhysicalReceipts
    (S : D10StoppedWScales) {n p : ℕ} {t : ℝ} (P : D10StoppedWPoint n p t) : Prop where
  hDom : P.par ∈ saddleParamDomain D10StoppedWScales.Cbox D10StoppedWScales.Ebox
  hSolve : 2/P.R = 1+P.ε*(Real.log P.u+1-D10StoppedWScales.Cbox)
  hda : 128 ≤ P.d*P.a
  HT : PhysicalCutTubeClearance P.a S.δ S.Kmax P.d P.ρ S.M 128 (curvedCut P.b (P.cut S))
  HS : SzegoLocalTubeData P.a P.b S.Xr S.L (S.δ/2) (physicalSzegoDerivativeCap S.δ)
    S.Gcap (P.cut S) (deriv (P.cut S)) (weightLog P.d)
    (physicalCutTube (curvedCut P.b (P.cut S)) (S.M*P.ρ))
    (physicalWeightLogDomain P.d) (physicalSzegoGuard P.a)

/-- Data only. The operator is on the original native RR, and the
chart certificate is indexed by that very frame's actual tip. -/
structure D10StoppedWNative
    (S : D10StoppedWScales) {n p : ℕ} {t : ℝ} (P : D10StoppedWPoint n p t) where
  E : Bool → CauchyLensEndpointAssemblyData
  F : Bool → ℂ → ℂ
  F₁ : Bool → ℂ → ℂ
  F₂ : Bool → ℂ → ℂ
  N : Bool → D8StoppedLipParent → CauchyAnalyticSource
  W : D8StoppedArcRefinement N
  D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (P.Lc tip)
    S.Q.R S.Q.S S.dlo S.dhi S.Q.K
  Vm : Option Bool → ℝ
  stop : Bool → Bool → ℝ
  circle : Bool → ℝ
  Sasm : Set ℂ
  T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W)

namespace D10StoppedWNative

variable {S : D10StoppedWScales} {n p : ℕ} {t : ℝ} {P : D10StoppedWPoint n p t}

abbrev Z (G : D10StoppedWNative S P) (tip : Bool) : ℂ → ℂ := (G.D tip).Z
abbrev A (G : D10StoppedWNative S P) := d10StoppedSource G.E G.N G.W
abbrev kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection :=
  fun _ => d8StoppedLipParent_direction
abbrev yL (G : D10StoppedWNative S P) : ℝ := (G.Z false (-(S.Q.t₀:ℂ))).im
abbrev yU (G : D10StoppedWNative S P) : ℝ := ((d8ConjugateChartFn (G.Z true)) (-(S.Q.t₀:ℂ))).im
abbrev lL (G : D10StoppedWNative S P) : ℝ := G.yL+d8AxisFixedWidth S.Q
abbrev rL (G : D10StoppedWNative S P) : ℝ := G.yL+4*d8AxisFixedWidth S.Q
abbrev lU (G : D10StoppedWNative S P) : ℝ := G.yU+d8AxisFixedWidth S.Q
abbrev rU (G : D10StoppedWNative S P) : ℝ := G.yU+4*d8AxisFixedWidth S.Q
abbrev gL (G : D10StoppedWNative S P) (right : Bool) : ℝ→ℝ :=
  joinedPhysical G.lL G.rL (G.yL+2*d8AxisFixedWidth S.Q) (d8AxisFixedWidth S.Q) P.ρ right (P.cut S)
    (d8ActualOldHorizontalBank S.Q (G.Z false) false right P.ρ)
abbrev gC (S : D10StoppedWScales) (P : D10StoppedWPoint n p t) (right : Bool) (y : ℝ) : ℝ :=
  P.cut S y+sideSign right*P.ρ
abbrev gU (G : D10StoppedWNative S P) (right : Bool) (y : ℝ) : ℝ :=
  joinedPhysical G.lU G.rU (G.yU+2*d8AxisFixedWidth S.Q) (d8AxisFixedWidth S.Q) P.ρ right
    (fun t => P.cut S (-t)) (fun t => d8ActualOldHorizontalBank S.Q (G.Z true) true right P.ρ (-t)) (-y)

end D10StoppedWNative

/- Existing receipts on one chosen physical native bundle. Their
types are elaborated field by field, not under a dependent theorem telescope. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
structure D10StoppedWNativeReceipts
    (S : D10StoppedWScales) {n p : ℕ} {t : ℝ}
    (P : D10StoppedWPoint n p t) (G : D10StoppedWNative S P) : Prop where
  DC : ∀ tip, Chart S.Q (G.E tip).chart.tip (G.F tip) (G.F₁ tip) (G.F₂ tip)
    (G.D tip).Z (G.D tip).Z₁ (sideSign tip)
  hZ : ∀ tip, (G.E tip).chart.Z = (G.D tip).Z
  hF : ∀ tip z, G.F tip z = P.Lc tip (z-(G.E tip).chart.tip)
  hChartA : ∀ tip, AnalyticOnNhd ℂ (P.Lc tip) (ball (0:ℂ) S.Q.R)
  hTip : ∀ tip, (G.E tip).chart.tip = supportTip P.par (sideSign tip)
  hCutSlit : ∀ tip, ∀ z ∈ closedBall (0:ℂ) S.Q.S ∩ Complex.slitPlane,
    (G.D tip).Z z ∉ curvedCut P.b (P.cut S)
  hρE : ∀ tip, (G.E tip).ρ = P.ρ
  hDepth : S.Q.V*S.Q.S ≤ P.b
  hAxis : ∀ (tip : Bool) (r : ℝ), r ∈ Icc S.Q.t₀ S.Q.t₁ →
    graphPoint (P.cut S) ((G.E tip).chart.Z (-(r:ℂ))).im = (G.E tip).chart.Z (-(r:ℂ))
  hStop₀ : ∀ tip right, 2*(S.Q.C₁*P.ρ) ≤ G.stop tip right
  hStop : ∀ tip right, G.stop tip right < S.Q.upper
  hW : ∀ right tip par, (G.W right (.inl (tip,par))).StoppedRadialLiteral (G.D tip)
    (endpointLensUpper tip right) par P.ρ S.Q.c₁ S.Q.C₁ (G.stop tip right)
  hχc : ContinuousOn (P.cut S) (Icc (-P.b) P.b)
  hEnds : P.cut S (-P.b) = P.a ∧ P.cut S P.b = P.a
  hRight : ∀ y ∈ Ioo (-P.b) P.b, P.a < P.cut S y
  hχ : ∀ y ∈ Ioo (-P.b) P.b, DifferentiableAt ℝ (P.cut S) y
  hCircleSign : ∀ tip, G.circle tip = 1 ∨ G.circle tip = -1
  hRad : ∀ tip, (G.E tip).o = d8CircleRadial tip
  hBranch : ∀ l ∈ closedBall (0:ℂ) S.Q.S ∩ Complex.slitPlane,
    P.phase S ((G.D true).Z l) = -(4/3:ℂ)*l^(3/2:ℂ)
  hAxes : ∀ (tip : Bool) (r : ℝ), r ∈ Icc 0 S.Q.S →
    (G.D tip).Z (-(r:ℂ)) ∈ curvedCut P.b (P.cut S)
  hBank : ∀ tip right : Bool,
    let j := endpointLensUpper tip right
    let B := (G.E tip).collar j
    0 < B.start ∧ B.start < S.Q.C₁*P.ρ ∧ B.start ≤ S.Q.S ∧ B.stop = S.Q.C₁*P.ρ ∧
    ‖(G.D tip).Z (lensRay j B.start)-supportTip P.par (sideSign tip)‖ = P.ρ ∧
    B.point '' Icc 0 B.len =
      (fun r => (G.D tip).Z (lensRay j r)) '' Icc B.start (S.Q.C₁*P.ρ) ∧
    (∀ r ∈ Icc 0 S.Q.S, r < B.start →
      ‖(G.D tip).Z (lensRay j r)-supportTip P.par (sideSign tip)‖ < P.ρ) ∧
    (∀ r ∈ Icc 0 S.Q.S, B.start < r →
      P.ρ < ‖(G.D tip).Z (lensRay j r)-supportTip P.par (sideSign tip)‖) ∧
    (∀ l ∈ modelSupport P.ρ S.Q.c₁ S.Q.C₁ B.start S.Q.upper j,
      (G.D tip).Z l ∉ curvedCut P.b (P.cut S) ∧
      S.cE*P.ρ^(3/2:ℝ) ≤ (physicalSupportPhase P.par S.Xr ((G.D tip).Z l)).re ∧
      ∀ z : ℝ, 0 ≤ z →
        ‖Complex.exp ((-(z:ℝ):ℂ)*physicalSupportPhase P.par S.Xr ((G.D tip).Z l))‖ ≤
          Real.exp (-(z*S.cE*P.ρ^(3/2:ℝ))))
  hLabels : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.Z false) (G.Z true) P.ρ S.Q.c₁ S.Q.C₁
    (G.stop false right) (G.stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
    (G.gL right) (D10StoppedWNative.gC S P right) (G.gU right) G.lL G.rL (-G.rU) (-G.lU)
  hSeams : ∀ right,
    G.Z false (LensEndpointAngles.lensHorizontal (S.Q.c₁*P.ρ)
      (endpointLensUpper false right) (G.stop false right)) = graphPoint (G.gL right) G.lL ∧
    G.Z true (LensEndpointAngles.lensHorizontal (S.Q.c₁*P.ρ)
      (endpointLensUpper true right) (G.stop true right)) = graphPoint (G.gU right) (-G.lU)
  hHeight : ∀ (right : Bool) (j : Option Bool),
    CauchyPhysicalGraphHeightBudget (G.W right (.inr j)).parentPoint
      (match j with
       | some false => G.gL right
       | none => D10StoppedWNative.gC S P right
       | some true => G.gU right)
      (G.W right (.inr j)).parentLength
      (match j with
       | some false => G.lL
       | none => G.rL
       | some true => -G.rU)
      (match j with
       | some false => G.rL
       | none => -G.rU
       | some true => -G.lU) (G.Vm j)
  hMatrix : D8StoppedArcMatrixCertificate G.E G.N G.W G.circle D10StoppedWNative.kind
    ((S.Cnum^2*S.Bnum)*(P.ρ^2)⁻¹) G.T₀
  hAnch : ∀ (i j : D8StoppedArcIndex G.E G.N G.W), i≠j →
    ∀ᵐ s ∂volume.restrict (G.A i).support, (G.A i).point s∉(G.A j).closedSource
  hMiss : ∀ (i : D8StoppedArcIndex G.E G.N G.W),
    ∀ᵐ s ∂volume.restrict (G.A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ r in 𝓝[>] (0:ℝ),
        d10StoppedProbe G.circle D10StoppedWNative.kind τ r i s∉G.Sasm

def D10StoppedWPackedWindow (S : D10StoppedWScales) (cM : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (n p : ℕ) (t : ℝ), N₀ ≤ n →
  ∀ (P : D10StoppedWPoint n p t) (G : D10StoppedWNative S P),
    D10StoppedWPhysicalReceipts S P → D10StoppedWNativeReceipts S P G →
    D10StoppedBoundaryReceiptsAtPoint S.Q n p t P.a P.b P.u P.h P.R P.lam P.d P.ε P.ρ
      (S.slack cM) (P.cut S) P.level D10StoppedWScales.Cbox D10StoppedWScales.Ebox S.δ S.Kmax S.L S.M
      G.E G.F G.N G.W G.Z G.circle G.Sasm G.T₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
    (S : D10StoppedWScales)
    (hXr : RightAnchor D10StoppedWScales.Cbox D10StoppedWScales.Ebox S.Xr) :
    ∃ cM > 0, ∃ N₀ : ℕ, 0 < N₀ ∧
      (∀ n : ℕ, N₀ ≤ n → 1/(Real.log (n:ℝ))^2 < S.rFix) ∧
      D10StoppedWPackedWindow S cM N₀ := by
  let Q := S.Q
  let Xr := S.Xr
  let δ := S.δ
  let L := S.L
  let M := S.M
  let dlo := S.dlo
  let dhi := S.dhi
  let rFix := S.rFix
  let Cnum := S.Cnum
  let Bnum := S.Bnum
  let Cbox := D10StoppedWScales.Cbox
  let Ebox := D10StoppedWScales.Ebox
  let bmin := D10StoppedWScales.bmin
  let Kmax := S.Kmax
  let Gcap := S.Gcap
  let cE := S.cE
  let cV := D10StoppedWScales.cV
  have hL := S.hL
  have hdlo := S.hdlo
  have hdhi := S.hdhi
  have hSmall := S.hSmall
  have hLarge := S.hLarge
  have hU := S.hU
  have hV := S.hV
  have hME := S.hME
  have hMM := S.hMM
  have hFix := S.hFix
  let BM := physicalLensJumpPrefactor δ Kmax L 1
  let BV := verticalOuterUniformConstant (szegoInfinityExponentCap Gcap L)
    (endpointRMax Cbox) (endpointRMax Cbox) (endpointRMax Cbox)
  let Ac := d8ActualNativeCircleJumpCap Q Cbox δ Kmax L
  have hEbox : 0 ≤ Ebox := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨hcE,hBM,hcV,hBV,hAc,η,hη,s,hs,cM,hcM,Nv,hNv,HJ⟩ :=
    exists_actual_firstOrder_stopped_jump_fields Q Xr δ L M dlo dhi hL hdlo hdhi
      hSmall hLarge hU hV hME hMM hXr
  obtain ⟨Nw,hNw,hWρ,HW⟩ :=
    exists_actual_firstOrder_stopped_boundary_of_same_native_circle_data Cbox Ebox hEbox Q
      Xr δ L dlo dhi rFix cE cM cV Ac BM BM BV Cnum Bnum
      hFix hdlo hdhi hLarge hSmall hU hL hcE hcM hcV hAc hBM hBV
  let κc := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
    bmin (endpointRMax Cbox)/(Q.U*Q.V)^(3/2:ℝ)
  let Kc := 2*Real.exp (szegoInfinityExponentCap Gcap L)*
    Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax Cbox))
  have hbmin : 0 < bmin := endpointBMin_pos hEbox
  have hκc : 0 < κc := by
    dsimp only [κc]
    exact div_pos (exteriorRayDecayCoeff_pos (endpointUMin_pos Cbox) hbmin (endpointRMax_pos Cbox).le)
      (Real.rpow_pos_of_pos (mul_pos Q.U_pos Q.V_pos) _)
  have hKc : 0 ≤ Kc := by dsimp only [Kc]; positivity
  obtain ⟨Nc,hNc,HCirc⟩ := exists_actual_firstOrder_d7_circle_budget
    (c:=Q.V⁻¹) hκc (inv_pos.mpr Q.V_pos) hKc (Real.exp_pos (Gcap/2)).le (Real.exp_pos Gcap).le
  let M₀ := max (Q.c₁/Q.m) 1
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hM : 1 < M := (le_max_right (Q.c₁/Q.m) 1).trans_lt hMM
  let rMid := d8MiddleNormalizedHeightMargin Cbox Q*bmin
  let rScale := (s/2)/M₀
  let rJ := min η (min bmin (min rMid rScale))
  have hrJ : 0 < rJ := lt_min hη (lt_min hbmin
    (lt_min (mul_pos (d8MiddleNormalizedHeightMargin_pos Cbox Q) hbmin)
      (div_pos (half_pos hs) hM₀)))
  obtain ⟨Nr,Hr⟩ := eventually_atTop.1
    (eventually_actual_firstOrder_stopped_radius_guards Q hdlo hdhi Q.c₁_pos hLarge hrJ)
  let N₀ := max Nw (max Nv (max Nc Nr))
  have hwN : Nw ≤ N₀ := le_max_left _ _
  have hvN : Nv ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hcN : Nc ≤ N₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrN : Nr ≤ N₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨cM,hcM,N₀,hNw.trans_le hwN,fun n hn => hWρ n (hwN.trans hn),?_⟩
  unfold D10StoppedWPackedWindow
  intro n p t hnN P G HP HG
  let a := P.a
  let b := P.b
  let u := P.u
  let h := P.h
  let R := P.R
  let lam := P.lam
  let ε := P.ε
  let d := P.d
  let ρ := P.ρ
  let par := P.par
  let χ := P.cut S
  let φ := P.phase S
  let ell := P.level
  let Lc := P.Lc
  let U := physicalCutTube (curvedCut b χ) (M*ρ)
  let E := G.E
  let F := G.F
  let F₁ := G.F₁
  let F₂ := G.F₂
  let N := G.N
  let W := G.W
  let D := G.D
  let stop := G.stop
  let Vm := G.Vm
  let circle := G.circle
  let Sasm := G.Sasm
  let T₀ := G.T₀
  let hn := P.hn
  let hp := P.hp
  let ht := P.ht
  let hX := P.hX
  have hDom := HP.hDom
  have hSolve := HP.hSolve
  have hda := HP.hda
  have HT := HP.HT
  have HS := HP.HS
  have DC := HG.DC
  have hTip := HG.hTip
  have hZ := HG.hZ
  have hBranch := HG.hBranch
  have hAxes := HG.hAxes
  have hAxis := HG.hAxis
  have hBank := HG.hBank
  have hRad := HG.hRad
  have hρE := HG.hρE
  have hDepth := HG.hDepth
  have hStop := HG.hStop
  have hLabels := HG.hLabels
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hn hX).1
  have hDegree : (n:ℝ)*lam = (p:ℝ) := by dsimp only [lam]; field_simp [hnR.ne']
  have hPhase : PhaseData a b u h R lam ε := (saddleParamDomain_inputs hEbox hDom).1
  obtain ⟨_,hρ,hρR,hρS,hSmallK,hρ₁,hρJ,_,_,_,hCutρ,_,_,_⟩ := Hr n (hrN.trans hnN)
  have hb : bmin ≤ b := by
    have H' := hDom.1.1 (1 : Fin 7)
    simpa [bmin,parameterLower,par] using H'
  have hρη : ρ ≤ η := hρJ.le.trans (min_le_left _ _)
  have hρb : ρ ≤ b := hρJ.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hb))
  have hρMid : ρ ≤ rMid := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρScale : ρ ≤ rScale := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hScale : M₀*ρ ≤ s/2 := by
    have H' : ρ * M₀ ≤ s/2 := (le_div_iff₀ hM₀).mp hρScale
    simpa only [mul_comm ρ M₀] using H'
  have hTipCart (tip : Bool) : (E tip).chart.tip = cartPoint a (sideSign tip*b) := by
    rw [hTip tip]
    change endpointPoint a b (sideSign tip) = cartPoint a (sideSign tip*b)
    apply Complex.ext <;> simp [endpointPoint,cartPoint,Complex.mul_re,Complex.mul_im]
  have hCU : (E true).chart.tip.im = b := by
    rw [hTipCart true]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hCL : (E false).chart.tip.im = -b := by
    rw [hTipCart false]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hTips := d10StoppedW_tipSeparation E hCL hCU
  have hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im := by
    rw [hCL,hZ false]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).1
  have hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im := by
    rw [hCU,hZ true]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).2.1
  choose D0 hD0 using (fun tip : Bool => d10StoppedW_recenter (hTip tip) (D tip))
  have C0 (tip : Bool) : Chart Q (supportTip par (sideSign tip)) (F tip) (F₁ tip) (F₂ tip)
      (D0 tip).Z (D0 tip).Z₁ (sideSign tip) := by
    rw [(hD0 tip).1,(hD0 tip).2,←hTip tip]
    exact DC tip
  have hZ0 (tip : Bool) : (E tip).chart.Z = (D0 tip).Z := (hZ tip).trans (hD0 tip).1.symm
  have hAxis0 (tip : Bool) (r : ℝ) (hr : r ∈ Icc Q.t₀ Q.t₁) :
      graphPoint χ ((D0 tip).Z (-(r:ℂ))).im = (D0 tip).Z (-(r:ℂ)) := by
    rw [←hZ0 tip]
    exact hAxis tip r hr
  have hCollarStop (tip j : Bool) : ((E tip).collar j).stop = Q.C₁*ρ := by
    have hj := d10StoppedW_endpointBankInvolution tip j
    have hb' := hBank tip (endpointLensUpper tip j)
    simp only [hj] at hb'
    exact hb'.2.2.2.1
  have hBudget := HCirc n (hcN.trans hnN) hn t ht hX
  obtain ⟨hTubeE,hTubeM,hCircleM,hCircle,hRay,hColl,hRadial,hMiddle⟩ :=
    HJ n (hvN.trans hnN) hn t ht hX p a b u h R hDom hSolve hε hda HT HS
      hρ hρb hρη hρMid hScale hρR.le hρS hρ₁ hCutρ.le hSmallK hBudget E F F₁ F₂ D0 C0
      hTip hZ0 hRad hρE hDepth N W stop (fun i j => (hStop i j).le) circle
      (by simpa only [(hD0 true).1] using hBranch)
      (by intro tip r hr; simpa only [(hD0 tip).1] using hAxes tip r hr)
      hAxis0
      (by intro tip right; simpa only [(hD0 tip).1] using hBank tip right)
      (by
        intro right
        simpa only [(hD0 false).1,(hD0 true).1,D10StoppedWNative.Z,D10StoppedWNative.gL,
          D10StoppedWNative.gC,D10StoppedWNative.gU,D10StoppedWNative.lL,D10StoppedWNative.rL,
          D10StoppedWNative.lU,D10StoppedWNative.rU,D10StoppedWNative.yL,D10StoppedWNative.yU]
          using hLabels right)
  have hTubeE' (tip j : Bool) (l : ℂ)
      (hl : l ∈ modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j) :
      (D tip).Z l ∈ U := by
    simpa only [(hD0 tip).1] using hTubeE tip j l hl
  unfold D10StoppedBoundaryReceiptsAtPoint
  refine ⟨hBudget,hTubeE',hTubeM,?_⟩
  intro c hInt hMom
  unfold D10StoppedBoundaryAtCoefficient
  exact HW n (hwN.trans hnN) hn t ht hX E F F₁ F₂ Lc N W
    hp c D DC hZ HG.hF HG.hChartA hTipCart HG.hCutSlit hρE hDepth hTips hCL hCU hLower hUpper hAxis
    hCollarStop stop HG.hStop₀ hStop HG.hW hPhase.u_pos hPhase.h_pos hPhase.a_eq hPhase.b_sq hDegree
    HG.hχc HG.hEnds HG.hRight HG.hχ Vm circle HG.hCircleSign hRad rfl Sasm T₀
    HT HS hda hPhase hSolve hInt hMom hDom hXr rfl hM hBranch (hAxes true) (hAxes false)
    hLabels HG.hSeams HG.hHeight hTubeE'
    hTubeM HG.hMatrix hCircleM hCircle hRay hColl hRadial hMiddle HG.hAnch HG.hMiss

/-- The fixed-point coefficient continuation, forgetting only the
three coefficient-independent receipts. -/
theorem exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields
    {S : D10StoppedWScales} {cM : ℝ} {N₀ n p : ℕ} {t : ℝ}
    (HW : D10StoppedWPackedWindow S cM N₀) (hnN : N₀ ≤ n)
    (P : D10StoppedWPoint n p t) (G : D10StoppedWNative S P)
    (HP : D10StoppedWPhysicalReceipts S P) (HG : D10StoppedWNativeReceipts S P G)
    (c : Fin p → ℂ)
    (hInt : Integrable (physicalMomentDensity P.a P.b (P.cut S) (deriv (P.cut S))
      (kernelPolynomial c) (scaledMellinWeight n t P.d)))
    (hMom : ∀ j < p, Integrable (fun y =>
        (physicalMomentPoint P.a P.b (P.cut S) y)^j *
          physicalMomentDensity P.a P.b (P.cut S) (deriv (P.cut S))
            (kernelPolynomial c) (physicalMellinExpWeight n P.d P.ε) y) ∧
      (∫ y, (physicalMomentPoint P.a P.b (P.cut S) y)^j *
        physicalMomentDensity P.a P.b (P.cut S) (deriv (P.cut S))
          (kernelPolynomial c) (physicalMellinExpWeight n P.d P.ε) y)=0) :
    D10StoppedBoundaryAtCoefficient S.Q n p P.a P.b P.u P.h P.R P.lam P.d P.ε P.ρ
      (S.slack cM) (P.cut S) P.level G.E G.F G.N G.W G.circle G.Sasm G.T₀ c := by
  unfold D10StoppedWPackedWindow at HW
  have hReady := HW n p t hnN P G HP HG
  unfold D10StoppedBoundaryReceiptsAtPoint at hReady
  exact hReady.2.2.2 c hInt hMom

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields
