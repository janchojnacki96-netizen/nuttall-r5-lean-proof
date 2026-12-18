import Nuttall.DeficitICauchyActualFixedWindowBand
import Nuttall.DeficitICauchyActualMiddlePhysicalDisplacement
import Nuttall.DeficitIActualMiddleGraphAdmission
import Nuttall.DeficitICauchyActualNativeMiddleDeltaFields
import Nuttall.DeficitICauchyActualStoppedH

/-! The measured middle jump on the original stopped refinement.
The uniform central height and damping radius are chosen before the
point and the rank. The three middle labels keep their original
height, carrier, native arclength measure and literal Mellin jump. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory TruncatedDeformation CurvedRoot
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensGlobalBlend
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds LensCentralDamping
open PhysicalCutClearance OuterLog OuterPhysicalPrefactor SzegoLocalTubeBound SzegoPhysicalTube
open scoped Matrix.Norms.Operator

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
theorem exists_actual_native_middle_jump_fields
    {C E₀ X : ℝ} (Q : Scales) (hE : 0 ≤ E₀) (hX : RightAnchor C E₀ X) :
    ∃ s > 0, ∃ cM > 0,
    ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E₀ →
    ∀ {ρ d δ Kmax L M : ℝ} (n m : ℕ) (hDegree : (n:ℝ)*(p 5) = (m:ℝ))
      (hρ : ρ ∈ Ioc 0 Q.ρmax) (hρ₁ : ρ ≤ 1) (hd : 0 < d) (hL : 0 ≤ L)
      (hρB : ρ ≤ d8MiddleNormalizedHeightMargin C Q*endpointBMin C E₀)
      (hM : max (Q.c₁/Q.m) 1 < M) (hScale : max (Q.c₁/Q.m) 1*ρ ≤ s/2),
    ∀ (E : Bool → CauchyLensEndpointAssemblyData)
      (Z Z₁ F F₁ F₂ : Bool → ℂ → ℂ)
      (DU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (Z true) (Z₁ true) 1)
      (DL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (Z false) (Z₁ false) (-1))
      (hZ : ∀ tip, (E tip).chart.Z = Z tip)
      (hA : (E true).chart.tip.im = p 1) (hB : (E false).chart.tip.im = -(p 1))
      (hDepth : Q.V*Q.S ≤ p 1)
      {N : Bool → D8StoppedLipParent → CauchyAnalyticSource}
      (R : D8StoppedArcRefinement N) (stop : Bool → Bool → ℝ),
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    let T := physicalCutTube (curvedCut (p 1) χ) (M*ρ)
    let w := d8AxisFixedWidth Q
    let yL := (Z false (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (Z true)) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let rL := yL+4*w
    let lU := yU+w
    let rU := yU+4*w
    let gL := fun right => joinedPhysical lL rL (yL+2*w) w ρ right χ
      (d8ActualOldHorizontalBank Q (Z false) false right ρ)
    let gC := fun right y => χ y+sideSign right*ρ
    let gU := fun right y => joinedPhysical lU rU (yU+2*w) w ρ right (fun t => χ (-t))
      (fun t => d8ActualOldHorizontalBank Q (Z true) true right ρ (-t)) (-y)
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N R)
    let Δ := d8ActualMellinLipDelta n (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) d (p 6) χ
    (∀ t ∈ Icc Q.t₀ Q.t₁, graphPoint χ (Z false (-(t:ℂ))).im = Z false (-(t:ℂ))) →
    (∀ t ∈ Icc Q.t₀ Q.t₁, graphPoint χ (Z true (-(t:ℂ))).im = Z true (-(t:ℂ))) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (Z false) (Z true) ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (gC right) (gU right) lL rL (-rU) (-lU)) →
    PhysicalCutTubeClearance (p 0) δ Kmax d ρ M 128 (curvedCut (p 1) χ) →
    SzegoLocalTubeData (p 0) (p 1) X L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      T (physicalWeightLogDomain d) (physicalSzegoGuard (p 0)) →
    (∀ right, ∀ z ∈ graphPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) ''
      Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      z ∈ T \ curvedCut (p 1) χ) ∧
    (∀ (bank : Bool) (j : Option Bool)
        (k : Fin (d8StoppedArcParents E N R (.inr (bank,.inr j))).count),
      let S := A ⟨.inr (bank,.inr j),k⟩
      AEStronglyMeasurable (fun t => Δ (S.point t)) (volume.restrict S.support) ∧
      ∀ᵐ t ∂volume.restrict S.support, S.point t ∈ T \ curvedCut (p 1) χ ∧
        ‖Δ (S.point t)‖ ≤
          (physicalLensJumpPrefactor δ Kmax L 1 / Real.sqrt ρ) *
            Real.exp (-((n:ℝ)*cM*ρ^(3/2:ℝ)))) := by
  obtain ⟨s,hs,cM,hcM,hGeom⟩ := exists_uniform_actual_middle_graph_geometry Q hE hX
  refine ⟨s,hs,cM,hcM,?_⟩
  intro p hp ρ d δ Kmax L M n m hDegree hρ hρ₁ hd hL hρB hM hScale E Z Z₁ F F₁ F₂
    DU DL hZ hA hB hDepth N R stop χ T w yL yU lL rL lU rU gL gC gU A Δ hχL hχU hLabels HT HS
  let G := fun right => d8LipMiddleAbscissa rL (-rU) (gL right) (gC right) (gU right)
  let Φ := centralCurvedPhase (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) χ
  have hBand : Icc lL (-lU) ⊆ Icc (-(p 1)+Q.my*Q.t₀) (p 1-Q.my*Q.t₀) :=
    (d8ActualFixedWindow_axis_anchors_and_middle_band DU DL hA hB).2.2
  have hOffset (right : Bool) (y : ℝ) (hy : y∈Icc lL (-lU)) :
      min (Q.c₁/Q.M) 1*ρ ≤ |G right y-χ y| ∧ |G right y-χ y| ≤ max (Q.c₁/Q.m) 1*ρ :=
    d8ActualFixedWindow_middle_displacement DU DL hA hB hDepth hχL hχU hρ right y hy
  have hPoint (right : Bool) (z : ℂ) (hz : z∈graphPoint (G right) '' Icc lL (-lU)) :
      z∈T \ curvedCut (p 1) χ ∧ ρ ≤ ‖z-cartPoint (p 0) (p 1)‖ ∧
        ρ ≤ ‖z-cartPoint (p 0) (-(p 1))‖ ∧ cM*ρ^(3/2:ℝ) ≤ (Φ z).re :=
    hGeom (p:=p) hp (ρ:=ρ) (M:=M) (l:=lL) (r := -lU) (g:=G right)
      hρ.1 hρ₁ hρB hM hScale hBand (fun y hy => hOffset right y hy) z hz
  have hNorm (right : Bool) (z : ℂ) (hz : z∈graphPoint (G right) '' Icc lL (-lU)) :
      ‖physicalOuterLensDelta (p 0) (p 1) d (n:ℝ) χ (deriv χ) z (Φ z)‖ ≤
        (physicalLensJumpPrefactor δ Kmax L 1 / Real.sqrt ρ) *
          Real.exp (-((n:ℝ)*cM*ρ^(3/2:ℝ))) := by
    obtain ⟨⟨hTube,hOff⟩,hNearU,hNearL,hDamp⟩ := hPoint right z hz
    exact physicalOuterLensDelta_norm_le_on_tube HT HS hL (Nat.cast_nonneg n)
      hρ.1 zero_lt_one hTube hOff (by simpa only [one_mul] using hNearU)
      (by simpa only [one_mul] using hNearL) hDamp
  have hGL (right : Bool) : d8ActualStoppedLensMiddleAbscissa E Q ρ χ right = G right := by
    simp only [d8ActualStoppedLensMiddleAbscissa,hZ false,hZ true,G,gL,gC,gU,lL,lU,rL,rU,yL,yU,w]
  have hLo : d8ActualStoppedLensSeam E Q false = lL := by
    simp only [d8ActualStoppedLensSeam,Bool.false_eq_true,if_false,lL,yL,w,hZ false]
  have hHi : d8ActualStoppedLensSeam E Q true = -lU := by
    simp only [d8ActualStoppedLensSeam,if_true,lU,yU,w,hZ true,neg_add,sub_eq_add_neg]
  refine ⟨?_,?_⟩
  · intro right z hz
    rw [hGL right,hLo,hHi] at hz
    exact (hPoint right z hz).1
  · intro bank j k
    have hJ : D8LipMiddleData (gL bank) (gC bank) (gU bank) lL rL (-rU) (-lU) :=
      d8ActualFixedWindow_middleData (ρ:=ρ) DU DL hA hB hDepth χ bank
    exact d8ActualNativeMiddleDelta_physical_fields_of_same_joined E R bank j hJ
      (hLabels bank) k (p:=p) (X:=X) (d:=d) (δ:=δ) (Kmax:=Kmax) (L:=L) (M:=M) (cM:=cM)
      n m hE hp hρ.1 hd hDegree HT HS (fun z hz => (hPoint bank z hz).1) (hNorm bank)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_native_middle_jump_fields
