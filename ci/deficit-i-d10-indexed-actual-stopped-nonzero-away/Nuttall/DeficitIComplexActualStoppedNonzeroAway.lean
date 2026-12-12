import Nuttall.DeficitIComplexActualMellinTube
import Nuttall.DeficitIComplexSignTransfer
import Nuttall.DeficitID10LiteralRepresentationAway

/-! The original coefficient-indexed physical H need only have its
literal Cauchy representation away from the fixed Bad set. The
eventual real-tail avoidance is used by D10, not assumed away by
replacing H on that tail. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Filter Set
open RightStripBoundary RightStripGlobalGraphEnds CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open LowerEndpointGraph
open scoped Topology

set_option autoImplicit false

/-- Same B42 anchor, order of uniform thresholds, and exact positive
window as the full-representation preparation. The geometric Bad set
is fixed before the nonzero candidate coefficient is tested. Each
coefficient retains its own literal moments, native W, and signed
Hminus · Delta representation through LiteralBoundaryReceiptsAway. -/
def Complex1400ActualStoppedPreparationAway (k : ℝ) : Prop :=
  let C := (9/4:ℝ)-2*Real.log 2
  let E := mellinEpsilonUpper 1400
  ∀ Xr δ L : ℝ, 0 < δ → 0 < L → RightStripGlobalGraph.RightAnchor C E Xr →
    ∃ M : ℝ, 0 < M ∧ ∃ n : ℕ,
      ∀ q : ℕ, n ≤ q →
        ∀ p : ℕ, q < p → p ≤ q + ⌊k * (q:ℝ) / Real.log q⌋₊ →
          ∀ t : ℝ, 0 ≤ t → thetaScale t ≤ (1400:ℝ)*(q:ℝ) →
            let X := thetaScale t
            let lam := (p:ℝ)/(q:ℝ)
            ∀ (hq : 0 < q) (hX : 0 < X) (a b u h R : ℝ),
              let ε := (mellinW q X hq hX)⁻¹
              let d := 4*(q:ℝ)*ε
              let ρ := 1/(Real.log (q:ℝ))^2
              let χ := closedZeroCoordinate a b u h R lam ε Xr
              let Kmax := Xr+endpointRMax C
              let U := physicalCutTube (curvedCut b χ) (M*ρ)
              let ell := upperVerticalGConstant a u h R lam ε
              (q:ℝ)*lam=(p:ℝ) → 0<ε → 0<d →
              h=lam*R/(2+ε*R) → u=R-h → a=u-h → b^2=4*u*h →
              2/R=1+ε*(Real.log u+1-C) →
              (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E →
              PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
              SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
                (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
              ∃ G : D10ActualStoppedContour, ∃ Bad : Set ℂ,
                (∀ᶠ x : ℝ in atTop, (x:ℂ)∉Bad) ∧
                G.LiteralBoundaryReceiptsAway Bad q p a b u h R lam d ε ρ χ ell

set_option maxHeartbeats 1000000 in
theorem complex1400_nonzero_of_actualStoppedPreparationAway {k : ℝ}
    (hk : 0 < k) (hk₁ : k < 1) (hPrepare : Complex1400ActualStoppedPreparationAway k) :
    ComplexRegionNonzeroInput 1400 k := by
  obtain ⟨Xr,δ,L,hδ,hL,hAnchor,hScalar⟩ :=
    exists_complex1400_actual_mellin_tube_same_anchor hk hk₁
  obtain ⟨M,hM,nC,hC⟩ := hPrepare Xr δ L hδ hL hAnchor
  obtain ⟨nS,_,hS⟩ := hScalar M hM
  unfold ComplexRegionNonzeroInput
  apply eventually_atTop.2
  refine ⟨max nS nC,?_⟩
  intro q hq p hqp hwind t ht _ hXA
  obtain ⟨hq₀,hX,a,b,u,h,R,hDegree,hε,hd,hEqS,hEqU,hEqA,hb,hSolve,hDom,HT,HS⟩ :=
    hS q ((le_max_left _ _).trans hq) p hqp hwind t ht hXA
  obtain ⟨G,Bad,hTail,hReady⟩ := hC q ((le_max_right _ _).trans hq) p hqp hwind t ht hXA
    hq₀ hX a b u h R hDegree hε hd hEqS hEqU hEqA hb hSolve hDom HT HS
  exact G.wronskian_ne_zero_of_literalBoundaryReceiptsAway Bad hTail
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq₀ p t hX HT HS hReady

/-- Pass the physical nonvanishing result through the verified real
IVT sign step and the original A deficit reduction. -/
theorem eventually_deficit_lower_of_actualStoppedPreparationAway
    (hPrepare : ∀ k : ℝ, 0<k → k<1 → Complex1400ActualStoppedPreparationAway k)
    (c : ℝ) (hc : 0<c) (hc2 : c<2) :
    ∀ᶠ r : ℕ in atTop,
      c*(r:ℝ)/Real.log (r:ℝ) ≤
        2*(r:ℝ) - (kernelIntegrationOrder r).toNat :=
  eventually_deficit_lower_of_complex1400_nonzero
    (fun k hk hk₁ => complex1400_nonzero_of_actualStoppedPreparationAway hk hk₁ (hPrepare k hk hk₁))
    c hc hc2

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.complex1400_nonzero_of_actualStoppedPreparationAway
#print axioms Nuttall.DeficitI.eventually_deficit_lower_of_actualStoppedPreparationAway
