import Nuttall.DeficitIComplexActualMellinTube
import Nuttall.DeficitIComplexSignTransfer
import Nuttall.DeficitID10ActualStoppedPointNonzero

/-! First-order indexing of the actual stopped-contour proof.
B42 chooses its right anchor first. A single contour-width coefficient
is chosen next, independently of q,p,t; both uniform cutoffs are then
intersected. There is no Cauchy representation theorem in this file. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Filter Set
open RightStripBoundary RightStripGlobalGraphEnds CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open LowerEndpointGraph
open scoped Topology

set_option autoImplicit false

/-- The remaining physical preparation on the A window. Its conclusion
requires the literal Cauchy representation for the chosen native D9
data, not just ordinary boundary limits or the exterior label. The
width and threshold may use k and the B42 anchor, not the later labels. -/
def Complex1400ActualStoppedPreparation (k : ℝ) : Prop :=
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
              ∃ G : D10ActualStoppedContour,
                G.LiteralBoundaryReceipts q p a b u h R lam d ε ρ χ ell

set_option maxHeartbeats 1000000 in
theorem complex1400_nonzero_of_actualStoppedPreparation {k : ℝ}
    (hk : 0 < k) (hk₁ : k < 1) (hPrepare : Complex1400ActualStoppedPreparation k) :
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
  obtain ⟨G,hReady⟩ := hC q ((le_max_right _ _).trans hq) p hqp hwind t ht hXA
    hq₀ hX a b u h R hDegree hε hd hEqS hEqU hEqA hb hSolve hDom HT HS
  exact G.wronskian_ne_zero_of_literalBoundaryReceipts
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq₀ p t hX HT HS hReady

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.complex1400_nonzero_of_actualStoppedPreparation
