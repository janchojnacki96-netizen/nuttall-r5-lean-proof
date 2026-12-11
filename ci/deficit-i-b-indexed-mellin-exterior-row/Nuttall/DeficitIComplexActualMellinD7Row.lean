import Nuttall.DeficitIComplexActualMellinSourceRow
import Nuttall.DeficitIMellinActualD7FarField

/-! Add the verified D7 far-field conclusion to the very same
indexed actual Mellin tube and nonzero D1 row. Neither the tube nor
the coefficient vector is reselected. -/
namespace Nuttall.DeficitI

open Complex MeasureTheory Set
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.HomogeneousRow

noncomputable section

set_option autoImplicit false

/-- Keep the same one cutoff, right anchor, physical tube, and
actual row. In the singular case, the literal upward transform of
that row has the D7 far-field exponent p+1. The far-field constants
are fixed-row constants; there is no vanishing assertion at j=p. -/
theorem exists_complex1400_actual_mellin_D7_row {k M : ℝ}
    (hk : 0<k) (hk₁ : k<1) (hM : 0<M) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    ∃ (Xr δ L : ℝ) (n : ℕ),
      0<δ ∧ 0<L ∧ RightStripGlobalGraph.RightAnchor C E Xr ∧ 0<n ∧
      ∀ q : ℕ, n≤q →
        ∀ p : ℕ, q<p → p≤q+⌊k*(q:ℝ)/Real.log q⌋₊ →
          ∀ t : ℝ, 0≤t → thetaScale t≤(1400:ℝ)*(q:ℝ) →
            let X := thetaScale t
            let lam := (p:ℝ)/(q:ℝ)
            ∃ (hq : 0<q) (hX : 0<X) (a b u h R : ℝ),
              let ε := (mellinW q X hq hX)⁻¹
              let d := 4*(q:ℝ)*ε
              let ρ := 1/(Real.log (q:ℝ))^2
              let χ := closedZeroCoordinate a b u h R lam ε Xr
              let Kmax := Xr+endpointRMax C
              let U := physicalCutTube (curvedCut b χ) (M*ρ)
              (q:ℝ)*lam=(p:ℝ) ∧ 0<ε ∧ 0<d ∧
              h=lam*R/(2+ε*R) ∧ u=R-h ∧ a=u-h ∧ b^2=4*u*h ∧
              2/R=1+ε*(Real.log u+1-C) ∧
              (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E ∧
              PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
              SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
                (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
              (wronskian (psi (2*q)) p t=0 →
                ∃ c : Fin p → ℂ, c≠0 ∧
                  let γ := physicalMomentPoint a b χ
                  let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
                    (physicalMellinExpWeight q d ε)
                  (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) ∧
                  ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
                    ∀ w : ℂ, RF≤‖w‖ → w∉range γ →
                      ‖cauchyArcCauchyScale 1*cauchySourceTransform volume γ g w‖≤KF/‖w‖^(p+1)) := by
  intro C E
  obtain ⟨Xr,δ,L,n,hδ,hL,hAnchor,hn,hData⟩ :=
    exists_complex1400_actual_mellin_source_row hk hk₁ hM
  refine ⟨Xr,δ,L,n,hδ,hL,hAnchor,hn,?_⟩
  intro q hqMin p hqp hpr t ht hXA
  obtain ⟨hq,hX,a,b,u,h,R,hDegree,hε,hd,hS,hU,hA,hB,hSolve,hp,HT,HS,hOnZero⟩ :=
    hData q hqMin p hqp hpr t ht hXA
  refine ⟨hq,hX,a,b,u,h,R,hDegree,hε,hd,hS,hU,hA,hB,hSolve,hp,HT,HS,?_⟩
  intro hZero
  obtain ⟨c,hc,hMom⟩ := hOnZero hZero
  have hFar := actual_mellin_source_D7_farField (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq t hX c HT HS hMom
  exact ⟨c,hc,hMom,hFar⟩

end

#print axioms Nuttall.DeficitI.exists_complex1400_actual_mellin_D7_row

end Nuttall.DeficitI
