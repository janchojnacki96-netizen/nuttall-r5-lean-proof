import Nuttall.DeficitIComplexActualMellinTube
import Nuttall.DeficitIMellinPhysicalMomentRegularity

/-!
A single indexed choice of the actual B42 tube, graph and saddle
for the complex determinant window, with the conditional nonzero
D1 row on that very same upward source. No new deformation.
-/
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

/-- Retain the B42 anchor, radius, constants and cutoff as chosen.
For a fixed (q,p,t), the actual saddle and HT/HS are selected
before the D1 zero is introduced. In the singular case the returned
nonzero coefficients annihilate all the literal joined moments
for j<p, not the individual tails separately. -/
theorem exists_complex1400_actual_mellin_source_row {k M : ℝ}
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
                ∃ c : Fin p → ℂ, c≠0 ∧ ∀ j < p,
                  let γ := physicalMomentPoint a b χ
                  let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
                    (physicalMellinExpWeight q d ε)
                  Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) := by
  intro C E
  obtain ⟨Xr,δ,L,n,hδ,hL,hAnchor,hn,hData⟩ :=
    exists_complex1400_actual_mellin_tube hk hk₁ hM
  refine ⟨Xr,δ,L,n,hδ,hL,hAnchor,hn,?_⟩
  intro q hqMin p hqp hpr t ht hXA
  obtain ⟨hq,hX,a,b,u,h,R,hDegree,hε,hd,hS,hU,hA,hB,hSolve,hp,HT,HS⟩ :=
    hData q hqMin p hqp hpr t ht hXA
  refine ⟨hq,hX,a,b,u,h,R,hDegree,hε,hd,hS,hU,hA,hB,hSolve,hp,HT,HS,?_⟩
  intro hZero
  exact actual_mellin_tube_hMom_of_wronskian_zero
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
    hq p t hX HT HS hZero

end

#print axioms Nuttall.DeficitI.exists_complex1400_actual_mellin_source_row

end Nuttall.DeficitI
