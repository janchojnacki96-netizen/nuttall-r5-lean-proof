import Nuttall.DeficitIComplexMellinScalarInput
import Nuttall.DeficitISzegoPhysicalTube

/-!
Install the existing paired B42 certificates on the exact actual
scalar data from the complex determinant window. One anchor, one
tube, and one eventual rank cutoff serve all the labels q,p,t.
No Riemann–Hilbert representation or determinant sign is asserted.
-/
namespace Nuttall.DeficitI

open Filter Complex Set
open scoped Topology
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog

noncomputable section

set_option autoImplicit false

/-- Use the actual A window to instantiate the literal scalar inputs
of B42 at threshold Q. B42 selects Xr,δ,L and the paired HT/HS before
the determinant labels or scalar variables are chosen. The final
threshold also includes the independently verified scalar adapter's
eventual cutoff. The physical coefficient C here is the same as in
the full exponential Mellin weight. -/
theorem exists_complex1400_actual_mellin_tube_same_anchor {k : ℝ}
    (hk : 0<k) (hk₁ : k<1) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    ∃ Xr δ L : ℝ,
      0<δ ∧ 0<L ∧ RightStripGlobalGraph.RightAnchor C E Xr ∧
      ∀ M : ℝ, 0 < M →
      ∃ n : ℕ, 0<n ∧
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
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
  intro C E
  obtain ⟨Xr,δ,L,hδ,hL,hAnchor,H⟩ :=
    actualPhysicalSzegoTube_with_clearance_eventually_same_anchor (C:=C) (A₀:=1400)
      (by norm_num) hk hk₁
  refine ⟨Xr,δ,L,hδ,hL,hAnchor,?_⟩
  intro M hM
  obtain ⟨Q,hQ,hData⟩ := H M hM
  obtain ⟨Q',hAt⟩ := Filter.eventually_atTop.1
    (eventually_complex1400_mellin_scalar_inputs (C:=C) hk hk₁ Q)
  refine ⟨max Q Q',hQ.trans_le (le_max_left _ _),?_⟩
  intro q hqMin p hqp hpr t ht hXU
  obtain ⟨hqQ,hScalar⟩ := hAt q ((le_max_right _ _).trans hqMin)
  obtain ⟨hq,hX,hπ,hXA,hLamLo,hLam,hDegree,hε,hd,a,b,u,h,R,
    hR,hu,hb,hS,hU,hA,hB,hSolve⟩ := hScalar p hqp hpr t ht hXU
  obtain ⟨hp,HT,HS,_⟩ :=
    hData q hqQ hq hX hπ hXA hR hu hb hLamLo hLam hS hU hA hB hSolve
  exact ⟨hq,hX,a,b,u,h,R,hDegree,hε,hd,hS,hU,hA,hB,hSolve,hp,HT,HS⟩

/-- The original fixed-width window is the same-anchor projection. -/
theorem exists_complex1400_actual_mellin_tube {k M : ℝ}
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
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
  intro C E
  obtain ⟨Xr,δ,L,hδ,hL,hAnchor,H⟩ := exists_complex1400_actual_mellin_tube_same_anchor hk hk₁
  obtain ⟨n,hn,hData⟩ := H M hM
  exact ⟨Xr,δ,L,n,hδ,hL,hAnchor,hn,hData⟩

end

#print axioms Nuttall.DeficitI.exists_complex1400_actual_mellin_tube_same_anchor
#print axioms Nuttall.DeficitI.exists_complex1400_actual_mellin_tube

end Nuttall.DeficitI
