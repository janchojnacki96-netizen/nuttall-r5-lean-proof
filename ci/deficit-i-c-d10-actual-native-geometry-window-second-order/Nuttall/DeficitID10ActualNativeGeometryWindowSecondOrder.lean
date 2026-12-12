import Nuttall.DeficitIComplexActualMellinTubeSecondOrder
import Nuttall.DeficitID10ActualNativeRealizationRadius

/-! The sharp determinant window on the actual B42 saddle and its
cubic-radius native contour. The scalar, tube and geometry events are
intersected before any realized rank, and there is only one geometry. -/

namespace Nuttall.DeficitI

open Complex Set Filter
open LensCommonCollar LensEndpointActualLift CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 3400000 in
/-- The actual same-anchor cubic tube from B is passed unchanged to
the stopped native geometry, on its literal phase vector. -/
theorem exists_complex1400_actual_native_geometry_window_secondOrder_same_anchor
    {η Xr rExtra R₀ : ℝ} (hη : 0 < η) (hExtra : 0 < rExtra) (hR₀ : 0 < R₀)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E₀ := mellinEpsilonUpper 1400
    RightAnchor C E₀ Xr →
    ∃ (δ L : ℝ) (A : D10ActualOuterScales C E₀ Xr rExtra)
      (UC : D8CentralNativeUniformData C E₀ Xr R₀),
      0 < δ ∧ 0 < L ∧
      let M := d10ActualUniformTubeWidth A.Q
      let rShort := d8NativeEndpoint_shortRadius A.Q.ρmax A.Q.C₁ A.dlo A.dhi A.Q.K
      0 < M ∧ max 1 (max (A.Q.V*(2*A.Q.C₁)) (A.Q.c₁/A.Q.m)) < M ∧
      ∀ rAfter : ℝ, 0 < rAfter → ∀ nAfter : ℕ,
      ∃ n : ℕ, 0 < n ∧ nAfter ≤ n ∧
      ∀ q : ℕ, n ≤ q →
        ∀ p : ℕ, q < p → p ≤ q+⌊(q:ℝ)/secondOrderWindowDenom η (q:ℝ)⌋₊ →
          ∀ t : ℝ, 0 ≤ t → thetaScale t ≤ (1400:ℝ)*(q:ℝ) →
            let X := thetaScale t
            let lam := (p:ℝ)/(q:ℝ)
            ∃ (hq : 0 < q) (hX : 0 < X) (a b u h R : ℝ),
              let ε := (mellinW q X hq hX)⁻¹
              let d := 4*(q:ℝ)*ε
              let ρ := 1/(Real.log (q:ℝ))^3
              let χ := closedZeroCoordinate a b u h R lam ε Xr
              let Kmax := Xr+endpointRMax C
              let U := physicalCutTube (curvedCut b χ) (M*ρ)
              let P := (![a,b,u,h,R,lam,ε] : PhaseParameterVector)
              (q:ℝ)*lam = (p:ℝ) ∧ 1 ≤ lam ∧
              lam ≤ 1+1/secondOrderWindowDenom η (q:ℝ) ∧ 0 < ε ∧ 0 < d ∧ 128 < d*a ∧
              h = lam*R/(2+ε*R) ∧ u = R-h ∧ a = u-h ∧ b^2 = 4*u*h ∧
              2/R = 1+ε*(Real.log u+1-C) ∧ P ∈ saddleParamDomain C E₀ ∧
              PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
              SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
                (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
              1 < q ∧ ρ < A.rFix ∧ ρ < rAfter ∧
              ρ ∈ Ioc 0 A.Q.ρmax ∧ 2*ρ < A.Q.R ∧ A.Q.U*(2*ρ) ≤ A.Q.S ∧
              A.Q.K*(2*ρ) ≤ A.Q.V⁻¹/8 ∧ 2*ρ ≤ 1 ∧
              ρ ∈ Ioc 0 (d8OperatorRhoMax A.Q) ∧ ρ ∈ Ioc 0 rShort ∧ ρ ≤ R₀ ∧
              ρ < d8AxisFixedWidth A.Q ∧ ρ < A.Q.my*A.Q.t₀ ∧ A.Q.C₁*ρ < A.Q.S ∧
              A.Q.V*(2*(A.Q.C₁*ρ)) < A.Q.my*A.Q.t₀ ∧
              A.Q.V*(A.Q.c₁*ρ) ≤ d8AxisFixedWidth A.Q ∧ A.Q.c₁*ρ ≤ (A.Q.t₁-A.Q.t₀)/2 ∧
              ρ < b ∧ a < χ 0-ρ ∧
              ∃ J : D10ActualNativeGeometry A.Q A.dlo A.dhi Xr ρ R₀
                  UC.speedCap UC.countCap P circle,
                ∀ tip : Bool, ∃ z : ℂ, curvedCut b χ ∩
                  {w : ℂ | ‖w-(J.frame tip).E.chart.tip‖=ρ}={z} := by
  intro C E₀ hAnchor
  have hE₀ : 0 ≤ E₀ := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨δ,L,hδ,hL,hTube⟩ :=
    exists_complex1400_actual_mellin_tube_secondOrder_same_anchor hη hAnchor
  obtain ⟨A⟩ := exists_d10_actual_outerScales hE₀ hAnchor hExtra
  obtain ⟨UC⟩ := d8ActualCentralNativeUniform_nonempty hE₀ hAnchor hR₀
  let M := d10ActualUniformTubeWidth A.Q
  have hM : max 1 (max (A.Q.V*(2*A.Q.C₁)) (A.Q.c₁/A.Q.m)) < M :=
    d10ActualUniformTubeWidth_gt A.Q
  have hMpos : 0 < M := (zero_lt_one.trans_le (le_max_left _ _)).trans hM
  refine ⟨δ,L,A,UC,hδ,hL,hMpos,hM,?_⟩
  intro rAfter hAfter nAfter
  have hNative := A.eventually_native_realization_of_radius_le_square hE₀ hAnchor hR₀ hAfter UC
    circle hCircle (fun q => 1/(Real.log (q:ℝ))^3) eventually_logCube_radius_pos_le_square
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((hTube M hMpos).and (hNative.and (eventually_ge_atTop (max nAfter 1))))
  have hnCut := (hn n le_rfl).2.2
  have hnPos : 0 < n := zero_lt_one.trans_le ((le_max_right nAfter 1).trans hnCut)
  refine ⟨n,hnPos,(le_max_left _ _).trans hnCut,?_⟩
  intro q hnq p hqp hp t ht hXt X lam
  obtain ⟨hPhys,hGeo,_⟩ := hn q hnq
  obtain ⟨hq,hX,a,b,u,h,R,hDegree,hLamLo,hLamHi,hε,hd,hClear,hS,hU,hA,hb₂,hSolve,hP,HT,HS⟩ :=
    hPhys p hqp hp t ht hXt
  obtain ⟨hq₁,hρA,hρAfter,hρ,hρR,hρS,hρK,hρ₁,hρOp,hρShort,hρR₀,
    hWidth,hDepth,hCut,hTiny,hPad,hWidth',hRealize⟩ := hGeo
  obtain ⟨hρb,hLeft,J,hSingle⟩ := hRealize hP
  exact ⟨hq,hX,a,b,u,h,R,hDegree,hLamLo,hLamHi,hε,hd,hClear,hS,hU,hA,hb₂,hSolve,hP,HT,HS,
    hq₁,hρA,hρAfter,hρ,hρR,hρS,hρK,hρ₁,hρOp,hρShort,hρR₀,hWidth,hDepth,hCut,hTiny,hPad,hWidth',
    hρb,hLeft,J,hSingle⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_complex1400_actual_native_geometry_window_secondOrder_same_anchor
