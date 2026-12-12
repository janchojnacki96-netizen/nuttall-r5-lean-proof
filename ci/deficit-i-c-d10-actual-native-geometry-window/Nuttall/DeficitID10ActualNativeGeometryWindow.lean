import Nuttall.DeficitID10ActualOuterWindow
import Nuttall.DeficitID10ActualNativeGeometry
import Nuttall.DeficitIActualCutCircleFiniteAngles

/-! Before entering the complex window, choose the same anchor,
paired scale, fixed short-collar radius and native central bounds.
At each eventual point the actual native matrix/geometry then exists
on the literal Mellin/Szegő tube of that point. The construction is
before the choice of a null vector and uses no nonvanishing premise. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter TruncatedDeformation CurvedRoot
open LensCommonCollar RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- All radii and the native matrix/length constants are fixed before
the common rank cutoff. The extra radius and cutoff allow independent
uniform estimates to be included without changing the anchor, saddle
or native frames. The old cut has exactly one point on each of those
two actual circles. -/
theorem exists_complex1400_actual_native_geometry_window {k rExtra R₀ : ℝ}
    (hk : 0 < k) (hk₁ : k < 1) (hExtra : 0 < rExtra) (hR₀ : 0 < R₀)
    (circle : Bool → ℝ) (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    ∃ (Xr δ L : ℝ) (A : D10ActualOuterScales C E Xr rExtra)
      (UC : D8CentralNativeUniformData C E Xr R₀),
      0 < δ ∧ 0 < L ∧ RightAnchor C E Xr ∧
      let M := d10ActualUniformTubeWidth A.Q
      let rShort := d8NativeEndpoint_shortRadius A.Q.ρmax A.Q.C₁ A.dlo A.dhi A.Q.K
      0 < M ∧ max 1 (max (A.Q.V*(2*A.Q.C₁)) (A.Q.c₁/A.Q.m)) < M ∧ 0 < rShort ∧
      ∀ rAfter : ℝ, 0 < rAfter → ∀ nAfter : ℕ,
      ∃ n : ℕ, 0 < n ∧ nAfter ≤ n ∧
      ∀ q : ℕ, n ≤ q →
        ∀ p : ℕ, q < p → p ≤ q + ⌊k*(q:ℝ)/Real.log q⌋₊ →
          ∀ t : ℝ, 0 ≤ t → thetaScale t ≤ (1400:ℝ)*(q:ℝ) →
            let X := thetaScale t
            let lam := (p:ℝ)/(q:ℝ)
            ∃ (hq : 0 < q) (hX : 0 < X) (a b u h R : ℝ),
              let ε := (mellinW q X hq hX)⁻¹
              let d := 4*(q:ℝ)*ε
              let ρ := 1/(Real.log (q:ℝ))^2
              let χ := closedZeroCoordinate a b u h R lam ε Xr
              let Kmax := Xr+endpointRMax C
              let U := physicalCutTube (curvedCut b χ) (M*ρ)
              let P := (![a,b,u,h,R,lam,ε] : PhaseParameterVector)
              (q:ℝ)*lam = (p:ℝ) ∧ 0 < ε ∧ 0 < d ∧
              h = lam*R/(2+ε*R) ∧ u = R-h ∧ a = u-h ∧ b^2 = 4*u*h ∧
              2/R = 1+ε*(Real.log u+1-C) ∧ P ∈ saddleParamDomain C E ∧
              PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
              SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
                (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
                U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
              128 < d*a ∧ 1 < q ∧ ρ < A.rFix ∧ ρ < rAfter ∧
              ρ ∈ Ioc 0 A.Q.ρmax ∧ 2*ρ < A.Q.R ∧ A.Q.U*(2*ρ) ≤ A.Q.S ∧
              A.Q.K*(2*ρ) ≤ A.Q.V⁻¹/8 ∧ 2*ρ ≤ 1 ∧
              ρ ∈ Ioc 0 (d8OperatorRhoMax A.Q) ∧ ρ < b ∧ a < χ 0-ρ ∧
              ρ ∈ Ioc 0 rShort ∧ ρ ≤ R₀ ∧
              ∃ J : D10ActualNativeGeometry A.Q A.dlo A.dhi Xr ρ R₀
                  UC.speedCap UC.countCap P circle,
                ∀ tip : Bool, ∃ z : ℂ, curvedCut b χ ∩
                  {w : ℂ | ‖w-(J.frame tip).E.chart.tip‖=ρ}={z} := by
  intro C E
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨Xr,δ,L,A,hδ,hL,hAnchor,hMpos,hM,hWindow⟩ :=
    exists_complex1400_actual_outer_scale_window hk hk₁ hExtra
  obtain ⟨UC⟩ := d8ActualCentralNativeUniform_nonempty hE hAnchor hR₀
  obtain ⟨rK,hrK,hK⟩ := exists_actual_cut_circle_singleton C E hE
  let rShort := d8NativeEndpoint_shortRadius A.Q.ρmax A.Q.C₁ A.dlo A.dhi A.Q.K
  have hM₀ : 0 ≤ A.Q.K/((8/9:ℝ)*A.dlo)^3 :=
    div_nonneg A.Q.K_nonneg (pow_nonneg (mul_nonneg (by norm_num) A.dlo_pos.le) _)
  have hrShort : 0 < rShort :=
    (d8NativeEndpoint_shortRadius_admissible A.Q.ρmax_pos A.dhi_pos.le A.Q.C₁_nonneg hM₀).1
  refine ⟨Xr,δ,L,A,UC,hδ,hL,hAnchor,hMpos,hM,hrShort,?_⟩
  intro rAfter hAfter nAfter
  let rUse := min rAfter (min rShort (min R₀ rK))
  have hrUse : 0 < rUse := lt_min hAfter (lt_min hrShort (lt_min hR₀ hrK))
  have hUseAfter : rUse ≤ rAfter := min_le_left _ _
  have hUseTail : rUse ≤ min rShort (min R₀ rK) := min_le_right _ _
  have hUseShort : rUse ≤ rShort := hUseTail.trans (min_le_left _ _)
  have hUseDeep : rUse ≤ min R₀ rK := hUseTail.trans (min_le_right _ _)
  have hUseR₀ : rUse ≤ R₀ := hUseDeep.trans (min_le_left _ _)
  have hUseK : rUse ≤ rK := hUseDeep.trans (min_le_right _ _)
  obtain ⟨n,hn,hnAfter,H⟩ := hWindow rUse hrUse nAfter
  refine ⟨n,hn,hnAfter,?_⟩
  intro q hnq p hqp hp t ht hXt X lam
  obtain ⟨hq,hX,a,b,u,h,R,hDeg,hε,hd,hEqH,hEqU,hEqA,hb₂,hCal,hP,HT,HS,hClear,
    hq₁,hρA,hρUse,hρ,hρR,hρS,hρK,hρ₁,hρOp,hρb,hLeft⟩ :=
    H q hnq p hqp hp t ht hXt
  let ρ := 1/(Real.log (q:ℝ))^2
  let P : PhaseParameterVector := ![a,b,u,h,R,lam,(mellinW q X hq hX)⁻¹]
  have hP' : P ∈ saddleParamDomain C E := hP
  have hρShort : ρ ∈ Ioc 0 rShort := ⟨hρ.1,hρUse.le.trans hUseShort⟩
  have hρR₀ : ρ ≤ R₀ := hρUse.le.trans hUseR₀
  obtain ⟨J⟩ := exists_d10ActualNativeGeometry_from_outerScales A hE hAnchor hR₀ UC hP'
    ⟨hρ.1,hρA.le⟩ hρR₀ hρShort circle hCircle
  refine ⟨hq,hX,a,b,u,h,R,hDeg,hε,hd,hEqH,hEqU,hEqA,hb₂,hCal,hP,HT,HS,hClear,hq₁,
    hρA,hρUse.trans_le hUseAfter,hρ,hρR,hρS,hρK,hρ₁,hρOp,hρb,hLeft,hρShort,hρR₀,J,?_⟩
  intro tip
  rw [(J.frame tip).center]
  exact hK P Xr hP' hAnchor tip ρ hρ.1 (hρUse.le.trans hUseK)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_complex1400_actual_native_geometry_window
