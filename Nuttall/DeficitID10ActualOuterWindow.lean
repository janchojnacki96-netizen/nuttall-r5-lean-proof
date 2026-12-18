import Nuttall.DeficitID10ActualOuterScales
import Nuttall.DeficitIComplexActualMellinTube

/-! The single outer threshold after the actual common chart and
fixed B42 tube have been chosen. Later fixed scalar cutoffs can be
supplied without selecting another anchor or replacing the column
degree or logarithmic radius. No nonvanishing is assumed. -/

namespace Nuttall.DeficitI

open Complex Set Filter TruncatedDeformation CurvedRoot
open LensCommonCollar RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 3600000 in
theorem exists_complex1400_actual_outer_scale_window {k rExtra : ℝ}
    (hk : 0 < k) (hk₁ : k < 1) (hExtra : 0 < rExtra) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    ∃ (Xr δ L : ℝ) (A : D10ActualOuterScales C E Xr rExtra),
      0 < δ ∧ 0 < L ∧ RightAnchor C E Xr ∧
      let M := d10ActualUniformTubeWidth A.Q
      0 < M ∧ max 1 (max (A.Q.V*(2*A.Q.C₁)) (A.Q.c₁/A.Q.m)) < M ∧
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
              ρ ∈ Ioc 0 (d8OperatorRhoMax A.Q) ∧ ρ < b ∧ a < χ 0-ρ := by
  intro C E
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨Xr,δ,L,hδ,hL,hAnchor,hTube⟩ := exists_complex1400_actual_mellin_tube_same_anchor hk hk₁
  obtain ⟨A⟩ := exists_d10_actual_outerScales hE hAnchor hExtra
  let M := d10ActualUniformTubeWidth A.Q
  have hM : max 1 (max (A.Q.V*(2*A.Q.C₁)) (A.Q.c₁/A.Q.m)) < M :=
    d10ActualUniformTubeWidth_gt A.Q
  have hMpos : 0 < M := (zero_lt_one.trans_le (le_max_left _ _)).trans hM
  refine ⟨Xr,δ,L,A,hδ,hL,hAnchor,hMpos,hM,?_⟩
  intro rAfter hAfter nAfter
  obtain ⟨nS,hnS,HS⟩ := hTube M hMpos
  have hEv := A.eventually_radius_below_cap
  have hRafter := eventually_log_radius_lt_chart_radius hAfter
  have hWedge := eventually_log_radius_true_wedge_guards A.Q
  have hRank : ∀ᶠ q : ℕ in atTop,
      1 < q ∧ 1/(Real.log (q:ℝ))^2 < A.rFix ∧ 1/(Real.log (q:ℝ))^2 < rAfter ∧
        (let ρ := 1/(Real.log (q:ℝ))^2;
         ρ ∈ Ioc 0 A.Q.ρmax ∧ 2*ρ < A.Q.R ∧ A.Q.U*(2*ρ) ≤ A.Q.S ∧
         A.Q.K*(2*ρ) ≤ A.Q.V⁻¹/8 ∧ 2*ρ ≤ 1) := by
    filter_upwards [eventually_gt_atTop (1:ℕ),hEv,hRafter,hWedge] with q hq h₁ h₂ h₃
    exact ⟨hq,h₁,h₂,h₃⟩
  obtain ⟨nR,Hr⟩ := eventually_atTop.1 hRank
  let n := max nS (max nR nAfter)
  have hnS' : nS ≤ n := le_max_left _ _
  have hnR' : nR ≤ n := (le_max_left nR nAfter).trans (le_max_right nS _)
  have hnAfter : nAfter ≤ n := (le_max_right nR nAfter).trans (le_max_right nS _)
  refine ⟨n,hnS.trans_le hnS',hnAfter,?_⟩
  intro q hq p hqp hpr t ht hXmax X lam
  obtain ⟨hq₀,hX,a,b,u,h,R,hDeg,hε,hd,hEqH,hEqU,hEqA,hb₂,hCal,hP,HT,HS'⟩ :=
    HS q (hnS'.trans hq) p hqp hpr t ht hXmax
  obtain ⟨hq₁,hρA,hρAfter,hρ,hρR,hρS,hρK,hρ₁⟩ := Hr q (hnR'.trans hq)
  have hρOp := hρA.le.trans A.cap_operator
  have hbMin : endpointBMin C E ≤ b := by
    have hLow := hP.1.1 (1:Fin 7)
    simpa [parameterLower] using hLow
  have hρb := hρA.trans_le (A.cap_bottom.trans hbMin)
  have hχ₀ : A.rFix ≤ closedZeroCoordinate a b u h R lam (mellinW q X hq₀ hX)⁻¹ Xr 0-a :=
    A.cap_at_zero hP
  have hLeft := hρA.trans_le hχ₀
  have hClear : 128 < (4*(q:ℝ)*(mellinW q X hq₀ hX)⁻¹)*a := by
    nlinarith only [HT.guarded_disk_margin,mul_nonneg hd.le hρ.1.le]
  refine ⟨hq₀,hX,a,b,u,h,R,hDeg,hε,hd,hEqH,hEqU,hEqA,hb₂,hCal,hP,HT,HS',
    hClear,hq₁,hρA,hρAfter,hρ,hρR,hρS,hρK,hρ₁,⟨hρ.1,hρOp⟩,hρb,?_⟩
  linarith only [hLeft]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_complex1400_actual_outer_scale_window
