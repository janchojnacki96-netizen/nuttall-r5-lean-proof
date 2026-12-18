import Nuttall.DeficitIMellinActualAnchoredExteriorJump

/-! Make the *prefactor* of the existing physical B44b bound uniform
in both actual tip coordinates. Keep the literal vertical Δ and all
same-anchor data. This is independent of any lip estimate, native
representation, or choice of a homogeneous row. -/
namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.PhysicalVerticalOuterBound Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.PhysicalVerticalJumpBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterLog
open scoped ENNReal Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

theorem verticalOuterUniformConstant_le_of_physical_box {I B a b : ℝ}
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (haB : a ≤ B) (hbB : b ≤ B) :
    verticalOuterUniformConstant I B a b ≤ verticalOuterUniformConstant I B B B := by
  have h₀ : 0 ≤ 1+a+b := by linarith only [ha₀,hb₀]
  have hAB : 1+a+b ≤ 1+B+B := by linarith only [haB,hbB]
  have hSq : (1+a+b)^2 ≤ (1+B+B)^2 := by
    simpa only [pow_two] using mul_le_mul hAB hAB h₀ (h₀.trans hAB)
  unfold verticalOuterUniformConstant
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (by norm_num)) (by positivity)

set_option maxHeartbeats 1500000 in
/-- A fixed cV and BV work for both signs, at the actual rank and the
actual HT/HS. The resulting Δ is the same matrix in the verified
upper-level four-bank jump (it has no level argument). -/
theorem exists_actual_anchor_vertical_delta_uniform {Xr δ L : ℝ} (hL : 0≤L) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper 1400
    let B₀ := endpointRMax C
    let U₀ := 2*B₀
    let u₀ := endpointUMin C
    let b₀ := endpointBMin C E
    let Kmax := Xr+B₀
    let G := physicalSzegoValueCap δ Kmax
    let I₀ := szegoInfinityExponentCap G L
    let cV := exteriorRayDecayCoeff u₀ U₀ b₀ B₀/4
    let BV := verticalOuterUniformConstant I₀ B₀ B₀ B₀
    0 < cV ∧ 0 ≤ BV ∧ ∃ Q : ℕ, 0<Q ∧ ∀ q : ℕ, Q≤q →
    ∀ (hq : 0<q) (t : ℝ), 0 ≤ t →
    ∀ (hX : 0<thetaScale t) (p : ℕ) (a b u h R M : ℝ),
      let X := thetaScale t
      let lam := (p:ℝ)/(q:ℝ)
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let ρ := 1/(Real.log (q:ℝ))^2
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E →
      (2/R=1+ε*(Real.log u+1-C)) →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) G
        χ (deriv χ) (weightLog d) U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ s ∈ Ioi ρ,
        ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
          (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s‖ ≤
          (BV/Real.sqrt ρ)*Real.exp (-((q:ℝ)*(cV*ε)*ρ^(3/2:ℝ))) := by
  intro C E B₀ U₀ u₀ b₀ Kmax G I₀ cV BV
  have hE : 0≤E := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  have hB : 0<B₀ := endpointRMax_pos C
  have hu₀ : 0<u₀ := endpointUMin_pos C
  have hb₀ : 0<b₀ := endpointBMin_pos hE
  have hcV : 0<cV := div_pos (exteriorRayDecayCoeff_pos (U:=U₀) hu₀ hb₀ hB.le) (by norm_num)
  have hBV : 0≤BV := by dsimp [BV,verticalOuterUniformConstant]; positivity
  obtain ⟨Q,hQ,hVertical⟩ := exists_actual_anchor_exterior_jump_estimate (Xr:=Xr) (δ:=δ) hL
  refine ⟨hcV,hBV,Q,hQ,?_⟩
  intro q hmin hq t ht hX p a b u h R M X lam ε d ρ χ U hp hSolve HT HS σ hσ s hs

  obtain ⟨DPraw,haBraw,hbBraw,_⟩ := saddleParamDomain_inputs hE hp
  have DP : PhaseData a b u h R lam ε := DPraw
  have haB : a≤B₀ := haBraw
  have hbB : b≤B₀ := hbBraw
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hDeg : (q:ℝ)*lam=(p:ℝ) := by
    dsimp [lam]
    field_simp [hqR.ne'] <;> ring
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hs₀ : 0<s := hρ.trans_lt hs
  have hx := (hVertical q hmin hq t ht hX p a b u h R M hp hSolve HT HS σ hσ).2.2.1 s hs
  change ‖physicalMellinExteriorRayJump q a b u h R lam d ε χ
      (calibratedMellinLevel a u h R lam ε) (physicalMellinTailPoint a b σ 0 s)-1‖ ≤
      (verticalOuterUniformConstant I₀ B₀ a b/Real.sqrt ρ)*
        Real.exp (-(exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε))*ρ^(3/2:ℝ)/4) at hx
  rw [physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta
    (q:=q) (p:=p) (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    (d:=d) (σ:=σ) (s:=s) (χ:=χ) DP hs₀ hσ hDeg hSolve] at hx
  refine hx.trans ?_
  change (verticalOuterUniformConstant I₀ B₀ a b/Real.sqrt ρ)*
      Real.exp (-(exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε))*ρ^(3/2:ℝ)/4) ≤ _
  rw [show -(exteriorRayDecayCoeff u₀ U₀ b₀ B₀*((q:ℝ)*ε))*ρ^(3/2:ℝ)/4 =
    -((q:ℝ)*(cV*ε)*ρ^(3/2:ℝ)) by dsimp [cV]; ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (verticalOuterUniformConstant_le_of_physical_box DP.a_nonneg DP.b_pos.le haB hbB)
      (Real.sqrt_nonneg ρ)) (Real.exp_pos _).le

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.verticalOuterUniformConstant_le_of_physical_box
#print axioms Nuttall.DeficitI.exists_actual_anchor_vertical_delta_uniform
