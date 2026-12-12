import Nuttall.DeficitIMellinActualUniformVerticalDelta
import Nuttall.DeficitIMellinActualExteriorVerticalRadiusChoice

/-! The actual conjugated vertical jump, on either manuscript
radius, uses the same phase, Szegő data, and native ray labels.
This provides jump bounds, not boundary traces of the row. -/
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

set_option maxHeartbeats 1800000 in
theorem exists_actual_anchor_vertical_delta_uniform_of_log_radius_choice {Xr δ L : ℝ} (hL : 0≤L) :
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
    ∀ (hX : 0<thetaScale t) (p : ℕ) (a b u h R M ρ : ℝ),
      (ρ = 1/(Real.log (q:ℝ))^2 ∨ ρ = 1/(Real.log (q:ℝ))^3) →
      let X := thetaScale t
      let lam := (p:ℝ)/(q:ℝ)
      let ε := (mellinW q X hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let χ := closedZeroCoordinate a b u h R lam ε Xr
      let U := physicalCutTube (curvedCut b χ) (M*ρ)
      (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E →
      PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) G
        χ (deriv χ) (weightLog d) U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
      let Δ := physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ)
      (∀ s ∈ Ioi ρ, ‖Δ s‖ ≤ (BV/Real.sqrt ρ)*Real.exp (-((q:ℝ)*(cV*ε)*ρ^(3/2:ℝ)))) ∧
      MemLp Δ ∞ (volume.restrict (Ioi ρ)) ∧ MemLp Δ 2 (volume.restrict (Ioi ρ)) := by
  intro C E B₀ U₀ u₀ b₀ Kmax G I₀ cV BV
  have hE : 0≤E := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  have hB : 0<B₀ := endpointRMax_pos C
  have hu₀ : 0<u₀ := endpointUMin_pos C
  have hb₀ : 0<b₀ := endpointBMin_pos hE
  let c := exteriorRayDecayCoeff u₀ U₀ b₀ B₀
  have hc : 0<c := exteriorRayDecayCoeff_pos (U:=U₀) hu₀ hb₀ hB.le
  have hcV : 0<cV := div_pos hc (by norm_num)
  have hBV : 0≤BV := by dsimp [BV,verticalOuterUniformConstant]; positivity
  obtain ⟨Q,hQ,hVertical⟩ :=
    exists_actual_exterior_vertical_absorption_of_log_radius_choice
      (c:=c) (θ:=8*I₀*Real.sqrt (1+2*B₀)) hc
  refine ⟨hcV,hBV,Q,hQ,?_⟩
  intro q hmin hq t ht hX p a b u h R M ρ hrad X lam ε d χ U hp HT HS σ hσ Δ
  obtain ⟨hρ,hρ₁,hk,hlarge⟩ := hVertical q hmin hq t ht hX ρ hrad
  obtain ⟨DPraw,haBraw,hbBraw,hRBraw⟩ := saddleParamDomain_inputs hE hp
  have DP : PhaseData a b u h R lam ε := DPraw
  have haB : a≤B₀ := haBraw
  have hbB : b≤B₀ := hbBraw
  have hRB : R≤B₀ := hRBraw
  have hu : u₀≤u := by simpa [parameterLower,u₀] using hp.1.1 (2 : Fin 7)
  have hb : b₀≤b := by simpa [parameterLower,b₀] using hp.1.1 (1 : Fin 7)
  have hU : u+h+a≤U₀ := by
    change u+h+a≤2*B₀
    linarith only [DP.R_eq,haB,hRB]
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hda : 128≤d*a := HT.guarded_disk_margin.le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [DP.a_nonneg,hρ]) hd.le)
  have H := actualPhysicalVerticalOuterJump_Linfty_L2 (q:=(q:ℝ)) (ρ:=ρ)
    HS hL hu₀ hu DP.h_pos.le DP.R_pos DP.eps_nonneg DP.a_nonneg hσ hb₀ hb hbB hU
    DP.a_eq DP.b_sq DP.R_eq DP.lam_eq hρ hρ₁ hqR.le hd hda hk hlarge
  refine ⟨?_,H.2.1,H.2.2.2.1⟩
  intro s hs
  have hx := H.2.2.1 s hs
  change ‖Δ s‖ ≤ (verticalOuterUniformConstant I₀ B₀ a b/Real.sqrt ρ)*
    Real.exp (-(c*((q:ℝ)*ε))*ρ^(3/2:ℝ)/4) at hx
  refine hx.trans ?_
  rw [show -(c*((q:ℝ)*ε))*ρ^(3/2:ℝ)/4 =
    -((q:ℝ)*(cV*ε)*ρ^(3/2:ℝ)) by dsimp only [cV,c]; ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (verticalOuterUniformConstant_le_of_physical_box DP.a_nonneg DP.b_pos.le haB hbB)
      (Real.sqrt_nonneg ρ)) (Real.exp_pos _).le

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_anchor_vertical_delta_uniform_of_log_radius_choice
