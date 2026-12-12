import Nuttall.DeficitIMellinSecondOrderScaledRadiusMargin
import Nuttall.DeficitISzegoPhysicalTube
import Nuttall.DeficitISzegoLogCubedBudget

/-! The sharper §10 scalar window supplies the physical and Szegő
tube on a radius chosen from the same saddle and same right anchor.
The first-order B42 certificates are unchanged. -/

namespace Nuttall.DeficitI

open Complex Set Filter Metric CurvedRoot OuterLog
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds RightStripGlobalGraphRegular
open SzegoRegularizedTrace
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology

noncomputable section
set_option autoImplicit false

private theorem eventually_secondOrder_window_denom_ge_three (η : ℝ) :
    ∀ᶠ q : ℕ in atTop, 3 ≤ secondOrderWindowDenom η (q:ℝ) := by
  have hL : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun q : ℕ => Real.log (Real.log (q:ℝ))/Real.log (q:ℝ))
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
    hL.eventually (eventually_ge_atTop (2*(3+Real.log Real.pi-η))),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num)] with q hLq hK hLLq
  have h := (div_lt_iff₀ hLq).1 hLLq
  unfold secondOrderWindowDenom
  linarith only [hK,h]

set_option maxHeartbeats 2500000 in
/-- The same selected anchor supplies HT and HS for every sufficiently
large actual §10 saddle, simultaneously for the literal coefficients.
Only the actual saddle equations and genuine §10 window are inputs. -/
theorem actualPhysicalSzegoTube_with_clearance_secondOrder_eventually_of_anchor
    {A₀ η Xr : ℝ} (hA₀ : 0 < A₀) (hη : 0 < η) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper A₀
    RightAnchor C E Xr →
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧
    ∀ M : ℝ, 0 < M →
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
        Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
        0 < R → 0 < u → 0 ≤ b → 1 ≤ lam →
        lam ≤ 1+1/secondOrderWindowDenom η (q:ℝ) →
        let ε := (mellinW q X hq hX)⁻¹
        let d := 4*(q:ℝ)*ε
        let ρ := 1/(Real.log (q:ℝ))^3
        let χ := closedZeroCoordinate a b u h R lam ε Xr
        let Kmax := Xr+endpointRMax C
        let U := physicalCutTube (curvedCut b χ) (M*ρ)
        h = lam*R/(2+ε*R) → u = R-h → a = u-h → b^2 = 4*u*h →
        2/R = 1+ε*(Real.log u+1-C) →
        (![a,b,u,h,R,lam,ε] : PhaseParameterVector) ∈ saddleParamDomain C E ∧
        PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) ∧
        SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
          (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
          U (physicalWeightLogDomain d) (physicalSzegoGuard a) ∧
        ∀ w∈U, w∉curvedCut b χ →
          ‖szegoFunction a b χ (deriv χ) (weightLog d) w‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) ∧
          ‖(szegoFunction a b χ (deriv χ) (weightLog d) w)⁻¹‖ ≤ Real.exp (physicalSzegoExponentCap δ Kmax L) := by
  intro C E hAnchor
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos hA₀).le
  obtain ⟨δ,hδ,hCut⟩ := actualPhysicalCut_uniform_geometry hE hAnchor
  obtain ⟨L,hL,_,_,hJet⟩ := exists_uniform_closedZeroCoordinate_interior_jet hE hAnchor
  refine ⟨δ,L,hδ,hL,?_⟩
  intro M hM
  let c := secondOrderSaddleReserve C E η
  let μ := c/2
  have hμ : 0 < μ := half_pos (secondOrderSaddleReserve_pos hE hη)
  let M' : ℝ := max (2*M) 2
  let T : ℝ := max 1 (max (max (2*(M+1)/δ) (M+1)) (1290240/μ))
  have hLog : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_mellin_scaled_radius_margin_secondOrder
    (M:=M') (P:=(0:ℝ)) hA₀ hη, eventually_secondOrder_window_denom_ge_three η,
    hLog.eventually (eventually_ge_atTop T)] with q hScalar hDenom hT
  intro hq X a b u h R lam hX hπ hXA hR hu hb hLamLo hLam ε d ρ χ Kmax U hEq hU hA hb₂ hSolve
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let ell := Real.log (q:ℝ)
  let Λ := μ*(q:ℝ)/ell^3
  obtain ⟨hε,hεE,_,ha,_,hRoom',hScale,_,_⟩ :=
    hScalar hq hX hπ hXA hR hu hb hLamLo hLam hEq hU hA hb₂ hSolve
  have hell₁ : 1 ≤ ell := (le_max_left 1 _).trans hT
  have hell : 0 < ell := zero_lt_one.trans_le hell₁
  have hTail : max (max (2*(M+1)/δ) (M+1)) (1290240/μ) ≤ ell :=
    (le_max_right (1:ℝ) _).trans hT
  have hBudgetLarge : 1290240/μ ≤ ell := (le_max_right _ _).trans hTail
  obtain ⟨hρ,hρ₁,hΛ,hsmall⟩ :=
    scaledCorrectionBudget_at_log_cubed_radius hqR hμ hell₁ hBudgetLarge
  have hEllCube : ell ≤ ell^3 := by
    have hs : 1 ≤ ell^2 := by nlinarith only [hell₁,sq_nonneg (ell-1)]
    calc
      ell = 1*ell := (one_mul _).symm
      _ ≤ ell^2*ell := mul_le_mul_of_nonneg_right hs hell.le
      _ = ell^3 := by ring
  have hWide : max (2*(M+1)/δ) (M+1) ≤ ell := (le_max_left _ _).trans hTail
  have hB1 : (M+1)*ρ ≤ δ/2 := by
    have hm := (div_le_iff₀ hδ).1 ((le_max_left _ _).trans hWide)
    change (M+1)*(1/ell^3) ≤ δ/2
    rw [mul_one_div]
    apply (div_le_iff₀ (pow_pos hell 3)).2
    have he := mul_le_mul_of_nonneg_left hEllCube hδ.le
    linarith only [hm,he]
  have hB2 : (M+1)*ρ ≤ 1 := by
    change (M+1)*(1/ell^3) ≤ 1
    rw [mul_one_div]
    exact (div_le_one (pow_pos hell 3)).2 (((le_max_right _ _).trans hWide).trans hEllCube)
  have ha0 : 0 < a := (div_pos (secondOrderSaddleReserve_pos hE hη) (pow_pos hell 2)).trans_le ha
  have hLam4 : lam ≤ 4/3 := by
    have hdpos : 0 < secondOrderWindowDenom η (q:ℝ) := (by norm_num : (0:ℝ)<3).trans_le hDenom
    have hInv : 1/secondOrderWindowDenom η (q:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) hDenom
    linarith only [hLam,hInv]
  have hP := saddleParamDomain_of_physical_equations hR hu hb ha0.le hε.le hεE
    (by linarith only [hLamLo] : (1/2:ℝ) ≤ lam) hLam4 hEq hU hA hb₂ hSolve
  have hd : 0 < d := by dsimp only [d]; positivity
  have hRoom : M*ρ ≤ a/2 := by
    have hh := mul_le_mul_of_nonneg_right (show 2*M ≤ M' from le_max_left _ _) hρ.le
    have hp : 0 < c/(2*ell^2) := div_pos (secondOrderSaddleReserve_pos hE hη) (by positivity)
    change c/(2*ell^2) ≤ a-M'*ρ at hRoom'
    nlinarith only [hh,hp,hRoom']
  have hLift : d*(a-M'*ρ) ≤ 2*(d*(a/2-ρ)) := by
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ M' from le_max_right _ _) hρ.le
    have hJ := mul_le_mul_of_nonneg_left (show a-M'*ρ ≤ a-2*ρ by linarith only [hh]) hd.le
    convert hJ using 1 <;> ring
  have hΛGuard : Λ ≤ d*(a/2-ρ) := by
    have hqLift : 2*Λ = c*(q:ℝ)/ell^3 := by dsimp only [Λ,μ]; ring
    linarith only [hqLift,hScale,hLift]
  have hSafe : 128 < d*(a/2-ρ) := hΛ.trans_le hΛGuard
  have hGeom : PhysicalCutGeometry a δ Kmax (curvedCut b χ) := hCut hP
  have HT := hGeom.tube_clearance hd.le hρ hM hRoom hB1 hB2 hSafe
  have hLχ (y : ℝ) (hy : y∈Ioo (-b) b) : |deriv χ y| ≤ L := (hJet hP y hy).2.1
  have Dg := actualPhysicalGraph_identity_szegoData hE hAnchor hP hLχ
  have HS := physicalSzegoLocalTubeData_of_clearance Dg HT hδ hd hρ hρ₁ hΛ.le hΛGuard hsmall
  exact ⟨hP,HT,HS,fun _ hw hoff => szegoFunction_norm_and_inv_norm_le_in_tube HT HS hL.le hw hoff⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualPhysicalSzegoTube_with_clearance_secondOrder_eventually_of_anchor
