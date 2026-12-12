import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitICauchyActualChartOutwardAngle
import Nuttall.DeficitIMellinActualFixedLabelSAnalytic

namespace Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube OuterLog
open Airy Airy.Saddle LowerEndpointGraph
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2000000 in
/-- On the strict upper disk, off the exact original and internal Airy
curves, actual physical P is analytic and invertible in either
model half. No presumed locally constant artificial shift is used. -/
theorem actual_upper_P_analytic_and_unit_off_original_and_internal
    {q ρ a b u h R lam d ε Xr δ Kmax L M dlo dhi μ : ℝ}
    {χ : ℝ→ℝ} {Lc chart F₁ F₂ : ℂ→ℂ} {w : ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) chart F₁ F₂ D.Z D.Z₁ 1)
    (hChart : chart = fun z => Lc (z-cartPoint a b))
    (hq : 0 < q) (hd : 0 < d) (hρ : 0 < ρ) (hdhi : 0 < dhi) (hC : 2*dhi≤Q.C₁)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) ρ) (hModel : chart w∈ball (0:ℂ) Q.S)
    (hBad : w∉d8InternalAirySectorInterfaces D Q.C₁ ρ)
    (hb : 0 < b) (hu : 0 < u) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSrc : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (hClear : 128 < d*w.re)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re) (hOutSmall : Q.K*(2*ρ)<μ/Q.V) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let P := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => P z i j) w) ∧ IsUnit (P w) := by
  intro φ P
  have hR₀ : ρ≤Q.R := by linarith only [hρ,hρR]
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hwR : w∈ball (cartPoint a b) Q.R := Metric.ball_subset_ball hR₀ hw
  have hwM : Lc (w-cartPoint a b)∈closedBall (0:ℂ) Q.S := by
    simpa only [hChart] using ball_subset_closedBall hModel
  have hG := d8ActualModel_sector_guards_of_offInternalInterfaces D hρ hdhi hC hR₀ hS
    (ball_subset_closedBall hw) hwM hBad
  change Lc (w-cartPoint a b)∈slitPlane ∧ (Lc (w-cartPoint a b)).arg≠0 ∧
    (Lc (w-cartPoint a b)).arg≠2*Real.pi/3 ∧ (Lc (w-cartPoint a b)).arg≠ -(2*Real.pi/3) at hG
  have hGuard : chart w∈slitPlane ∧ (chart w).arg≠0 ∧
    (chart w).arg≠2*Real.pi/3 ∧ (chart w).arg≠ -(2*Real.pi/3) := by
    simpa only [hChart] using hG
  have hNoReal : (chart w).im≠0 := by
    intro hi
    have hL : (Lc (w-cartPoint a b)).im=0 := by simpa only [hChart] using hi
    exact hBad (Or.inl (d8ActualRealModelAxes_admission D hρ hdhi hC hR₀ hS
      (ball_subset_closedBall hw) hwM hL))
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  have hOff : w∉curvedCut b χ := by
    intro hz
    apply hSrc
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hz
  rcases lt_or_gt_of_ne hNoReal with hNeg|hPos
  · have hGone : 0 < ‖w-cartPoint a b‖ := by
      apply norm_pos_iff.mpr
      intro h
      have hz := sub_eq_zero.mp h
      apply hOff
      rw [hz]
      exact ⟨by rw [cartPoint_im]; exact ⟨by linarith only [hb],le_rfl⟩,
        by simp only [cartPoint_re,cartPoint_im,hEnds.2]⟩
    have hRay : ∀ t∈Ioo 0 (2*ρ), w≠cartPoint a b+t•I := by
      intro t ht he
      apply hSrc
      rw [physicalMomentPoint_range_eq hEnds,he]
      right
      refine ⟨?_,Or.inr ?_⟩
      · simp [Complex.real_smul,Complex.mul_re,cartPoint_re]
      · simpa [Complex.real_smul,Complex.mul_im,cartPoint_im] using
          (show b≤b+t by linarith only [ht.1])
    have hTrue : ∀ t∈Ioo 0 (2*ρ), (chart (cartPoint a b+t•I)).arg < 0 :=
      fun t ht => C.upper_outward_vertical_arg_negative hμ hAxis hρR hOutSmall ht
    have hWeight : AnalyticAt ℂ (weightLog d) w := by
      rw [analyticAt_iff_eventually_differentiableAt]
      have hCont : Continuous (fun z : ℂ => d*z.re) := continuous_const.mul Complex.continuous_re
      filter_upwards [hCont.continuousAt.tendsto.eventually (Ioi_mem_nhds hClear)] with z hz
      exact (weightLog_hasDerivAt hd hz.le).differentiableAt
    have hPhase : AnalyticAt ℂ φ w :=
      (actual_curvedG_and_phase_analytic_nonreal_off_cut
        (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        hb hu HS.graph.graph_cont hEnds.1 hEnds.2 hRight hOff hIm).2
    have hDisk : ‖w-cartPoint a b‖ < ρ := by simpa only [mem_ball,dist_eq_norm] using hw
    exact actualD7UpperCircleValue_analyticAt_negModelIm (φ:=φ) Q D C hq hd hρ.le hdhi
      HT HS hwR hModel hNeg hGuard.2.2.2 hOff hClear hGone hDisk hρR hρS hSmall hRay hTrue hWeight hPhase
  · exact actualD7UpperCircleValue_analyticAt_posModelIm (φ:=φ) Q D C hq hd hρ.le
      HT HS hwR hModel hPos hGuard.2.2.1 hOff hClear

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_P_analytic_and_unit_off_original_and_internal
