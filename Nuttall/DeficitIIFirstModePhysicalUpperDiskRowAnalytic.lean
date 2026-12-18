import Nuttall.DeficitIIFirstModePhysicalUpperAiryAnalytic
import Nuttall.DeficitIIFirstModeUpperDiskRowAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric TruncatedDeformation CurvedRoot MeasureTheory
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle LowerEndpointGraph HomogeneousRow
open scoped Topology Matrix
noncomputable section

/-- Literal upper-disk stopped row off the original source and native
internal interfaces. The signed log domain follows from the same
Szegő tube; there is no separate analytic-input assumption on P. -/
theorem firstMode_stopped_H_upper_analytic_off_internal
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (hq : 0 < q)
    {a b u h R lam d ε ρ Xr L η B G dlo dhi μ M : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {Lc C₁ C₂ : ℂ → ℂ} {W : Set ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc stop.Q.R stop.Q.S dlo dhi stop.Q.K)
    (C : Chart stop.Q (cartPoint a b) (stop.F true) C₁ C₂ D.Z D.Z₁ 1)
    (hChart : stop.F true = fun z => Lc (z-cartPoint a b))
    (hρ : 0 < ρ) (hdhi : 0 < dhi) (hC : 2*dhi ≤ stop.Q.C₁)
    (hd : 0 < d) (hb : 0 < b) (hu : 0 < u) (hM : 1 < M)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hTip : (stop.E true).chart.tip = cartPoint a b) (hRadius : (stop.E true).ρ = ρ)
    (hIn : ‖w-(stop.E true).chart.tip‖ < (stop.E true).ρ)
    (hOther : (stop.E false).ρ < ‖w-(stop.E false).chart.tip‖)
    (hModel : stop.F true w ∈ ball (0:ℂ) stop.Q.S)
    (hBad : w ∉ d8InternalAirySectorInterfaces D stop.Q.C₁ ρ)
    (hRight : ∀ y∈Ioo (-b) b, a < χ y)
    (hSrc : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0)
    (hρR : 2*ρ ≤ stop.Q.R) (hρS : stop.Q.U*(2*ρ) ≤ stop.Q.S)
    (hSmall : stop.Q.K*(2*ρ) ≤ stop.Q.V⁻¹/8)
    (hμ : 0 < μ) (hAxis : μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re) (hOutSmall : stop.Q.K*(2*ρ) < μ/stop.Q.V)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  have hw : w ∈ ball (cartPoint a b) ρ := by
    simpa only [hTip,hRadius,mem_ball,dist_eq_norm] using hIn
  have hK : cartPoint a b ∈ curvedCut b χ := by
    refine ⟨?_,?_⟩
    · rw [cartPoint_im]
      exact ⟨by linarith only [hb],le_rfl⟩
    · simp only [cartPoint_re,cartPoint_im,HS.graph.right_end]
  have hDist := infDist_le_dist_of_mem (x:=w) hK
  rw [dist_eq_norm] at hDist
  have hRho : ρ < M*ρ := by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ
  have hDom : w ∈ firstModeLogDomain d :=
    HS.tube_subset (show w ∈ physicalCutTube (curvedCut b χ) (M*ρ) from
      (hDist.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hw)).trans hRho)
  have hRs : ρ ≤ stop.Q.R := by linarith only [hρ,hρR]
  have hSs : 0 < stop.Q.S := stop.Q.t₀_pos.trans (stop.Q.t₀_lt_t₁.trans stop.Q.t₁_lt_S)
  have hG := d8ActualModel_sector_guards_of_offInternalInterfaces D hρ hdhi hC hRs hSs.le
    (ball_subset_closedBall hw) (by simpa only [hChart] using ball_subset_closedBall hModel) hBad
  have hG' : stop.F true w ∈ slitPlane ∧ (stop.F true w).arg ≠ 0 ∧
      (stop.F true w).arg ≠ 2*Real.pi/3 ∧ (stop.F true w).arg ≠ -(2*Real.pi/3) := by
    simpa only [hChart] using hG
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨hP,hU⟩ := firstMode_upper_P_analytic_and_unit_off_original_and_internal
    (q:=(q:ℝ)) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) stop.Q D C hChart hqR hd hρ hdhi hC
    HS hw hModel hBad hb hu hRight hSrc hIm hDom hρR hρS hSmall hμ hAxis hOutSmall
  exact firstMode_stopped_H_upper_entry_analyticAt_of_firstMode_P stop HS hd hu c ell hI hSrc hIm
    ((C.forward w (ball_subset_closedBall (ball_subset_ball hRs hw))).1.continuousAt)
    hG'.1 hG'.2.2.1 hG'.2.2.2 hIn hOther (Or.inr hDom) j hP hU

end
end Nuttall.DeficitII
